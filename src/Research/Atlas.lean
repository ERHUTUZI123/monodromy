module

public import Research.Return
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite symbolic descriptions of return events

Guards are finite Boolean combinations of integer linear inequalities and
constant divisibility tests. Affine data use a positive integer denominator;
exact divisibility is retained whenever a quotient is interpreted as an
affine value. These are analysis data, not native machine instructions.
-/

@[expose] public section

namespace Monodromy.Research.Symbolic

inductive Guard
  | constant (value : Bool)
  | nonneg (slope offset : ℤ)
  | divides (divisor slope offset : ℤ)
  | conj (first second : Guard)
  | disj (first second : Guard)
  | neg (term : Guard)

def Guard.eval : Guard → ℤ → Bool
  | .constant value, _ => value
  | .nonneg slope offset, input => decide (0 ≤ slope * input + offset)
  | .divides divisor slope offset, input => decide (divisor ∣ slope * input + offset)
  | .conj first second, input => first.eval input && second.eval input
  | .disj first second, input => first.eval input || second.eval input
  | .neg term, input => !(term.eval input)

def Guard.equal (slope offset : ℤ) : Guard :=
  .conj (.nonneg slope offset) (.nonneg (-slope) (-offset))

theorem Guard.equal_eval (slope offset input : ℤ) :
    (Guard.equal slope offset).eval input = true ↔ slope * input + offset = 0 := by
  simp [Guard.equal, Guard.eval, neg_mul]
  omega

def Guard.all (terms : List Guard) : Guard := terms.foldr .conj (.constant true)

def Guard.any (terms : List Guard) : Guard := terms.foldr .disj (.constant false)

theorem Guard.all_eval (terms : List Guard) (input : ℤ) :
    (Guard.all terms).eval input = true ↔ ∀ term ∈ terms, term.eval input = true := by
  induction terms with
  | nil => simp [Guard.all, Guard.eval]
  | cons term rest previous =>
    change (term.eval input && (Guard.all rest).eval input) = true ↔ _
    simp [previous]

theorem Guard.any_eval (terms : List Guard) (input : ℤ) :
    (Guard.any terms).eval input = true ↔ ∃ term ∈ terms, term.eval input = true := by
  induction terms with
  | nil => simp [Guard.any, Guard.eval]
  | cons term rest previous =>
    change (term.eval input || (Guard.any rest).eval input) = true ↔ _
    simp [previous]

/-- An exact affine fraction on the divisibility domain of its numerator. -/
structure Affine where
  slope : ℤ
  offset : ℤ
  denominator : ℤ
  positive : 0 < denominator

def Affine.numerator (term : Affine) (input : ℤ) : ℤ := term.slope * input + term.offset

/-- This total quotient is used as affine data only on its exactness guard. -/
def Affine.eval (term : Affine) (input : ℤ) : ℤ := term.numerator input / term.denominator

def Affine.exact (term : Affine) : Guard :=
  .divides term.denominator term.slope term.offset

def Affine.nonneg (term : Affine) : Guard := .nonneg term.slope term.offset

def Affine.integer (slope offset : ℤ) : Affine := ⟨slope, offset, 1, by decide⟩

theorem Affine.integer_eval (slope offset input : ℤ) :
    (Affine.integer slope offset).eval input = slope * input + offset := by
  simp [Affine.integer, Affine.eval, Affine.numerator]

theorem Affine.eval_mul (term : Affine) (input : ℤ)
    (integral : term.exact.eval input = true) :
    term.eval input * term.denominator = term.numerator input := by
  exact Int.ediv_mul_cancel (by simpa [Affine.exact, Guard.eval, Affine.numerator] using integral)

theorem Affine.eval_eq_of_mul (term : Affine) (input value : ℤ)
    (numerator : term.numerator input = value * term.denominator) :
    term.eval input = value := by
  rw [Affine.eval, numerator]
  exact Int.mul_ediv_cancel value (ne_of_gt term.positive)

theorem Affine.eval_nonneg (term : Affine) (input : ℤ)
    (nonnegative : term.nonneg.eval input = true) : 0 ≤ term.eval input :=
  Int.ediv_nonneg (by simpa [Affine.nonneg, Guard.eval, Affine.numerator] using nonnegative)
    (le_of_lt term.positive)

/-- Comparison after clearing positive denominators; it remains a linear guard. -/
def Affine.leGuard (first second : Affine) : Guard :=
  .nonneg (second.slope * first.denominator - first.slope * second.denominator)
    (second.offset * first.denominator - first.offset * second.denominator)

theorem Affine.leGuard_eval (first second : Affine) (input : ℤ)
    (one : first.exact.eval input = true) (two : second.exact.eval input = true) :
    (first.leGuard second).eval input = true ↔ first.eval input ≤ second.eval input := by
  have cleared :
      (second.slope * first.denominator - first.slope * second.denominator) * input +
        (second.offset * first.denominator - first.offset * second.denominator) =
      (second.eval input - first.eval input) * (first.denominator * second.denominator) := by
    calc
      _ = second.numerator input * first.denominator -
          first.numerator input * second.denominator := by simp [Affine.numerator]; ring
      _ = _ := by rw [← first.eval_mul input one, ← second.eval_mul input two]; ring
  simp only [Affine.leGuard, Guard.eval, decide_eq_true_eq]
  rw [cleared, mul_nonneg_iff_of_pos_right (mul_pos first.positive second.positive), sub_nonneg]

/-- Finite symbolic data for one candidate event. No field is an input-dependent
callback. The root is fixed on the explicit guard of this candidate. -/
structure Candidate (degree : ℕ) where
  guard : Guard
  time : Affine
  left : Affine
  right : Affine
  root : Fin degree

def Candidate.Valid {degree : ℕ} (term : Candidate degree) : Prop :=
  ∀ input : ℤ, term.guard.eval input = true →
    term.time.exact.eval input = true ∧ term.time.nonneg.eval input = true ∧
      term.left.exact.eval input = true ∧ term.right.exact.eval input = true

def Candidate.output {degree : ℕ} (term : Candidate degree) (input : ℤ) :
    ℕ × Returns.State degree :=
  ((term.time.eval input).toNat, ((term.left.eval input, term.right.eval input), term.root))

/-- A finite table can be evaluated by a plain guard scan. Correctness and
coverage are proved for the table compiled from native path data. -/
def evaluate {degree : ℕ} (terms : List (Candidate degree)) (input : ℤ) :
    Option (ℕ × Returns.State degree) :=
  (terms.find? fun term => term.guard.eval input).map (fun term => term.output input)

/-- A fixed-time event on an integer affine line. -/
def instant {degree : ℕ} (guard : Guard) (time : ℕ) (point direction : ℤ × ℤ)
    (root : Fin degree) : Candidate degree where
  guard := guard
  time := Affine.integer 0 time
  left := Affine.integer direction.1 point.1
  right := Affine.integer direction.2 point.2
  root := root

theorem instant_valid {degree : ℕ} (guard : Guard) (time : ℕ) (point direction : ℤ × ℤ)
    (root : Fin degree) : (instant guard time point direction root).Valid := by
  intro input _
  simp [instant, Affine.exact, Affine.nonneg, Affine.integer, Guard.eval]

theorem instant_output {degree : ℕ} (guard : Guard) (time : ℕ) (point direction : ℤ × ℤ)
    (root : Fin degree) (input : ℤ) :
    (instant guard time point direction root).output input =
      (time, (point + input • direction, root)) := by
  apply Prod.ext
  · simp [instant, Candidate.output, Affine.integer_eval]
  · apply Prod.ext
    · apply Prod.ext <;> simp [instant, Candidate.output, Affine.integer_eval] <;> ring
    · rfl

def axisGuard (support : Finset ℤ) (slope offset : ℤ) : Guard :=
  Guard.any ((support.sort (· ≤ ·)).map fun target => Guard.equal slope (offset - target))

theorem axisGuard_eval (support : Finset ℤ) (slope offset input : ℤ) :
    (axisGuard support slope offset).eval input = true ↔ slope * input + offset ∈ support := by
  rw [axisGuard, Guard.any_eval]
  constructor
  · rintro ⟨term, chosen, enabled⟩
    obtain ⟨target, belongs, rfl⟩ := List.mem_map.mp chosen
    have equation := (Guard.equal_eval _ _ _).mp enabled
    have same : slope * input + offset = target := by omega
    rw [same]
    exact (Finset.mem_sort (· ≤ ·)).mp belongs
  · intro belongs
    refine ⟨Guard.equal slope (offset - (slope * input + offset)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, (Finset.mem_sort (· ≤ ·)).mpr belongs, rfl⟩
    · apply (Guard.equal_eval _ _ _).mpr
      ring

def visitGuard (A B : Finset ℤ) (point direction : ℤ × ℤ) (halted : Bool) : Guard :=
  .disj (.constant halted) (.disj (axisGuard A direction.1 point.1)
    (axisGuard B direction.2 point.2))

theorem visitGuard_eval (A B : Finset ℤ) (point direction : ℤ × ℤ) (halted : Bool) (input : ℤ) :
    (visitGuard A B point direction halted).eval input = true ↔
      halted = true ∨ (point + input • direction).1 ∈ A ∨
        (point + input • direction).2 ∈ B := by
  change (halted || ((axisGuard A direction.1 point.1).eval input ||
    (axisGuard B direction.2 point.2).eval input)) = true ↔ _
  rw [Bool.or_eq_true, Bool.or_eq_true, axisGuard_eval, axisGuard_eval]
  simp [mul_comm, add_comm]

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- Compile the bounded transient of the actual far table for every line parameter. -/
def prefixTable (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Candidate degree) :=
  (List.range (lasso program (point, root)).1).map fun time =>
    let phase := ((farNext program)^[time]) (point, root)
    instant (visitGuard (leftEvents program) (rightEvents program) phase.1 direction
      (program.stop phase.2)) time phase.1 direction phase.2

theorem prefixTable_valid (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) :
    ∀ term ∈ prefixTable program point direction root, term.Valid := by
  intro term belongs
  obtain ⟨time, _, rfl⟩ := List.mem_map.mp belongs
  exact instant_valid _ _ _ _ _

theorem prefixTable_sound (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (belongs : term ∈ prefixTable program point direction root)
    (enabled : term.guard.eval input = true) :
    ∃ time < (lasso program (point, root)).1,
      term.output input = (time, ((farNext program)^[time]) (point + input • direction, root)) ∧
      visit program.stop (leftEvents program) (rightEvents program)
        (((farNext program)^[time]) (point + input • direction, root)) := by
  obtain ⟨time, before, rfl⟩ := List.mem_map.mp belongs
  refine ⟨time, List.mem_range.mp before, ?_, ?_⟩
  · rw [instant_output, far_orbit_line]
  · have hits := (visitGuard_eval (leftEvents program) (rightEvents program)
      (((farNext program)^[time]) (point, root)).1 direction
      (program.stop (((farNext program)^[time]) (point, root)).2) input).mp enabled
    rw [far_orbit_line]
    exact hits

theorem prefixTable_complete (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (time : ℕ)
    (before : time < (lasso program (point, root)).1)
    (hits : visit program.stop (leftEvents program) (rightEvents program)
      (((farNext program)^[time]) (point + input • direction, root))) :
    ∃ term ∈ prefixTable program point direction root, term.guard.eval input = true ∧
      term.output input = (time, ((farNext program)^[time]) (point + input • direction, root)) := by
  let phase := ((farNext program)^[time]) (point, root)
  let term := instant (visitGuard (leftEvents program) (rightEvents program) phase.1 direction
    (program.stop phase.2)) time phase.1 direction phase.2
  refine ⟨term, List.mem_map.mpr ⟨time, List.mem_range.mpr before, rfl⟩, ?_, ?_⟩
  · apply (visitGuard_eval _ _ _ _ _ _).mpr
    rw [far_orbit_line] at hits
    exact hits
  · rw [instant_output, far_orbit_line]

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

variable {degree : ℕ}

/-- An enabled candidate wins exactly when no enabled candidate has an earlier time. -/
def winnerGuard (terms : List (Candidate degree)) (term : Candidate degree) : Guard :=
  .conj term.guard (Guard.all (terms.map fun other =>
    .disj (.neg other.guard) (term.time.leGuard other.time)))

/-- Keep the original finite data and restrict each guard to its minimum-time domain. -/
def winners (terms : List (Candidate degree)) : List (Candidate degree) :=
  terms.map fun term => { term with guard := winnerGuard terms term }

theorem winnerGuard_eval (terms : List (Candidate degree))
    (valid : ∀ term ∈ terms, term.Valid) (term : Candidate degree)
    (member : term ∈ terms) (input : ℤ) :
    (winnerGuard terms term).eval input = true ↔
      term.guard.eval input = true ∧
        ∀ other ∈ terms, other.guard.eval input = true →
          term.time.eval input ≤ other.time.eval input := by
  change (term.guard.eval input &&
    (Guard.all (terms.map fun other =>
      Guard.disj (.neg other.guard) (term.time.leGuard other.time))).eval input) = true ↔ _
  rw [Bool.and_eq_true, Guard.all_eval]
  constructor
  · rintro ⟨enabled, comparisons⟩
    refine ⟨enabled, fun other belongs active => ?_⟩
    have tested := comparisons
      (Guard.disj (.neg other.guard) (term.time.leGuard other.time))
      (List.mem_map.mpr ⟨other, belongs, rfl⟩)
    have comparison : (term.time.leGuard other.time).eval input = true := by
      simpa [Guard.eval, active] using tested
    exact (Affine.leGuard_eval _ _ input
      ((valid term member) input enabled).1
      ((valid other belongs) input active).1).mp comparison
  · rintro ⟨enabled, least⟩
    refine ⟨enabled, ?_⟩
    intro guard belongs
    obtain ⟨other, otherMember, rfl⟩ := List.mem_map.mp belongs
    by_cases active : other.guard.eval input = true
    · have comparison := (Affine.leGuard_eval _ _ input
        ((valid term member) input enabled).1
        ((valid other otherMember) input active).1).mpr (least other otherMember active)
      simpa [Guard.eval, active] using comparison
    · have inactive : other.guard.eval input = false := Bool.eq_false_iff.mpr active
      simp [Guard.eval, inactive]

theorem winners_valid (terms : List (Candidate degree))
    (valid : ∀ term ∈ terms, term.Valid) :
    ∀ term ∈ winners terms, term.Valid := by
  intro term member
  obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
  intro input enabled
  have originalEnabled : original.guard.eval input = true := by
    exact ((winnerGuard_eval terms valid original belongs input).mp enabled).1
  exact (valid original belongs) input originalEnabled

theorem winners_enabled_iff (terms : List (Candidate degree))
    (valid : ∀ term ∈ terms, term.Valid) (input : ℤ) :
    (∃ term ∈ terms, term.guard.eval input = true) ↔
      ∃ term ∈ winners terms, term.guard.eval input = true := by
  classical
  constructor
  · intro existsEnabled
    let values : Finset ℤ :=
      (terms.toFinset.filter fun term => term.guard.eval input = true).image
        (fun term => term.time.eval input)
    have nonempty : values.Nonempty := by
      obtain ⟨term, member, enabled⟩ := existsEnabled
      refine ⟨term.time.eval input, Finset.mem_image.mpr ⟨term, ?_, rfl⟩⟩
      simpa only [Finset.mem_filter, List.mem_toFinset] using And.intro member enabled
    obtain ⟨term, selected, value⟩ := Finset.mem_image.mp (Finset.min'_mem values nonempty)
    have selectedData : term ∈ terms ∧ term.guard.eval input = true := by
      simpa only [Finset.mem_filter, List.mem_toFinset] using selected
    refine ⟨{ term with guard := winnerGuard terms term },
      List.mem_map.mpr ⟨term, selectedData.1, rfl⟩, ?_⟩
    apply (winnerGuard_eval terms valid term selectedData.1 input).mpr
    refine ⟨selectedData.2, fun other member enabled => ?_⟩
    rw [value]
    apply Finset.min'_le
    apply Finset.mem_image.mpr
    refine ⟨other, ?_, rfl⟩
    simpa only [Finset.mem_filter, List.mem_toFinset] using And.intro member enabled
  · rintro ⟨term, member, enabled⟩
    obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
    exact ⟨original, belongs,
      ((winnerGuard_eval terms valid original belongs input).mp enabled).1⟩

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

open CoupledContinuation NativeWords Returns

def profilePieces (support : Finset ℤ) (read : ℤ → ℤ) (slope offset : ℤ) :
    List (Guard × ℤ) :=
  (support.sort (· ≤ ·)).map (fun target => (Guard.equal slope (offset - target), read target)) ++
    [(Guard.neg (Guard.any
      ((support.sort (· ≤ ·)).map fun target => Guard.equal slope (offset - target))), 0)]

theorem profilePieces_sound (support : Finset ℤ) (read : ℤ → ℤ) (slope offset : ℤ)
    (outside : ∀ value, value ∉ support → read value = 0) (input : ℤ)
    {piece : Guard × ℤ} (member : piece ∈ profilePieces support read slope offset)
    (enabled : piece.1.eval input = true) : piece.2 = read (slope * input + offset) := by
  simp only [profilePieces, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨target, _, rfl⟩ | rfl
  · have equation := (Guard.equal_eval slope (offset - target) input).mp enabled
    have same : target = slope * input + offset := by omega
    rw [same]
  · apply Eq.symm
    apply outside
    intro member
    have active := (axisGuard_eval support slope offset input).mpr member
    change (!(axisGuard support slope offset).eval input) = true at enabled
    rw [active] at enabled
    cases enabled

theorem profilePieces_complete (support : Finset ℤ) (read : ℤ → ℤ) (slope offset input : ℤ) :
    ∃ piece ∈ profilePieces support read slope offset, piece.1.eval input = true := by
  by_cases member : slope * input + offset ∈ support
  · refine ⟨(Guard.equal slope (offset - (slope * input + offset)),
      read (slope * input + offset)), ?_, ?_⟩
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr
        ⟨slope * input + offset, (Finset.mem_sort (· ≤ ·)).mpr member, rfl⟩)
    · apply (Guard.equal_eval _ _ _).mpr
      ring
  · refine ⟨(Guard.neg (Guard.any
      ((support.sort (· ≤ ·)).map fun target => Guard.equal slope (offset - target))), 0), ?_, ?_⟩
    · apply List.mem_append.mpr
      exact Or.inr (List.mem_singleton.mpr rfl)
    · have inactive : (Guard.any
          ((support.sort (· ≤ ·)).map fun target => Guard.equal slope (offset - target))).eval input = false :=
        Bool.eq_false_iff.mpr (fun active => member ((axisGuard_eval support slope offset input).mp active))
      simp only [Guard.eval, inactive, Bool.not_false]

variable {degree : ℕ} [NeZero degree]

def rootPieces (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Guard × Fin degree) :=
  ((profilePieces (leftSupport (program.table root)) (leftRead (program.table root))
      direction.1 point.1) ×ˢ
    (profilePieces (rightSupport (program.table root)) (rightRead (program.table root))
      direction.2 point.2)).map fun pair =>
    (Guard.conj pair.1.1 pair.2.1,
      CoupledContinuation.Program.indexInt degree
        ((0, 0), (root.val : ℤ) + controlOffset (program.table root) + pair.1.2 + pair.2.2))

theorem rootPieces_sound (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    {piece : Guard × Fin degree} (member : piece ∈ rootPieces program point direction root)
    (enabled : piece.1.eval input = true) :
    next program (point + input • direction, root) =
      (point + displacement program root + input • direction, piece.2) := by
  rcases List.mem_map.mp member with ⟨⟨left, right⟩, in_product, rfl⟩
  rcases List.mem_product.mp in_product with ⟨left_member, right_member⟩
  change (left.1.eval input && right.1.eval input) = true at enabled
  rcases Bool.and_eq_true_iff.mp enabled with ⟨left_enabled, right_enabled⟩
  have left_value := profilePieces_sound (leftSupport (program.table root))
    (leftRead (program.table root)) direction.1 point.1
    (fun value outside => by
      rw [leftRead_eq]
      exact Finsupp.notMem_support_iff.mp (by simpa only [leftSupport_eq] using outside))
    input left_member left_enabled
  have right_value := profilePieces_sound (rightSupport (program.table root))
    (rightRead (program.table root)) direction.2 point.2
    (fun value outside => by
      rw [rightRead_eq]
      exact Finsupp.notMem_support_iff.mp (by simpa only [rightSupport_eq] using outside))
    input right_member right_enabled
  have left_native : leftRead (program.table root) (point + input • direction).1 = left.2 := by
    simpa [add_comm, mul_comm] using left_value.symm
  have right_native : rightRead (program.table root) (point + input • direction).2 = right.2 := by
    simpa [add_comm, mul_comm] using right_value.symm
  rw [next_on_line, left_native, right_native]

theorem rootPieces_complete (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) :
    ∃ piece ∈ rootPieces program point direction root, piece.1.eval input = true := by
  obtain ⟨left, left_member, left_enabled⟩ := profilePieces_complete
    (leftSupport (program.table root)) (leftRead (program.table root)) direction.1 point.1 input
  obtain ⟨right, right_member, right_enabled⟩ := profilePieces_complete
    (rightSupport (program.table root)) (rightRead (program.table root)) direction.2 point.2 input
  refine ⟨(Guard.conj left.1 right.1, CoupledContinuation.Program.indexInt degree
    ((0, 0), (root.val : ℤ) + controlOffset (program.table root) + left.2 + right.2)), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨(left, right), List.mem_product.mpr ⟨left_member, right_member⟩, rfl⟩
  · simp [Guard.eval, left_enabled, right_enabled]

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

open Returns

theorem signed_quotient_nonneg (drift difference : ℤ) (moving : drift ≠ 0)
    (divides : drift ∣ difference) :
    0 ≤ difference / drift ↔ 0 ≤ drift.sign * difference := by
  obtain ⟨factor, rfl⟩ := divides
  rw [Int.mul_ediv_cancel_left _ moving, ← mul_assoc, Int.sign_mul_self]
  have positive : 0 < (drift.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr moving
  constructor <;> intro nonnegative <;> nlinarith

theorem affineHit_domain_iff (a b drift target input : ℤ) (moving : drift ≠ 0) :
    (∃ time : ℕ, linearHit (a * input + b) drift target = some time) ↔
      drift ∣ target - (a * input + b) ∧
        0 ≤ drift.sign * (target - (a * input + b)) := by
  constructor
  · rintro ⟨time, found⟩
    have reaches := ((linearHit_some_iff _ _ _ _).mp found).1
    have arithmetic := (progression_eq_iff _ _ _ moving time).mp reaches
    refine ⟨arithmetic.1, (signed_quotient_nonneg _ _ moving arithmetic.1).mp ?_⟩
    rw [arithmetic.2]
    exact Int.natCast_nonneg time
  · rintro ⟨divides, signed⟩
    have nonnegative := (signed_quotient_nonneg _ _ moving divides).mpr signed
    refine ⟨((target - (a * input + b)) / drift).toNat, ?_⟩
    simp [linearHit, moving, divides, nonnegative]

theorem affineHit_zero (a b target input : ℤ) (time : ℕ) :
    linearHit (a * input + b) 0 target = some time ↔
      time = 0 ∧ a * input + b = target := by
  by_cases same : a * input + b = target
  · simp [linearHit, same, eq_comm]
  · simp [linearHit, same]

/-- Normalized multiplication; its denominator is positive for nonzero drift. -/
theorem affineHit_normalized (a b drift target input : ℤ)
    (time : ℕ) (found : linearHit (a * input + b) drift target = some time) :
    (time : ℤ) * (drift.natAbs : ℤ) =
      (-drift.sign * a) * input + drift.sign * (target - b) := by
  have reaches := ((linearHit_some_iff _ _ _ _).mp found).1
  calc
    (time : ℤ) * (drift.natAbs : ℤ) = (time : ℤ) * (drift.sign * drift) := by
      rw [Int.sign_mul_self]
    _ = drift.sign * (target - (a * input + b)) := by rw [← reaches]; ring
    _ = (-drift.sign * a) * input + drift.sign * (target - b) := by ring

/-- A fixed choice of lower memory coordinate; true selects the left coordinate. -/
def axisCoordinate (axis : Bool) (point : ℤ × ℤ) : ℤ :=
  if axis then point.1 else point.2

/-- Add a scaled shared fraction to an integer affine base. -/
def liftFraction (slope offset denominator : ℤ) (positive : 0 < denominator)
    (baseSlope baseOffset scale : ℤ) : Affine where
  slope := baseSlope * denominator + scale * slope
  offset := baseOffset * denominator + scale * offset
  denominator := denominator
  positive := positive

private theorem liftFraction_numerator (slope offset denominator : ℤ)
    (positive : 0 < denominator) (baseSlope baseOffset scale input count : ℤ)
    (normalized : count * denominator = slope * input + offset) :
    (liftFraction slope offset denominator positive baseSlope baseOffset scale).numerator input =
      (baseSlope * input + baseOffset + scale * count) * denominator := by
  calc
    _ = (baseSlope * input + baseOffset) * denominator + scale * (slope * input + offset) := by
      simp [liftFraction, Affine.numerator]
      ring
    _ = _ := by rw [← normalized]; ring

/-- One fixed phase and one fixed probe line, compiled for every integer input. -/
def phaseCandidate {degree : ℕ} (point direction drift : ℤ × ℤ) (root : Fin degree)
    (entry period : ℕ) (axis : Bool) (target : ℤ) : Candidate degree :=
  let a := axisCoordinate axis direction
  let b := axisCoordinate axis point
  let v := axisCoordinate axis drift
  if stationary : v = 0 then
    { guard := Guard.equal a (b - target)
      time := Affine.integer 0 entry
      left := Affine.integer direction.1 point.1
      right := Affine.integer direction.2 point.2
      root := root }
  else
    let slope := -v.sign * a
    let offset := v.sign * (target - b)
    let denominator : ℤ := v.natAbs
    have positive : 0 < denominator := by
      change 0 < (v.natAbs : ℤ)
      exact_mod_cast Int.natAbs_pos.mpr stationary
    { guard := .conj (.divides v (-a) (target - b)) (.nonneg slope offset)
      time := liftFraction slope offset denominator positive 0 entry period
      left := liftFraction slope offset denominator positive direction.1 point.1 drift.1
      right := liftFraction slope offset denominator positive direction.2 point.2 drift.2
      root := root }

theorem phaseCandidate_enabled_iff {degree : ℕ}
    (point direction drift : ℤ × ℤ) (root : Fin degree) (entry period : ℕ)
    (axis : Bool) (target input : ℤ) :
    (phaseCandidate point direction drift root entry period axis target).guard.eval input = true ↔
      ∃ count : ℕ, linearHit
        (axisCoordinate axis direction * input + axisCoordinate axis point)
        (axisCoordinate axis drift) target = some count := by
  by_cases stationary : axisCoordinate axis drift = 0
  · simp only [phaseCandidate, stationary, ↓reduceDIte]
    rw [Guard.equal_eval]
    constructor
    · intro equation
      refine ⟨0, (affineHit_zero _ _ _ _ _).mpr ⟨rfl, ?_⟩⟩
      omega
    · rintro ⟨count, found⟩
      have equation := ((affineHit_zero _ _ _ _ _).mp found).2
      omega
  · rw [affineHit_domain_iff _ _ _ _ _ stationary]
    simp only [phaseCandidate, stationary, ↓reduceDIte, Guard.eval,
      Bool.and_eq_true, decide_eq_true_eq]
    have difference : -axisCoordinate axis direction * input +
        (target - axisCoordinate axis point) =
        target - (axisCoordinate axis direction * input + axisCoordinate axis point) := by ring
    have signed : (-Int.sign (axisCoordinate axis drift) * axisCoordinate axis direction) * input +
        Int.sign (axisCoordinate axis drift) * (target - axisCoordinate axis point) =
        Int.sign (axisCoordinate axis drift) *
          (target - (axisCoordinate axis direction * input + axisCoordinate axis point)) := by ring
    rw [difference, signed]

private theorem phaseCandidate_numerators {degree : ℕ}
    (point direction drift : ℤ × ℤ) (root : Fin degree) (entry period : ℕ)
    (axis : Bool) (target input : ℤ) (count : ℕ)
    (found : linearHit
      (axisCoordinate axis direction * input + axisCoordinate axis point)
      (axisCoordinate axis drift) target = some count) :
    let term := phaseCandidate point direction drift root entry period axis target
    term.time.numerator input = ((entry + period * count : ℕ) : ℤ) * term.time.denominator ∧
      term.left.numerator input =
        (direction.1 * input + point.1 + (count : ℤ) * drift.1) * term.left.denominator ∧
      term.right.numerator input =
        (direction.2 * input + point.2 + (count : ℤ) * drift.2) * term.right.denominator := by
  by_cases stationary : axisCoordinate axis drift = 0
  · have zero : count = 0 := ((affineHit_zero _ _ _ _ _).mp (by simpa [stationary] using found)).1
    subst count
    simp [phaseCandidate, stationary, Affine.integer, Affine.numerator]
  · have normalized := affineHit_normalized
      (axisCoordinate axis direction) (axisCoordinate axis point)
      (axisCoordinate axis drift) target input count found
    have positive : 0 < ((axisCoordinate axis drift).natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_pos.mpr stationary
    refine ⟨?_, ?_, ?_⟩
    · simpa [phaseCandidate, stationary, liftFraction] using
        liftFraction_numerator _ _ _ positive 0 entry period input count normalized
    · simpa [phaseCandidate, stationary, liftFraction, mul_comm] using
        liftFraction_numerator _ _ _ positive direction.1 point.1 drift.1 input count normalized
    · simpa [phaseCandidate, stationary, liftFraction, mul_comm] using
        liftFraction_numerator _ _ _ positive direction.2 point.2 drift.2 input count normalized

private theorem exact_of_numerator (term : Affine) (input value : ℤ)
    (numerator : term.numerator input = value * term.denominator) :
    term.exact.eval input = true := by
  simp only [Affine.exact, Guard.eval, decide_eq_true_eq]
  change term.denominator ∣ term.numerator input
  rw [numerator]
  exact Int.dvd_mul_left value term.denominator

theorem phaseCandidate_valid {degree : ℕ}
    (point direction drift : ℤ × ℤ) (root : Fin degree) (entry period : ℕ)
    (axis : Bool) (target : ℤ) :
    (phaseCandidate point direction drift root entry period axis target).Valid := by
  intro input enabled
  obtain ⟨count, found⟩ :=
    (phaseCandidate_enabled_iff point direction drift root entry period axis target input).mp enabled
  have numerators :=
    phaseCandidate_numerators point direction drift root entry period axis target input count found
  refine ⟨exact_of_numerator _ _ _ numerators.1, ?_,
    exact_of_numerator _ _ _ numerators.2.1, exact_of_numerator _ _ _ numerators.2.2⟩
  change decide (0 ≤ (phaseCandidate point direction drift root entry period axis target).time.numerator input) = true
  apply decide_eq_true
  rw [numerators.1]
  exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt (phaseCandidate _ _ _ _ _ _ _ _).time.positive)

theorem phaseCandidate_output_of_hit {degree : ℕ}
    (point direction drift : ℤ × ℤ) (root : Fin degree) (entry period : ℕ)
    (axis : Bool) (target input : ℤ) (count : ℕ)
    (found : linearHit
      (axisCoordinate axis direction * input + axisCoordinate axis point)
      (axisCoordinate axis drift) target = some count) :
    (phaseCandidate point direction drift root entry period axis target).output input =
      (entry + period * count, (point + input • direction + count • drift, root)) := by
  have numerators :=
    phaseCandidate_numerators point direction drift root entry period axis target input count found
  have timeValue := Affine.eval_eq_of_mul _ _ _ numerators.1
  have leftValue := Affine.eval_eq_of_mul _ _ _ numerators.2.1
  have rightValue := Affine.eval_eq_of_mul _ _ _ numerators.2.2
  unfold Candidate.output
  rw [timeValue, leftValue, rightValue]
  simp only [Int.toNat_natCast]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · simp [zsmul_eq_mul, nsmul_eq_mul]
        ring
      · simp [zsmul_eq_mul, nsmul_eq_mul]
        ring
    · simp only [phaseCandidate]
      split_ifs <;> rfl

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

variable {degree : ℕ}

theorem Candidate.output_time_cast (term : Candidate degree) (valid : term.Valid)
    (input : ℤ) (enabled : term.guard.eval input = true) :
    (((term.output input).1 : ℕ) : ℤ) = term.time.eval input := by
  exact Int.toNat_of_nonneg
    (Affine.eval_nonneg term.time input ((valid input enabled).2.1))

/-- A guard scan of the winning table returns an original candidate of least time. -/
theorem evaluate_winners_some (terms : List (Candidate degree))
    (valid : ∀ term ∈ terms, term.Valid) (input : ℤ)
    {result : ℕ × Returns.State degree}
    (found : evaluate (winners terms) input = some result) :
    ∃ term ∈ terms, term.guard.eval input = true ∧ term.output input = result ∧
      ∀ other ∈ terms, other.guard.eval input = true →
        term.time.eval input ≤ other.time.eval input := by
  unfold evaluate at found
  obtain ⟨selected, chosen, output⟩ := Option.map_eq_some_iff.mp found
  have member := List.mem_of_find?_eq_some chosen
  have enabled := List.find?_some chosen
  obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
  have least := (winnerGuard_eval terms valid original belongs input).mp enabled
  exact ⟨original, belongs, least.1, output, least.2⟩

/-- Failure of the finite scan is equivalent to absence of any enabled raw candidate. -/
theorem evaluate_winners_none_iff (terms : List (Candidate degree))
    (valid : ∀ term ∈ terms, term.Valid) (input : ℤ) :
    evaluate (winners terms) input = none ↔
      ¬ ∃ term ∈ terms, term.guard.eval input = true := by
  have detected : (evaluate (winners terms) input).isSome ↔
      ∃ term ∈ terms, term.guard.eval input = true := by
    change (((winners terms).find? (fun term => term.guard.eval input)).map
      (fun term => term.output input)).isSome ↔ _
    simp only [Option.isSome_map, List.find?_isSome]
    exact (winners_enabled_iff terms valid input).symm
  constructor
  · intro missing enabled
    have present := detected.mpr enabled
    simp [missing] at present
  · intro absent
    cases result : evaluate (winners terms) input with
    | none => rfl
    | some output =>
        have present : (evaluate (winners terms) input).isSome := by simp [result]
        exact (absent (detected.mp present)).elim

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

def Guard.tailBound : Guard → ℕ
  | .constant _ => 0
  | .nonneg _ offset => offset.natAbs
  | .divides divisor _ offset => if divisor = 0 then offset.natAbs else 0
  | .conj first second | .disj first second => max first.tailBound second.tailBound
  | .neg term => term.tailBound

def Guard.tailPeriod : Guard → ℕ
  | .constant _ | .nonneg _ _ => 1
  | .divides divisor _ _ => if divisor = 0 then 1 else divisor.natAbs
  | .conj first second | .disj first second => first.tailPeriod * second.tailPeriod
  | .neg term => term.tailPeriod

theorem Guard.tailPeriod_pos (term : Guard) : 0 < term.tailPeriod := by
  induction term with
  | constant _ | nonneg _ _ => exact Nat.zero_lt_one
  | divides divisor slope offset =>
    by_cases zero : divisor = 0
    · simp [Guard.tailPeriod, zero]
    · simp [Guard.tailPeriod, zero]
  | conj first second first_positive second_positive =>
    exact Nat.mul_pos first_positive second_positive
  | disj first second first_positive second_positive =>
    exact Nat.mul_pos first_positive second_positive
  | neg term positive => exact positive

private theorem nonneg_far_right (slope offset input : ℤ) (moving : slope ≠ 0)
    (beyond : (offset.natAbs : ℤ) < input) :
    (0 ≤ slope * input + offset) ↔ 0 < slope := by
  have upper := Int.le_natAbs (a := offset)
  have lower := Int.le_natAbs (a := -offset)
  rw [Int.natAbs_neg] at lower
  have input_nonnegative : 0 ≤ input := by omega
  rcases lt_or_gt_of_ne moving with falling | rising
  · have decay : slope * input ≤ -input := by
      simpa using mul_le_mul_of_nonneg_right (show slope ≤ -1 by omega) input_nonnegative
    exact iff_of_false (by omega) (by omega)
  · have growth : input ≤ slope * input := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ slope by omega) input_nonnegative
    exact iff_of_true (by omega) rising

private theorem nonneg_same_tail (slope offset first second : ℤ)
    (side : ((offset.natAbs : ℤ) < first ∧ (offset.natAbs : ℤ) < second) ∨
      (first < -(offset.natAbs : ℤ) ∧ second < -(offset.natAbs : ℤ))) :
    (0 ≤ slope * first + offset) ↔ 0 ≤ slope * second + offset := by
  by_cases fixed : slope = 0
  · simp [fixed]
  rcases side with right | left
  · exact (nonneg_far_right slope offset first fixed right.1).trans
      (nonneg_far_right slope offset second fixed right.2).symm
  · have one := nonneg_far_right (-slope) offset (-first) (neg_ne_zero.mpr fixed) (by omega)
    have two := nonneg_far_right (-slope) offset (-second) (neg_ne_zero.mpr fixed) (by omega)
    simpa only [neg_mul_neg] using one.trans two.symm

private theorem same_tail_of_le {bound smaller : ℕ} (bounded : smaller ≤ bound)
    {first second : ℤ}
    (side : ((bound : ℤ) < first ∧ (bound : ℤ) < second) ∨
      (first < -(bound : ℤ) ∧ second < -(bound : ℤ))) :
    ((smaller : ℤ) < first ∧ (smaller : ℤ) < second) ∨
      (first < -(smaller : ℤ) ∧ second < -(smaller : ℤ)) := by
  rcases side with right | left
  · left; constructor <;> omega
  · right; constructor <;> omega

theorem Guard.tail_periodic (term : Guard) (first second : ℤ)
    (side : ((term.tailBound : ℤ) < first ∧ (term.tailBound : ℤ) < second) ∨
      (first < -(term.tailBound : ℤ) ∧ second < -(term.tailBound : ℤ)))
    (congruent : (term.tailPeriod : ℤ) ∣ first - second) :
    term.eval first = term.eval second := by
  induction term with
  | constant value => rfl
  | nonneg slope offset =>
    exact decide_eq_decide.mpr (nonneg_same_tail slope offset first second side)
  | divides divisor slope offset =>
    by_cases zero : divisor = 0
    · have positive := nonneg_same_tail slope offset first second (by simpa [Guard.tailBound, zero] using side)
      have negative := nonneg_same_tail (-slope) (-offset) first second (by
        simpa [Guard.tailBound, zero, Int.natAbs_neg] using side)
      have equal_zero : (slope * first + offset = 0) ↔ slope * second + offset = 0 := by
        constructor
        · intro equal
          have lower := positive.mp (by omega)
          have upper := negative.mp (by nlinarith)
          nlinarith
        · intro equal
          have lower := positive.mpr (by omega)
          have upper := negative.mpr (by nlinarith)
          nlinarith
      simpa only [Guard.eval, zero, zero_dvd_iff] using decide_eq_decide.mpr equal_zero
    · have divisor_difference : divisor ∣ first - second :=
        Int.natAbs_dvd.mp (by simpa [Guard.tailPeriod, zero] using congruent)
      have affine_difference : divisor ∣ (slope * first + offset) - (slope * second + offset) := by
        obtain ⟨multiple, equation⟩ := divisor_difference
        refine ⟨slope * multiple, ?_⟩
        calc
          _ = slope * (first - second) := by ring
          _ = _ := by rw [equation]; ring
      exact decide_eq_decide.mpr (Int.dvd_iff_dvd_of_dvd_sub affine_difference)
  | conj left right left_periodic right_periodic =>
    have left_side := same_tail_of_le (Nat.le_max_left left.tailBound right.tailBound) side
    have right_side := same_tail_of_le (Nat.le_max_right left.tailBound right.tailBound) side
    change ((left.tailPeriod * right.tailPeriod : ℕ) : ℤ) ∣ first - second at congruent
    rw [Nat.cast_mul] at congruent
    have left_modulus : (left.tailPeriod : ℤ) ∣ first - second :=
      (show (left.tailPeriod : ℤ) ∣ (left.tailPeriod : ℤ) * (right.tailPeriod : ℤ)
        from ⟨right.tailPeriod, rfl⟩).trans congruent
    have right_modulus : (right.tailPeriod : ℤ) ∣ first - second :=
      (show (right.tailPeriod : ℤ) ∣ (left.tailPeriod : ℤ) * (right.tailPeriod : ℤ)
        from ⟨left.tailPeriod, by ring⟩).trans congruent
    simp only [Guard.eval, left_periodic left_side left_modulus, right_periodic right_side right_modulus]
  | disj left right left_periodic right_periodic =>
    have left_side := same_tail_of_le (Nat.le_max_left left.tailBound right.tailBound) side
    have right_side := same_tail_of_le (Nat.le_max_right left.tailBound right.tailBound) side
    change ((left.tailPeriod * right.tailPeriod : ℕ) : ℤ) ∣ first - second at congruent
    rw [Nat.cast_mul] at congruent
    have left_modulus : (left.tailPeriod : ℤ) ∣ first - second :=
      (show (left.tailPeriod : ℤ) ∣ (left.tailPeriod : ℤ) * (right.tailPeriod : ℤ)
        from ⟨right.tailPeriod, rfl⟩).trans congruent
    have right_modulus : (right.tailPeriod : ℤ) ∣ first - second :=
      (show (right.tailPeriod : ℤ) ∣ (left.tailPeriod : ℤ) * (right.tailPeriod : ℤ)
        from ⟨left.tailPeriod, by ring⟩).trans congruent
    simp only [Guard.eval, left_periodic left_side left_modulus, right_periodic right_side right_modulus]
  | neg term periodic =>
    simp only [Guard.eval, periodic side congruent]

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

theorem far_phase_line (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (phase : Fin (lasso program (point, root)).2) (count : ℕ) :
    ((farNext program)^[(lasso program (point, root)).1 + phase.val +
      (lasso program (point, root)).2 * count]) (point + input • direction, root) =
      ((((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1 +
          input • direction + count • cycleDrift program (point, root),
        (((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).2) := by
  rw [far_orbit_line program point direction root input,
    far_decomposition program (point, root) phase count]
  apply Prod.ext
  · dsimp only
    abel
  · rfl

/-- All periodic phases of the original program, compiled uniformly in the line parameter. -/
def tailTable (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Candidate degree) :=
  let cycle := lasso program (point, root)
  let drift := cycleDrift program (point, root)
  (List.finRange cycle.2).flatMap fun phase =>
    let entry := cycle.1 + phase.val
    let state := ((farNext program)^[entry]) (point, root)
    [instant (.constant (program.stop state.2)) entry state.1 direction state.2] ++
      (((leftEvents program).sort (· ≤ ·)).map fun target =>
        phaseCandidate state.1 direction drift state.2 entry cycle.2 true target) ++
      (((rightEvents program).sort (· ≤ ·)).map fun target =>
        phaseCandidate state.1 direction drift state.2 entry cycle.2 false target)

theorem tailTable_valid (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) :
    ∀ term ∈ tailTable program point direction root, term.Valid := by
  intro term belongs
  obtain ⟨phase, _, belongs⟩ := List.mem_flatMap.mp belongs
  rcases List.mem_append.mp belongs with first | right
  · rcases List.mem_append.mp first with stopped | left
    · obtain rfl := List.mem_singleton.mp stopped
      exact instant_valid _ _ _ _ _
    · obtain ⟨target, _, rfl⟩ := List.mem_map.mp left
      exact phaseCandidate_valid _ _ _ _ _ _ _ _
  · obtain ⟨target, _, rfl⟩ := List.mem_map.mp right
    exact phaseCandidate_valid _ _ _ _ _ _ _ _

private theorem phase_axis_sound (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (phase : Fin (lasso program (point, root)).2) (axis : Bool) (target : ℤ)
    (belongs : target ∈ if axis then leftEvents program else rightEvents program) :
    let entry := (lasso program (point, root)).1 + phase.val
    let state := ((farNext program)^[entry]) (point, root)
    let term := phaseCandidate state.1 direction (cycleDrift program (point, root))
      state.2 entry (lasso program (point, root)).2 axis target
    term.guard.eval input = true →
      ∃ time, (lasso program (point, root)).1 ≤ time ∧
        term.output input = (time, ((farNext program)^[time]) (point + input • direction, root)) ∧
        visit program.stop (leftEvents program) (rightEvents program)
          (((farNext program)^[time]) (point + input • direction, root)) := by
  dsimp only
  intro enabled
  obtain ⟨count, found⟩ := (phaseCandidate_enabled_iff _ _ _ _ _ _ _ _ _).mp enabled
  refine ⟨(lasso program (point, root)).1 + phase.val +
      (lasso program (point, root)).2 * count, by omega, ?_, ?_⟩
  · rw [phaseCandidate_output_of_hit _ _ _ _ _ _ _ _ _ _ found,
      far_phase_line program point direction root input phase count]
  · rw [far_phase_line program point direction root input phase count]
    have reaches := ((linearHit_some_iff _ _ _ _).mp found).1
    cases axis
    · apply Or.inr
      apply Or.inr
      have same :
          ((((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1 +
            input • direction + count • cycleDrift program (point, root)).2 = target := by
        simpa [axisCoordinate, zsmul_eq_mul, nsmul_eq_mul, mul_comm, add_comm, add_left_comm,
          add_assoc] using reaches
      rw [same]
      exact belongs
    · apply Or.inr
      apply Or.inl
      have same :
          ((((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1 +
            input • direction + count • cycleDrift program (point, root)).1 = target := by
        simpa [axisCoordinate, zsmul_eq_mul, nsmul_eq_mul, mul_comm, add_comm, add_left_comm,
          add_assoc] using reaches
      rw [same]
      exact belongs

theorem tailTable_sound (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (belongs : term ∈ tailTable program point direction root)
    (enabled : term.guard.eval input = true) :
    ∃ time, (lasso program (point, root)).1 ≤ time ∧
      term.output input = (time, ((farNext program)^[time]) (point + input • direction, root)) ∧
      visit program.stop (leftEvents program) (rightEvents program)
        (((farNext program)^[time]) (point + input • direction, root)) := by
  obtain ⟨phase, _, belongs⟩ := List.mem_flatMap.mp belongs
  rcases List.mem_append.mp belongs with first | right
  · rcases List.mem_append.mp first with stopped | left
    · obtain rfl := List.mem_singleton.mp stopped
      refine ⟨(lasso program (point, root)).1 + phase.val, by omega, ?_, ?_⟩
      · rw [instant_output, far_orbit_line]
      · rw [far_orbit_line]
        exact Or.inl enabled
    · obtain ⟨target, targetIn, rfl⟩ := List.mem_map.mp left
      exact phase_axis_sound program point direction root input phase true target
        ((Finset.mem_sort (· ≤ ·)).mp targetIn) enabled
  · obtain ⟨target, targetIn, rfl⟩ := List.mem_map.mp right
    exact phase_axis_sound program point direction root input phase false target
      ((Finset.mem_sort (· ≤ ·)).mp targetIn) enabled

private theorem phase_axis_mem (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree)
    (phase : Fin (lasso program (point, root)).2) (axis : Bool) (target : ℤ)
    (belongs : target ∈ if axis then leftEvents program else rightEvents program) :
    phaseCandidate
      (((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1
      direction (cycleDrift program (point, root))
      (((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).2
      ((lasso program (point, root)).1 + phase.val) (lasso program (point, root)).2 axis target ∈
      tailTable program point direction root := by
  apply List.mem_flatMap.mpr
  refine ⟨phase, by simp, ?_⟩
  cases axis
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨target, (Finset.mem_sort (· ≤ ·)).mpr belongs, rfl⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨target, (Finset.mem_sort (· ≤ ·)).mpr belongs, rfl⟩

private theorem phase_axis_before (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (phase : Fin (lasso program (point, root)).2) (count : ℕ) (axis : Bool) (target : ℤ)
    (belongs : target ∈ if axis then leftEvents program else rightEvents program)
    (reaches : axisCoordinate axis direction * input +
      axisCoordinate axis (((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1 +
        (count : ℤ) * axisCoordinate axis (cycleDrift program (point, root)) = target) :
    ∃ term ∈ tailTable program point direction root, term.guard.eval input = true ∧
      (term.output input).1 ≤ (lasso program (point, root)).1 + phase.val +
        (lasso program (point, root)).2 * count := by
  obtain ⟨first, found, before⟩ := linearHit_before _ _ _ count reaches
  let state := ((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)
  let term := phaseCandidate state.1 direction (cycleDrift program (point, root)) state.2
    ((lasso program (point, root)).1 + phase.val) (lasso program (point, root)).2 axis target
  refine ⟨term, phase_axis_mem program point direction root phase axis target belongs,
    (phaseCandidate_enabled_iff _ _ _ _ _ _ _ _ _).mpr ⟨first, found⟩, ?_⟩
  dsimp only [term]
  rw [phaseCandidate_output_of_hit _ _ _ _ _ _ _ _ _ _ found]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ before) _

/-- Every event in the far periodic tail has an enabled candidate no later than itself. -/
theorem tailTable_before (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (time : ℕ)
    (after : (lasso program (point, root)).1 ≤ time)
    (hits : visit program.stop (leftEvents program) (rightEvents program)
      (((farNext program)^[time]) (point + input • direction, root))) :
    ∃ term ∈ tailTable program point direction root, term.guard.eval input = true ∧
      (term.output input).1 ≤ time := by
  let entry := (lasso program (point, root)).1
  let period := (lasso program (point, root)).2
  have positive : 0 < period := (lasso_spec program (point, root)).2.1
  let phase : Fin period := ⟨(time - entry) % period, Nat.mod_lt _ positive⟩
  let count := (time - entry) / period
  let state := ((farNext program)^[entry + phase.val]) (point, root)
  have stamp : entry + phase.val + period * count = time := by
    have divided := Nat.mod_add_div (time - entry) period
    dsimp only [phase, count]
    change entry ≤ time at after
    omega
  have phased : visit program.stop (leftEvents program) (rightEvents program)
      (state.1 + input • direction + count • cycleDrift program (point, root), state.2) := by
    rw [← stamp, far_phase_line program point direction root input phase count] at hits
    exact hits
  rcases phased with stopped | left | right
  · let term := instant (.constant (program.stop state.2)) (entry + phase.val)
      state.1 direction state.2
    refine ⟨term, List.mem_flatMap.mpr ⟨phase, by simp, ?_⟩, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (by simp [term, state, entry]))
    · exact stopped
    · dsimp only [term]
      rw [instant_output]
      rw [← stamp]
      omega
  · let target := (state.1 + input • direction + count • cycleDrift program (point, root)).1
    have reaches : axisCoordinate true direction * input + axisCoordinate true state.1 +
        (count : ℤ) * axisCoordinate true (cycleDrift program (point, root)) = target := by
      simp [target, axisCoordinate, zsmul_eq_mul, nsmul_eq_mul]
      ring
    obtain ⟨term, belongs, enabled, before⟩ :=
      phase_axis_before program point direction root input phase count true target left reaches
    refine ⟨term, belongs, enabled, ?_⟩
    rw [← stamp]
    exact before
  · let target := (state.1 + input • direction + count • cycleDrift program (point, root)).2
    have reaches : axisCoordinate false direction * input + axisCoordinate false state.1 +
        (count : ℤ) * axisCoordinate false (cycleDrift program (point, root)) = target := by
      simp [target, axisCoordinate, zsmul_eq_mul, nsmul_eq_mul]
      ring
    obtain ⟨term, belongs, enabled, before⟩ :=
      phase_axis_before program point direction root input phase count false target right reaches
    refine ⟨term, belongs, enabled, ?_⟩
    rw [← stamp]
    exact before

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- Native path data compile once to finitely many guarded event candidates. -/
def rawFarTable (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Candidate degree) :=
  prefixTable program point direction root ++ tailTable program point direction root

def farTable (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Candidate degree) :=
  winners (rawFarTable program point direction root)

theorem rawFarTable_valid (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) :
    ∀ term ∈ rawFarTable program point direction root, term.Valid := by
  intro term member
  rcases List.mem_append.mp member with early | tail
  · exact prefixTable_valid program point direction root term early
  · exact tailTable_valid program point direction root term tail

theorem farTable_valid (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) :
    ∀ term ∈ farTable program point direction root, term.Valid :=
  winners_valid (rawFarTable program point direction root)
    (rawFarTable_valid program point direction root)

theorem rawFarTable_sound (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (member : term ∈ rawFarTable program point direction root)
    (enabled : term.guard.eval input = true) :
    ∃ time, term.output input =
      (time, ((farNext program)^[time]) (point + input • direction, root)) ∧
      visit program.stop (leftEvents program) (rightEvents program)
        (((farNext program)^[time]) (point + input • direction, root)) := by
  rcases List.mem_append.mp member with early | tail
  · obtain ⟨time, _, result⟩ := prefixTable_sound program point direction root input term early enabled
    exact ⟨time, result⟩
  · obtain ⟨time, _, result⟩ := tailTable_sound program point direction root input term tail enabled
    exact ⟨time, result⟩

theorem rawFarTable_before (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (time : ℕ)
    (hits : visit program.stop (leftEvents program) (rightEvents program)
      (((farNext program)^[time]) (point + input • direction, root))) :
    ∃ term ∈ rawFarTable program point direction root, term.guard.eval input = true ∧
      (term.output input).1 ≤ time := by
  by_cases early : time < (lasso program (point, root)).1
  · obtain ⟨term, member, enabled, result⟩ :=
      prefixTable_complete program point direction root input time early hits
    exact ⟨term, List.mem_append.mpr (Or.inl member), enabled, by rw [result]⟩
  · obtain ⟨term, member, enabled, before⟩ :=
      tailTable_before program point direction root input time (by omega) hits
    exact ⟨term, List.mem_append.mpr (Or.inr member), enabled, before⟩

private theorem raw_min_first (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (member : term ∈ rawFarTable program point direction root)
    (enabled : term.guard.eval input = true)
    (least : ∀ other ∈ rawFarTable program point direction root, other.guard.eval input = true →
      term.time.eval input ≤ other.time.eval input) :
    ∃ time, firstFar program (point + input • direction, root) = some time ∧
      term.output input = (time, ((farNext program)^[time]) (point + input • direction, root)) := by
  obtain ⟨time, output, hit⟩ := rawFarTable_sound program point direction root input term member enabled
  refine ⟨time, ?_, output⟩
  apply (firstCandidate?_some_iff
    (fun count => ((farNext program)^[count]) (point + input • direction, root)) program.stop
    (leftEvents program) (rightEvents program)
    (lasso program (point + input • direction, root)).1
    (lasso program (point + input • direction, root)).2
    (lasso_spec program (point + input • direction, root)).2.1
    (cycleDrift program (point + input • direction, root))
    (far_decomposition program (point + input • direction, root)) time).mpr
  refine ⟨hit, ?_⟩
  intro later event
  obtain ⟨other, belongs, active, before⟩ :=
    rawFarTable_before program point direction root input later event
  have smaller := least other belongs active
  rw [← Candidate.output_time_cast term (rawFarTable_valid program point direction root term member)
      input enabled,
    ← Candidate.output_time_cast other (rawFarTable_valid program point direction root other belongs)
      input active] at smaller
  have natural : (term.output input).1 ≤ (other.output input).1 := by exact_mod_cast smaller
  have compared := natural.trans before
  simpa only [output] using compared

/-- Every winning piece gives the same first event of the original far analysis. -/
theorem farTable_each (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (member : term ∈ farTable program point direction root)
    (enabled : term.guard.eval input = true) :
    (firstFar program (point + input • direction, root)).map
      (fun time => (time, ((farNext program)^[time]) (point + input • direction, root))) =
        some (term.output input) := by
  obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
  have minimum := (winnerGuard_eval (rawFarTable program point direction root)
    (rawFarTable_valid program point direction root) original belongs input).mp enabled
  obtain ⟨time, first, output⟩ := raw_min_first program point direction root input
    original belongs minimum.1 minimum.2
  rw [first]
  exact congrArg some output.symm

/-- A returned event always activates a piece in the compiled finite table. -/
theorem farTable_complete (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (time : ℕ)
    (found : firstFar program (point + input • direction, root) = some time) :
    ∃ term ∈ farTable program point direction root, term.guard.eval input = true := by
  have hit : visit program.stop (leftEvents program) (rightEvents program)
      (((farNext program)^[time]) (point + input • direction, root)) := by
    simpa [visit, stop, event] using (firstFar_first program _ found).1
  obtain ⟨term, member, enabled, _⟩ := rawFarTable_before program point direction root input time hit
  exact (winners_enabled_iff (rawFarTable program point direction root)
    (rawFarTable_valid program point direction root) input).mp ⟨term, member, enabled⟩

/-- One finite symbolic table computes the far first event for every integer parameter. -/
theorem farTable_correct (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) :
    evaluate (farTable program point direction root) input =
      (firstFar program (point + input • direction, root)).map
        (fun time => (time, ((farNext program)^[time]) (point + input • direction, root))) := by
  cases computed : evaluate (farTable program point direction root) input with
  | none =>
    cases first : firstFar program (point + input • direction, root) with
    | none => rfl
    | some time =>
      obtain ⟨term, member, enabled⟩ := farTable_complete program point direction root input time first
      have absent := (evaluate_winners_none_iff (rawFarTable program point direction root)
        (rawFarTable_valid program point direction root) input).mp computed
      obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
      have active := (winnerGuard_eval (rawFarTable program point direction root)
        (rawFarTable_valid program point direction root) original belongs input).mp enabled
      exact (absent ⟨original, belongs, active.1⟩).elim
  | some result =>
    unfold evaluate at computed
    obtain ⟨term, chosen, output⟩ := Option.map_eq_some_iff.mp computed
    have enabled := List.find?_some chosen
    have correct := farTable_each program point direction root input term
      (List.mem_of_find?_eq_some chosen) enabled
    rw [output] at correct
    exact correct.symm

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

variable {degree : ℕ}

def shiftUnder (parent : Guard) (term : Candidate degree) : Candidate degree :=
  { term with
    guard := .conj parent term.guard
    time := { term.time with offset := term.time.offset + term.time.denominator } }

theorem shiftUnder_valid (parent : Guard) (term : Candidate degree) (valid : term.Valid) :
    (shiftUnder parent term).Valid := by
  intro input enabled
  have active : term.guard.eval input = true := by
    exact (Bool.and_eq_true_iff.mp enabled).2
  have data := valid input active
  have old_exact : term.time.denominator ∣ term.time.numerator input := by
    simpa [Affine.exact, Affine.numerator, Guard.eval] using data.1
  have old_nonneg : 0 ≤ term.time.numerator input := by
    simpa [Affine.nonneg, Affine.numerator, Guard.eval] using data.2.1
  refine ⟨?_, ?_, data.2.2.1, data.2.2.2⟩
  · simpa [shiftUnder, Affine.exact, Affine.numerator, Guard.eval, add_assoc] using
      old_exact.add (dvd_refl term.time.denominator)
  · simpa [shiftUnder, Affine.nonneg, Affine.numerator, Guard.eval, add_assoc] using
      add_nonneg old_nonneg (le_of_lt term.time.positive)

theorem shiftUnder_output_of_enabled (parent : Guard) (term : Candidate degree)
    (valid : term.Valid) (input : ℤ) (enabled : (shiftUnder parent term).guard.eval input = true) :
    (shiftUnder parent term).output input = ((term.output input).1 + 1, (term.output input).2) := by
  have active : term.guard.eval input = true := (Bool.and_eq_true_iff.mp enabled).2
  have data := valid input active
  have time_shift : (shiftUnder parent term).time.eval input = term.time.eval input + 1 := by
    apply Affine.eval_eq_of_mul
    have old_value := term.time.eval_mul input data.1
    dsimp only [shiftUnder, Affine.numerator] at old_value ⊢
    nlinarith
  have nonnegative := term.time.eval_nonneg input data.2.1
  change ((shiftUnder parent term).time.eval input |>.toNat,
      ((term.left.eval input, term.right.eval input), term.root)) = _
  rw [time_shift, Int.toNat_add nonnegative (by decide : (0 : ℤ) ≤ 1)]
  rfl

/-- A scan is exact when every enabled entry is correct and every result is covered. -/
theorem evaluate_eq_of_sound_complete (terms : List (Candidate degree)) (input : ℤ)
    (result : Option (ℕ × Returns.State degree))
    (sound : ∀ term ∈ terms, term.guard.eval input = true → result = some (term.output input))
    (complete : ∀ value, result = some value → ∃ term ∈ terms, term.guard.eval input = true) :
    evaluate terms input = result := by
  unfold evaluate
  cases chosen : terms.find? (fun term => term.guard.eval input) with
  | none =>
    simp only [Option.map_none]
    cases output : result with
    | none => rfl
    | some value =>
      obtain ⟨term, member, enabled⟩ := complete value output
      have excluded := List.find?_eq_none.mp chosen term member
      exact (excluded enabled).elim
  | some term =>
    simp only [Option.map_some]
    exact (sound term (List.mem_of_find?_eq_some chosen)
      (List.find?_some (p := fun term : Candidate degree => term.guard.eval input) chosen)).symm

open CoupledContinuation Returns

variable [NeZero degree]

/-- Compile stopping or one original native word followed by its far excursion. -/
def nativeTable (program : CoupledContinuation.Program degree) (point direction : ℤ × ℤ)
    (root : Fin degree) : List (Candidate degree) :=
  if program.stop root then [instant (.constant true) 0 point direction root]
  else (rootPieces program point direction root).flatMap fun piece =>
    (farTable program (point + displacement program root) direction piece.2).map
      (shiftUnder piece.1)

theorem nativeTable_valid (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) :
    ∀ term ∈ nativeTable program point direction root, term.Valid := by
  intro term member
  by_cases stopped : program.stop root = true
  · have same : term = instant (.constant true) 0 point direction root := by
      simpa [nativeTable, stopped] using member
    rw [same]
    exact instant_valid _ _ _ _ _
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    simp only [nativeTable, running, Bool.false_eq_true, ite_false] at member
    obtain ⟨piece, root_member, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨far, far_member, rfl⟩ := List.mem_map.mp mapped
    exact shiftUnder_valid piece.1 far
      (farTable_valid program (point + displacement program root) direction piece.2 far far_member)

theorem nativeTable_each (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (term : Candidate degree) (member : term ∈ nativeTable program point direction root)
    (enabled : term.guard.eval input = true) :
    nextEvent program (point + input • direction, root) = some (term.output input) := by
  by_cases stopped : program.stop root = true
  · have same : term = instant (.constant true) 0 point direction root := by
      simpa [nativeTable, stopped] using member
    rw [same, instant_output]
    simp [nextEvent, stop, stopped]
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    simp only [nativeTable, running, Bool.false_eq_true, ite_false] at member
    obtain ⟨piece, root_member, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨far, far_member, rfl⟩ := List.mem_map.mp mapped
    have active := Bool.and_eq_true_iff.mp enabled
    have first := rootPieces_sound program point direction root input root_member active.1
    have farther := farTable_each program (point + displacement program root) direction piece.2
      input far far_member active.2
    have valid := farTable_valid program (point + displacement program root) direction piece.2
      far far_member
    rw [shiftUnder_output_of_enabled piece.1 far valid input enabled]
    have shifted := congrArg
      (Option.map fun result : ℕ × State degree => (result.1 + 1, result.2)) farther
    simp only [nextEvent, stop, running, Bool.false_eq_true, ite_false]
    rw [first]
    simpa only [Option.map_map, Function.comp_def, Option.map_some] using shifted

theorem nativeTable_complete (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ)
    (result : ℕ × State degree)
    (found : nextEvent program (point + input • direction, root) = some result) :
    ∃ term ∈ nativeTable program point direction root, term.guard.eval input = true := by
  by_cases stopped : program.stop root = true
  · refine ⟨instant (.constant true) 0 point direction root, ?_, rfl⟩
    simp [nativeTable, stopped]
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    obtain ⟨piece, root_member, active⟩ := rootPieces_complete program point direction root input
    have first := rootPieces_sound program point direction root input root_member active
    have mapped : (firstFar program
        (point + displacement program root + input • direction, piece.2)).map
        (fun time => (time + 1, ((farNext program)^[time])
          (point + displacement program root + input • direction, piece.2))) = some result := by
      simp only [nextEvent, stop, running, Bool.false_eq_true, ite_false] at found
      rw [first] at found
      exact found
    obtain ⟨time, chosen, _⟩ := Option.map_eq_some_iff.mp mapped
    obtain ⟨far, far_member, far_active⟩ := farTable_complete program
      (point + displacement program root) direction piece.2 input time chosen
    refine ⟨shiftUnder piece.1 far, ?_, ?_⟩
    · simp only [nativeTable, running, Bool.false_eq_true, ite_false]
      exact List.mem_flatMap.mpr ⟨piece, root_member,
        List.mem_map.mpr ⟨far, far_member, rfl⟩⟩
    · simp [shiftUnder, Guard.eval, active, far_active]

/-- A single finite table agrees with the native first-event algorithm on every parameter. -/
theorem nativeTable_correct (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) :
    evaluate (nativeTable program point direction root) input =
      nextEvent program (point + input • direction, root) :=
  evaluate_eq_of_sound_complete _ _ _
    (nativeTable_each program point direction root input)
    (nativeTable_complete program point direction root input)

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- A selected symbolic entry denotes transport by the original stopped program. -/
theorem nativeTable_transport (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (labels : Labels)
    (initial : observe labels = (point + input • direction, root))
    {time : ℕ} {target : State degree}
    (computed : evaluate (nativeTable program point direction root) input = some (time, target)) :
    observe ((program.nextInt^[time]) labels) = target ∧
      StateTransition.Reaches program.step (Labels.prepare labels)
        (Labels.prepare ((program.nextInt^[time]) labels)) := by
  have found : nextEvent program (observe labels) = some (time, target) := by
    rw [initial, ← nativeTable_correct]
    exact computed
  exact ⟨(nextEvent_native program labels found).2, nextEvent_native_reaches program labels found⟩
/-- An empty symbolic table result certifies native event-free divergence. -/
theorem nativeTable_escape (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (input : ℤ) (labels : Labels)
    (initial : observe labels = (point + input • direction, root))
    (empty : evaluate (nativeTable program point direction root) input = none) :
    ¬ (program.eval (Labels.prepare labels)).Dom := by
  apply nextEvent_none_diverges program labels
  rw [initial, ← nativeTable_correct]
  exact empty

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

def Guard.pullback (parameter : Affine) : Guard → Guard
  | .constant value => .constant value
  | .nonneg slope offset =>
      .nonneg (slope * parameter.slope) (slope * parameter.offset + offset * parameter.denominator)
  | .divides divisor slope offset =>
      .divides (divisor * parameter.denominator) (slope * parameter.slope)
        (slope * parameter.offset + offset * parameter.denominator)
  | .conj first second => .conj (Guard.pullback parameter first) (Guard.pullback parameter second)
  | .disj first second => .disj (Guard.pullback parameter first) (Guard.pullback parameter second)
  | .neg term => .neg (Guard.pullback parameter term)

theorem Guard.pullback_eval (parameter : Affine) (term : Guard) (input : ℤ)
    (integral : parameter.exact.eval input = true) :
    (Guard.pullback parameter term).eval input = term.eval (parameter.eval input) := by
  have scaled (slope offset : ℤ) :
      (slope * parameter.slope) * input +
          (slope * parameter.offset + offset * parameter.denominator) =
        (slope * parameter.eval input + offset) * parameter.denominator := by
    calc
      _ = slope * parameter.numerator input + offset * parameter.denominator := by
        dsimp [Affine.numerator]
        ring
      _ = _ := by rw [← parameter.eval_mul input integral]; ring
  induction term with
  | constant value => rfl
  | nonneg slope offset =>
    change decide (0 ≤ (slope * parameter.slope) * input +
      (slope * parameter.offset + offset * parameter.denominator)) =
        decide (0 ≤ slope * parameter.eval input + offset)
    rw [scaled]
    exact decide_eq_decide.mpr (mul_nonneg_iff_of_pos_right parameter.positive)
  | divides divisor slope offset =>
    change decide ((divisor * parameter.denominator) ∣ (slope * parameter.slope) * input +
      (slope * parameter.offset + offset * parameter.denominator)) =
        decide (divisor ∣ slope * parameter.eval input + offset)
    rw [scaled]
    exact decide_eq_decide.mpr (Int.mul_dvd_mul_iff_right (ne_of_gt parameter.positive))
  | conj first second first_correct second_correct =>
    simp only [Guard.pullback, Guard.eval, first_correct, second_correct]
  | disj first second first_correct second_correct =>
    simp only [Guard.pullback, Guard.eval, first_correct, second_correct]
  | neg term correct =>
    simp only [Guard.pullback, Guard.eval, correct]

end Monodromy.Research.Symbolic

namespace Monodromy.Research.Symbolic

/-- Change integer charts by `z = source * u` and `w = target * v`. -/
def Affine.rescale (source target : ℕ) (positive : 0 < source) (term : Affine) : Affine where
  slope := (target : ℤ) * term.slope
  offset := (source : ℤ) * (target : ℤ) * term.offset
  denominator := (source : ℤ) * term.denominator
  positive := mul_pos (by exact_mod_cast positive) term.positive

/-- The inverse source chart retains its exact divisibility domain. -/
def Affine.unscale (source : ℕ) (positive : 0 < source) : Affine where
  slope := 1
  offset := 0
  denominator := source
  positive := by exact_mod_cast positive

theorem Affine.unscale_image (source : ℕ) (positive : 0 < source) (input : ℤ) :
    (Affine.unscale source positive).exact.eval ((source : ℤ) * input) = true ∧
      (Affine.unscale source positive).eval ((source : ℤ) * input) = input := by
  have numerator : (Affine.unscale source positive).numerator ((source : ℤ) * input) =
      input * (Affine.unscale source positive).denominator := by
    dsimp [Affine.unscale, Affine.numerator]
    ring
  constructor
  · change decide ((source : ℤ) ∣ 1 * ((source : ℤ) * input) + 0) = true
    simp
  · exact Affine.eval_eq_of_mul _ _ _ numerator

/-- Old exactness implies new exactness; the converse may fail under target scaling. -/
theorem Affine.rescale_exact_eval (source target : ℕ) (positive : 0 < source)
    (term : Affine) (input : ℤ) (exact : term.exact.eval input = true) :
    (term.rescale source target positive).exact.eval ((source : ℤ) * input) = true ∧
      (term.rescale source target positive).eval ((source : ℤ) * input) =
        (target : ℤ) * term.eval input := by
  have old := Affine.eval_mul term input exact
  have numerator : (term.rescale source target positive).numerator ((source : ℤ) * input) =
      ((target : ℤ) * term.eval input) * (term.rescale source target positive).denominator := by
    change (target : ℤ) * term.slope * ((source : ℤ) * input) +
      (source : ℤ) * target * term.offset =
        ((target : ℤ) * term.eval input) * ((source : ℤ) * term.denominator)
    change term.eval input * term.denominator = term.slope * input + term.offset at old
    calc
      _ = (source : ℤ) * target * (term.slope * input + term.offset) := by ring
      _ = _ := by rw [← old]; ring
  constructor
  · simp only [Affine.exact, Guard.eval, decide_eq_true_eq]
    change (term.rescale source target positive).denominator ∣
      (term.rescale source target positive).numerator ((source : ℤ) * input)
    rw [numerator]
    exact Int.dvd_mul_left _ _
  · exact Affine.eval_eq_of_mul _ _ _ numerator

/-- Preserve the old guard and old exactness, rather than replacing them by new exactness. -/
def rescaleGuard (source : ℕ) (positive : 0 < source) (term : Affine) (guard : Guard) : Guard :=
  .conj (Affine.unscale source positive).exact
    (.conj (Guard.pullback (Affine.unscale source positive) guard)
      (Guard.pullback (Affine.unscale source positive) term.exact))

theorem rescaleGuard_image (source : ℕ) (positive : 0 < source)
    (term : Affine) (guard : Guard) (input : ℤ) :
    (rescaleGuard source positive term guard).eval ((source : ℤ) * input) = true ↔
      guard.eval input = true ∧ term.exact.eval input = true := by
  have image := Affine.unscale_image source positive input
  simp only [rescaleGuard, Guard.eval, image.1, Bool.true_and]
  rw [Guard.pullback_eval _ _ _ image.1, Guard.pullback_eval _ _ _ image.1, image.2]
  exact Bool.and_eq_true_iff

/-- Guarded execution is preserved exactly on every coded integer input. -/
theorem rescale_execute_iff (source target : ℕ) (source_positive : 0 < source)
    (target_positive : 0 < target) (term : Affine) (guard : Guard) (input output : ℤ) :
    ((rescaleGuard source source_positive term guard).eval ((source : ℤ) * input) = true ∧
      (term.rescale source target source_positive).exact.eval ((source : ℤ) * input) = true ∧
      (term.rescale source target source_positive).eval ((source : ℤ) * input) = (target : ℤ) * output) ↔
    guard.eval input = true ∧ term.exact.eval input = true ∧ term.eval input = output := by
  constructor
  · rintro ⟨enabled, _, value⟩
    obtain ⟨active, old_exact⟩ := (rescaleGuard_image source source_positive term guard input).mp enabled
    have same := (Affine.rescale_exact_eval source target source_positive term input old_exact).2.symm.trans value
    exact ⟨active, old_exact, Int.eq_of_mul_eq_mul_left
      (by exact_mod_cast Nat.ne_of_gt target_positive) same⟩
  · rintro ⟨active, exact, value⟩
    have rescaled := Affine.rescale_exact_eval source target source_positive term input exact
    exact ⟨(rescaleGuard_image source source_positive term guard input).mpr ⟨active, exact⟩,
      rescaled.1, by rw [rescaled.2, value]⟩

/-- The graph scaling inequality gives nonnegative, nonexpanding new coefficients. -/
theorem Affine.rescale_coefficients (source target : ℕ) (positive : 0 < source)
    (term : Affine) (nonnegative : 0 ≤ term.slope)
    (nonexpanding : (target : ℤ) * term.slope ≤ (source : ℤ) * term.denominator) :
    0 ≤ (term.rescale source target positive).slope ∧
      (term.rescale source target positive).slope ≤ (term.rescale source target positive).denominator :=
  ⟨mul_nonneg (Int.natCast_nonneg target) nonnegative, nonexpanding⟩

end Monodromy.Research.Symbolic



namespace Monodromy.Research.Symbolic

/-- Translate integer input and output charts while retaining the exact denominator. -/
def Affine.translate (inputShift outputShift : ℤ) (term : Affine) : Affine :=
  ⟨term.slope, term.slope * inputShift + term.offset + outputShift * term.denominator,
    term.denominator, term.positive⟩

theorem Affine.translate_exact (inputShift outputShift : ℤ) (term : Affine) (input : ℤ) :
    (term.translate inputShift outputShift).exact.eval input = true ↔
      term.exact.eval (input + inputShift) = true := by
  have numerator : (term.translate inputShift outputShift).numerator input =
      term.numerator (input + inputShift) + outputShift * term.denominator := by
    dsimp [Affine.translate, Affine.numerator]
    ring
  simp only [Affine.exact, Guard.eval, decide_eq_true_eq]
  change term.denominator ∣ (term.translate inputShift outputShift).numerator input ↔
    term.denominator ∣ term.numerator (input + inputShift)
  rw [numerator]
  constructor
  · rintro ⟨multiple, equation⟩
    refine ⟨multiple - outputShift, ?_⟩
    nlinarith
  · rintro ⟨multiple, equation⟩
    refine ⟨multiple + outputShift, ?_⟩
    nlinarith

theorem Affine.translate_eval (inputShift outputShift : ℤ) (term : Affine) (input : ℤ)
    (integral : term.exact.eval (input + inputShift) = true) :
    (term.translate inputShift outputShift).eval input = term.eval (input + inputShift) + outputShift := by
  apply Affine.eval_eq_of_mul
  have old := term.eval_mul (input + inputShift) integral
  dsimp only [Affine.translate, Affine.numerator] at old ⊢
  nlinarith

end Monodromy.Research.Symbolic


namespace Monodromy.Research.Symbolic

def Guard.tailSamples (term : Guard) : Finset ℤ :=
  Finset.Icc ((term.tailBound : ℤ) + 1) (term.tailBound + term.tailPeriod) ∪
    Finset.Icc (-(term.tailBound : ℤ) - term.tailPeriod) (-(term.tailBound : ℤ) - 1)

def Guard.isBounded (term : Guard) : Bool :=
  decide (∀ input ∈ term.tailSamples, term.eval input = false)

private theorem right_sample (term : Guard) (input : ℤ) (beyond : (term.tailBound : ℤ) < input) :
    ∃ sample ∈ term.tailSamples, term.eval input = term.eval sample := by
  let sample := (term.tailBound : ℤ) + 1 +
    ((input - ((term.tailBound : ℤ) + 1)) % (term.tailPeriod : ℤ))
  have positive : (0 : ℤ) < term.tailPeriod := by exact_mod_cast term.tailPeriod_pos
  have low := Int.emod_nonneg (input - ((term.tailBound : ℤ) + 1)) (ne_of_gt positive)
  have high := Int.emod_lt_of_pos (input - ((term.tailBound : ℤ) + 1)) positive
  have member : sample ∈ term.tailSamples := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_Icc.mpr
    dsimp only [sample]
    constructor <;> omega
  refine ⟨sample, member, term.tail_periodic input sample (Or.inl ⟨beyond, by dsimp [sample]; omega⟩) ?_⟩
  refine ⟨(input - ((term.tailBound : ℤ) + 1)) / (term.tailPeriod : ℤ), ?_⟩
  have decomposition := Int.mul_ediv_add_emod (input - ((term.tailBound : ℤ) + 1))
    (term.tailPeriod : ℤ)
  dsimp only [sample]
  omega

private theorem left_sample (term : Guard) (input : ℤ) (beyond : input < -(term.tailBound : ℤ)) :
    ∃ sample ∈ term.tailSamples, term.eval input = term.eval sample := by
  let remainder := ((-input - ((term.tailBound : ℤ) + 1)) % (term.tailPeriod : ℤ))
  let sample := -((term.tailBound : ℤ) + 1) - remainder
  have positive : (0 : ℤ) < term.tailPeriod := by exact_mod_cast term.tailPeriod_pos
  have low := Int.emod_nonneg (-input - ((term.tailBound : ℤ) + 1)) (ne_of_gt positive)
  have high := Int.emod_lt_of_pos (-input - ((term.tailBound : ℤ) + 1)) positive
  have member : sample ∈ term.tailSamples := by
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_Icc.mpr
    dsimp only [sample, remainder]
    constructor <;> omega
  refine ⟨sample, member, term.tail_periodic input sample (Or.inr ⟨beyond, by dsimp [sample, remainder]; omega⟩) ?_⟩
  refine ⟨-((-input - ((term.tailBound : ℤ) + 1)) / (term.tailPeriod : ℤ)), ?_⟩
  have decomposition := Int.mul_ediv_add_emod (-input - ((term.tailBound : ℤ) + 1))
    (term.tailPeriod : ℤ)
  dsimp only [sample, remainder]
  nlinarith

/-- The two finite tail windows decide boundedness of the entire effective integer guard. -/
theorem Guard.isBounded_correct (term : Guard) :
    term.isBounded = true ↔ ∀ input, term.eval input = true → input.natAbs ≤ term.tailBound := by
  constructor
  · intro verified input enabled
    have samples : ∀ sample ∈ term.tailSamples, term.eval sample = false := of_decide_eq_true verified
    have upper : input ≤ (term.tailBound : ℤ) := by
      by_contra outside
      obtain ⟨sample, member, same⟩ := right_sample term input (by omega)
      have absent := samples sample member
      rw [← same, enabled] at absent
      contradiction
    have lower : -(term.tailBound : ℤ) ≤ input := by
      by_contra outside
      obtain ⟨sample, member, same⟩ := left_sample term input (by omega)
      have absent := samples sample member
      rw [← same, enabled] at absent
      contradiction
    have absolute : (input.natAbs : ℤ) ≤ term.tailBound := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨lower, upper⟩
    exact_mod_cast absolute
  · intro bounded
    apply decide_eq_true
    intro sample member
    apply Bool.eq_false_iff.mpr
    intro enabled
    have absolute : (sample.natAbs : ℤ) ≤ term.tailBound := by exact_mod_cast bounded sample enabled
    have upper := Int.le_natAbs (a := sample)
    have lower := Int.le_natAbs (a := -sample)
    simp only [Int.natAbs_neg] at lower
    rcases Finset.mem_union.mp member with right | left
    · have interval := Finset.mem_Icc.mp right
      omega
    · have interval := Finset.mem_Icc.mp left
      omega

/-- A failed finite test exhibits an entire enabled tail arithmetic progression. -/
theorem Guard.unbounded_progression (term : Guard) (unbounded : term.isBounded = false) :
    ∃ initial drift : ℤ, drift ≠ 0 ∧ ∀ rounds : ℕ, term.eval (initial + rounds * drift) = true := by
  classical
  have witness : ∃ sample ∈ term.tailSamples, term.eval sample = true := by
    by_contra missing
    have all_false : ∀ sample ∈ term.tailSamples, term.eval sample = false := by
      intro sample member
      exact Bool.eq_false_iff.mpr (fun enabled => missing ⟨sample, member, enabled⟩)
    have verified : term.isBounded = true := decide_eq_true all_false
    rw [unbounded] at verified
    contradiction
  obtain ⟨sample, member, enabled⟩ := witness
  have positive : (0 : ℤ) < term.tailPeriod := by exact_mod_cast term.tailPeriod_pos
  rcases Finset.mem_union.mp member with right | left
  · have bounds := Finset.mem_Icc.mp right
    refine ⟨sample, term.tailPeriod, ne_of_gt positive, ?_⟩
    intro rounds
    have amount_nonnegative : (0 : ℤ) ≤ rounds * (term.tailPeriod : ℤ) := by positivity
    have same := term.tail_periodic (sample + rounds * (term.tailPeriod : ℤ)) sample
      (Or.inl ⟨by omega, by omega⟩) (show (term.tailPeriod : ℤ) ∣
        (sample + rounds * (term.tailPeriod : ℤ)) - sample from ⟨rounds, by ring⟩)
    exact same.trans enabled
  · have bounds := Finset.mem_Icc.mp left
    refine ⟨sample, -(term.tailPeriod : ℤ), neg_ne_zero.mpr (ne_of_gt positive), ?_⟩
    intro rounds
    have amount_nonpositive : (rounds : ℤ) * -(term.tailPeriod : ℤ) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg rounds) (le_of_lt (neg_neg_of_pos positive))
    have same := term.tail_periodic (sample + rounds * -(term.tailPeriod : ℤ)) sample
      (Or.inr ⟨by omega, by omega⟩) (show (term.tailPeriod : ℤ) ∣
        (sample + rounds * -(term.tailPeriod : ℤ)) - sample from ⟨-(rounds : ℤ), by ring⟩)
    exact same.trans enabled

end Monodromy.Research.Symbolic


namespace Monodromy.Research.Symbolic

/-- On an infinite exact integer domain, a finite displacement spectrum forces unit slope. -/
theorem Affine.slope_eq_denominator_of_infinite_shifts (term : Affine) (domain : Set ℤ)
    (infinite : domain.Infinite) (shifts : Finset ℤ)
    (integral : ∀ input ∈ domain, term.exact.eval input = true)
    (spectrum : ∀ input ∈ domain, term.eval input - input ∈ shifts) :
    term.slope = term.denominator := by
  obtain ⟨first, first_member, second, second_member, different, same⟩ :=
    infinite.exists_ne_map_eq_of_mapsTo
      (f := fun input : ℤ => term.eval input - input)
      (t := (↑shifts : Set ℤ)) spectrum shifts.finite_toSet
  have first_exact := term.eval_mul first (integral first first_member)
  have second_exact := term.eval_mul second (integral second second_member)
  dsimp only [Affine.numerator] at first_exact second_exact
  have scaled_same := congrArg (fun value : ℤ => value * term.denominator) same
  have product : (term.slope - term.denominator) * (first - second) = 0 := by nlinarith
  rcases mul_eq_zero.mp product with unit | equal
  · omega
  · exact False.elim (different (by omega))

/-- An unbounded effective guard remains infinite after any finite exceptional set is removed. -/
theorem Affine.slope_eq_denominator_of_unbounded_guard (term : Affine) (guard : Guard)
    (exceptions shifts : Finset ℤ) (unbounded : guard.isBounded = false)
    (integral : ∀ input, guard.eval input = true → term.exact.eval input = true)
    (spectrum : ∀ input, guard.eval input = true → input ∉ exceptions →
      term.eval input - input ∈ shifts) :
    term.slope = term.denominator := by
  obtain ⟨initial, drift, moving, enabled⟩ := guard.unbounded_progression unbounded
  have injective : Function.Injective (fun rounds : ℕ => initial + (rounds : ℤ) * drift) := by
    intro first second same
    have equal : (first : ℤ) = second :=
      Int.eq_of_mul_eq_mul_right moving (add_left_cancel same)
    exact_mod_cast equal
  have infinite : ({input : ℤ | guard.eval input = true} : Set ℤ).Infinite :=
    (Set.infinite_range_of_injective injective).mono (by
      rintro input ⟨rounds, rfl⟩
      exact enabled rounds)
  apply term.slope_eq_denominator_of_infinite_shifts
    ({input : ℤ | guard.eval input = true} \ (↑exceptions : Set ℤ))
    (infinite.sdiff exceptions.finite_toSet) shifts
  · intro input member
    exact integral input member.1
  · intro input member
    exact spectrum input member.1 member.2

end Monodromy.Research.Symbolic


namespace Monodromy.Research.Symbolic

/-- The actual periodic hit constructor has the transverse determinant ratio.
The nonzero normal drift is explicit; exact-hit guards remain part of the candidate. -/
theorem phaseCandidate_transverse_coefficients {degree : ℕ}
    (point direction drift : ℤ × ℤ) (root : Fin degree) (entry period : ℕ)
    (vertical : Bool) (target : ℤ) (moving : axisCoordinate vertical drift ≠ 0) :
    let term := phaseCandidate point direction drift root entry period vertical target
    let output := if vertical then term.right else term.left
    Transverse.wedge drift (ParallelReturn.point vertical 0 1) * output.slope =
      Transverse.wedge drift direction * output.denominator := by
  cases vertical with
  | false =>
    change drift.2 ≠ 0 at moving
    simp only [phaseCandidate, axisCoordinate, Bool.false_eq_true, ite_false, moving,
      ↓reduceDIte, liftFraction, ParallelReturn.point, Transverse.wedge]
    simp only [← Int.sign_mul_self drift.2]
    ring
  | true =>
    change drift.1 ≠ 0 at moving
    simp only [phaseCandidate, axisCoordinate, ite_true, moving, ↓reduceDIte,
      liftFraction, ParallelReturn.point, Transverse.wedge]
    simp only [← Int.sign_mul_self drift.1]
    ring
end Monodromy.Research.Symbolic


namespace Monodromy.Research.Transverse

open CoupledContinuation Returns Symbolic
variable {degree : ℕ} [NeZero degree]

/-- An exact affine transfer between transverse lines is constrained by the
periodic deck drift of this one fixed far carrier. Times below are proof witnesses. -/
theorem far_affine (program : Program degree) (point source destination target : ℤ × ℤ)
    (root : Fin degree) (term : Affine) (domain : Set ℤ) (infinite : domain.Infinite)
    (cross : wedge source target ≠ 0)
    (integral : ∀ input ∈ domain, term.exact.eval input = true)
    (endpoints : ∀ input ∈ domain, ∃ time : ℕ,
      (((farNext program)^[time]) (point + input • source, root)).1 =
        destination + term.eval input • target) :
    wedge (cycleDrift program (point, root)) target ≠ 0 ∧
      term.denominator * wedge (cycleDrift program (point, root)) source =
        term.slope * wedge (cycleDrift program (point, root)) target := by
  classical
  let time (input : ℤ) : ℕ := if member : input ∈ domain then
    Classical.choose (endpoints input member) else 0
  have realized (input : ℤ) (member : input ∈ domain) :
      (((farNext program)^[time input]) (point + input • source, root)).1 =
        destination + term.eval input • target := by
    dsimp only [time]
    rw [dite_eq_left member]
    exact Classical.choose_spec (endpoints input member)
  have times_injective : Set.InjOn time domain := by
    intro first first_member second second_member same_time
    by_contra different
    have one := realized first first_member
    have two := realized second second_member
    rw [← same_time] at two
    rw [far_orbit_line] at one two
    let base := (((farNext program)^[time first]) (point, root)).1
    have one' : base + first • source + (0 : ℤ) • target = destination + term.eval first • target := by
      simpa only [zero_smul, add_zero] using one
    have two' : base + second • source + (0 : ℤ) • target = destination + term.eval second • target := by
      simpa only [zero_smul, add_zero] using two
    have relation := transfer base source destination target target first second
      (term.eval first) (term.eval second) 0 0 one' two'
    have diagonal : wedge target target = 0 := by dsimp [wedge]; ring
    have antisymmetric : wedge target source = -wedge source target := by dsimp [wedge]; ring
    rw [diagonal, mul_zero, antisymmetric] at relation
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm different)) (neg_ne_zero.mpr cross)) relation.symm
  let entry := (lasso program (point, root)).1
  let period := (lasso program (point, root)).2
  have period_positive : 0 < period := (lasso_spec program (point, root)).2.1
  let color (input : ℤ) : Fin (entry + period) :=
    ⟨if time input < entry then time input else entry + (time input - entry) % period, by
      split_ifs with before
      · omega
      · have bound := Nat.mod_lt (time input - entry) period_positive
        omega⟩
  obtain ⟨first, first_member, second, second_member, different, same⟩ :=
    infinite.exists_ne_map_eq_of_mapsTo (f := color) (t := Set.univ)
      (fun _ _ => Set.mem_univ _) Set.finite_univ
  have distinct_times : time first ≠ time second := fun equal => different
    (times_injective first_member second_member equal)
  have colors := congrArg Fin.val same
  have region : time first = time second ∨ (entry ≤ time first ∧ entry ≤ time second) := by
    change (if time first < entry then time first else entry + (time first - entry) % period) =
      (if time second < entry then time second else entry + (time second - entry) % period) at colors
    split_ifs at colors <;> omega
  have tails := region.resolve_left distinct_times
  let phase : Fin period := ⟨(time first - entry) % period, Nat.mod_lt _ period_positive⟩
  let countFirst := (time first - entry) / period
  let countSecond := (time second - entry) / period
  have same_phase : (time first - entry) % period = (time second - entry) % period := by
    change (if time first < entry then time first else entry + (time first - entry) % period) =
      (if time second < entry then time second else entry + (time second - entry) % period) at colors
    rw [ite_eq_right (not_lt_of_ge tails.1), ite_eq_right (not_lt_of_ge tails.2)] at colors
    omega
  have stampFirst : time first = entry + phase.val + period * countFirst := by
    have decomposition := Nat.mod_add_div (time first - entry) period
    dsimp only [phase, countFirst]
    omega
  have stampSecond : time second = entry + phase.val + period * countSecond := by
    have decomposition := Nat.mod_add_div (time second - entry) period
    dsimp only [phase, countSecond]
    omega
  have one := realized first first_member
  have two := realized second second_member
  rw [stampFirst] at one
  rw [stampSecond] at two
  let drift := cycleDrift program (point, root)
  let base := (((farNext program)^[entry + phase.val]) (point, root)).1
  have outline (input : ℤ) (count : ℕ) :
      (((farNext program)^[entry + phase.val + period * count]) (point + input • source, root)).1 =
        base + input • source + (count : ℤ) • drift := by
    rw [far_orbit_line, far_decomposition]
    apply Prod.ext <;> simp [base, drift, zsmul_eq_mul, nsmul_eq_mul] <;> ring
  have one_line := one
  have two_line := two
  rw [outline] at one_line two_line
  have transverse : wedge drift target ≠ 0 := by
    intro parallel
    have observe (input count : ℤ) :
        wedge (base + input • source + count • drift) target =
          wedge base target + input * wedge source target + count * wedge drift target := by
      simp [wedge, Prod.add_def]
      ring
    have target_line (output : ℤ) :
        wedge (destination + output • target) target = wedge destination target := by
      simp [wedge, Prod.add_def]
      ring
    have first_equation := congrArg (fun value => wedge value target) one_line
    have second_equation := congrArg (fun value => wedge value target) two_line
    rw [observe, target_line, parallel] at first_equation second_equation
    have product : (second - first) * wedge source target = 0 := by nlinarith
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm different)) cross) product
  have ratio := far_phase_transfer program point source destination target root phase
    first second (term.eval first) (term.eval second) countFirst countSecond one two
  have first_exact := term.eval_mul first (integral first first_member)
  have second_exact := term.eval_mul second (integral second second_member)
  dsimp only [Affine.numerator] at first_exact second_exact
  have difference : (term.eval second - term.eval first) * term.denominator = term.slope * (second - first) := by
    nlinarith
  refine ⟨transverse, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm different) : second - first ≠ 0)
  calc
    (second - first) * (term.denominator * wedge drift source) =
        term.denominator * ((second - first) * wedge drift source) := by ring
    _ = term.denominator * ((term.eval second - term.eval first) * wedge drift target) := by rw [ratio]
    _ = ((term.eval second - term.eval first) * term.denominator) * wedge drift target := by ring
    _ = (second - first) * (term.slope * wedge drift target) := by rw [difference]; ring

end Monodromy.Research.Transverse
