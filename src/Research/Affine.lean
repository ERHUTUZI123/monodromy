module

public import Research.Atlas
public import Research.CounterBound
public import Mathlib.Data.Rat.Lemmas

/-!
# Exact affine return tables

Finite priority tables retain linear and divisibility guards. Their positive
gain graph supplies an effective normalization when every syntactic cycle
is nonexpanding. The normalized dynamics has a finite halting search bound.
These are analysis coordinates for returns, not additional native memory.
-/

@[expose] public section

namespace Monodromy.Research.ReturnGains

structure Edge (Q : Type*) where
  target : Q
  gain : ℚ
  positive : 0 < gain
  deriving DecidableEq

variable {Q : Type*}

abbrev Graph (Q : Type*) := Q → List (Edge Q)

def finish (root : Q) : List (Edge Q) → Q
  | [] => root
  | edge :: rest => finish edge.target rest

def Valid (graph : Graph Q) (root : Q) : List (Edge Q) → Prop
  | [] => True
  | edge :: rest => edge ∈ graph root ∧ Valid graph edge.target rest

def gain : List (Edge Q) → ℚ
  | [] => 1
  | edge :: rest => edge.gain * gain rest

theorem gain_pos (word : List (Edge Q)) : 0 < gain word := by
  induction word with
  | nil => exact zero_lt_one
  | cons edge rest previous => exact mul_pos edge.positive previous

theorem finish_append (first second : List (Edge Q)) (root : Q) :
    finish root (first ++ second) = finish (finish root first) second := by
  induction first generalizing root with
  | nil => rfl
  | cons edge rest previous => exact previous edge.target

theorem gain_append (first second : List (Edge Q)) : gain (first ++ second) = gain first * gain second := by
  induction first with
  | nil => simp [gain]
  | cons edge rest previous => simp only [List.cons_append, gain, previous, mul_assoc]

theorem valid_append (graph : Graph Q) (root : Q) (first second : List (Edge Q)) :
    Valid graph root (first ++ second) ↔ Valid graph root first ∧ Valid graph (finish root first) second := by
  induction first generalizing root with
  | nil => simp [Valid, finish]
  | cons edge rest previous =>
    simp only [List.cons_append, Valid, finish, previous]
    tauto

/-- Every closed syntactic path has nonexpanding gain. No reachability oracle is used. -/
def Nonexpanding (graph : Graph Q) : Prop :=
  ∀ root word, Valid graph root word → finish root word = root → gain word ≤ 1

private theorem repeated_vertex [Fintype Q] (word : List (Edge Q)) (root : Q)
    (long : Fintype.card Q ≤ word.length) :
    ∃ first second : ℕ, first < second ∧ second ≤ word.length ∧
      finish root (word.take first) = finish root (word.take second) := by
  obtain ⟨first, second, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun index : Fin (Fintype.card Q + 1) => finish root (word.take index.val)) (by simp)
  have unequal : first.val ≠ second.val := fun equal => different (Fin.ext equal)
  rcases lt_or_gt_of_ne unequal with forward | backward
  · exact ⟨first.val, second.val, forward, by omega, same⟩
  · exact ⟨second.val, first.val, backward, by omega, same.symm⟩

/-- Removing a repeated-vertex cycle cannot decrease the gain. -/
theorem shorten [Fintype Q] (graph : Graph Q) (nonexpanding : Nonexpanding graph)
    (root : Q) (word : List (Edge Q)) (valid : Valid graph root word)
    (long : Fintype.card Q ≤ word.length) :
    ∃ reduced : List (Edge Q), Valid graph root reduced ∧ finish root reduced = finish root word ∧
      reduced.length < word.length ∧ gain word ≤ gain reduced := by
  obtain ⟨first, second, ordered, bounded, same⟩ := repeated_vertex word root long
  let initial := word.take first
  let cycle := (word.drop first).take (second - first)
  let suffix := word.drop second
  have take_split : word.take second = initial ++ cycle := by
    dsimp only [initial, cycle]
    rw [← List.take_add, Nat.add_sub_of_le (Nat.le_of_lt ordered)]
  have split : word = initial ++ (cycle ++ suffix) := by
    rw [← List.append_assoc, ← take_split]
    exact (List.take_append_drop second word).symm
  have first_valid := (valid_append graph root initial (cycle ++ suffix)).mp (split ▸ valid)
  have second_valid := (valid_append graph (finish root initial) cycle suffix).mp first_valid.2
  have closed : finish (finish root initial) cycle = finish root initial := by
    have ends := congrArg (finish root) take_split
    rw [finish_append] at ends
    exact ends.symm.trans same.symm
  have cycle_bound := nonexpanding (finish root initial) cycle second_valid.1 closed
  refine ⟨initial ++ suffix, (valid_append graph root initial suffix).mpr ⟨first_valid.1, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [closed] using second_valid.2
  · rw [split, finish_append, finish_append, finish_append, closed]
  · have first_length : initial.length = first := List.length_take_of_le (by omega)
    have suffix_length : suffix.length = word.length - second := List.length_drop
    rw [List.length_append, first_length, suffix_length]
    omega
  · rw [split, gain_append, gain_append, gain_append]
    calc
      gain initial * (gain cycle * gain suffix) ≤ gain initial * (1 * gain suffix) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cycle_bound (le_of_lt (gain_pos suffix)))
          (le_of_lt (gain_pos initial))
      _ = _ := by ring

/-- Only finitely many simple-path lengths are needed to bound arbitrary path gains. -/
theorem bounded_path [Fintype Q] (graph : Graph Q) (nonexpanding : Nonexpanding graph)
    (root : Q) (word : List (Edge Q)) (valid : Valid graph root word) :
    ∃ reduced : List (Edge Q), Valid graph root reduced ∧ finish root reduced = finish root word ∧
      reduced.length < Fintype.card Q ∧ gain word ≤ gain reduced := by
  suffices ∀ size : ℕ, ∀ word : List (Edge Q), word.length = size → Valid graph root word →
      ∃ reduced : List (Edge Q), Valid graph root reduced ∧ finish root reduced = finish root word ∧
        reduced.length < Fintype.card Q ∧ gain word ≤ gain reduced by
    exact this word.length word rfl valid
  intro size
  induction size using Nat.strong_induction_on with
  | h size previous =>
    intro path length allowed
    by_cases short : path.length < Fintype.card Q
    · exact ⟨path, allowed, rfl, short, le_rfl⟩
    · obtain ⟨reduced, reduced_valid, endpoint, shorter, larger⟩ :=
        shorten graph nonexpanding root path allowed (by omega)
      obtain ⟨final, final_valid, final_endpoint, final_length, final_gain⟩ :=
        previous reduced.length (by omega) reduced rfl reduced_valid
      exact ⟨final, final_valid, final_endpoint.trans endpoint, final_length, larger.trans final_gain⟩


/-- Maximal gain among the finitely enumerated paths of at most the given length. -/
def envelope (graph : Graph Q) : ℕ → Q → ℚ
  | 0, _ => 1
  | rounds + 1, root =>
      ((1 :: (graph root).map (fun edge => edge.gain * envelope graph rounds edge.target)).toFinset).max'
        (by simp)

theorem envelope_ge_one (graph : Graph Q) (rounds : ℕ) (root : Q) :
    1 ≤ envelope graph rounds root := by
  cases rounds with
  | zero => exact le_rfl
  | succ rounds =>
    apply Finset.le_max'
    simp

private theorem envelope_edge (graph : Graph Q) (rounds : ℕ) (root : Q)
    (edge : Edge Q) (member : edge ∈ graph root) :
    edge.gain * envelope graph rounds edge.target ≤ envelope graph (rounds + 1) root := by
  apply Finset.le_max'
  simp only [List.mem_toFinset, List.mem_cons]
  exact Or.inr (List.mem_map.mpr ⟨edge, member, rfl⟩)

private theorem envelope_witness (graph : Graph Q) (rounds : ℕ) (root : Q) :
    ∃ word : List (Edge Q), Valid graph root word ∧ word.length ≤ rounds ∧
      gain word = envelope graph rounds root := by
  induction rounds generalizing root with
  | zero => exact ⟨[], trivial, le_rfl, rfl⟩
  | succ rounds previous =>
    have member : envelope graph (rounds + 1) root ∈
        (1 :: (graph root).map (fun edge => edge.gain * envelope graph rounds edge.target)).toFinset :=
      Finset.max'_mem _ _
    rcases List.mem_cons.mp (List.mem_toFinset.mp member) with base | onward
    · exact ⟨[], trivial, by simp, base.symm⟩
    · obtain ⟨edge, member, value⟩ := List.mem_map.mp onward
      obtain ⟨word, allowed, length, result⟩ := previous edge.target
      refine ⟨edge :: word, ⟨member, allowed⟩, by simp only [List.length_cons]; omega, ?_⟩
      change edge.gain * gain word = _
      rw [result]
      exact value

theorem gain_le_envelope (graph : Graph Q) (rounds : ℕ) (root : Q)
    (word : List (Edge Q)) (allowed : Valid graph root word) (length : word.length ≤ rounds) :
    gain word ≤ envelope graph rounds root := by
  induction rounds generalizing root word with
  | zero =>
    have empty : word = [] := List.length_eq_zero_iff.mp (by omega)
    subst word
    exact le_rfl
  | succ rounds previous =>
    cases word with
    | nil => exact envelope_ge_one graph (rounds + 1) root
    | cons edge rest =>
      have bound := previous edge.target rest allowed.2 (by simpa using length)
      exact (mul_le_mul_of_nonneg_left bound (le_of_lt edge.positive)).trans
        (envelope_edge graph rounds root edge allowed.1)

/-- A finite, effective scaling extracted from bounded-length path gains. -/
def scale [Fintype Q] (graph : Graph Q) (root : Q) : ℚ :=
  envelope graph (Fintype.card Q) root

theorem scale_pos [Fintype Q] (graph : Graph Q) (root : Q) : 0 < scale graph root :=
  zero_lt_one.trans_le (envelope_ge_one graph (Fintype.card Q) root)

/-- No expanding cycle makes every rescaled edge nonexpanding. -/
theorem scale_edge [Fintype Q] (graph : Graph Q) (nonexpanding : Nonexpanding graph)
    (root : Q) (edge : Edge Q) (member : edge ∈ graph root) :
    edge.gain * scale graph edge.target ≤ scale graph root := by
  obtain ⟨word, allowed, length, result⟩ := envelope_witness graph (Fintype.card Q) edge.target
  obtain ⟨reduced, reduced_valid, _, reduced_length, larger⟩ :=
    bounded_path graph nonexpanding root (edge :: word) ⟨member, allowed⟩
  have bound := gain_le_envelope graph (Fintype.card Q) root reduced reduced_valid (by omega)
  change edge.gain * envelope graph (Fintype.card Q) edge.target ≤ _
  rw [← result]
  exact larger.trans bound

private theorem scaled_path (graph : Graph Q) (scaling : Q → ℚ)
    (rows : ∀ root edge, edge ∈ graph root → edge.gain * scaling edge.target ≤ scaling root)
    (root : Q) (word : List (Edge Q)) (allowed : Valid graph root word) :
    gain word * scaling (finish root word) ≤ scaling root := by
  induction word generalizing root with
  | nil => simp [gain, finish]
  | cons edge rest previous =>
    change (edge.gain * gain rest) * scaling (finish edge.target rest) ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (previous edge.target allowed.2)
      (le_of_lt edge.positive)).trans (rows root edge allowed.1)

theorem nonexpanding_of_scaling (graph : Graph Q) (scaling : Q → ℚ)
    (positive : ∀ root, 0 < scaling root)
    (rows : ∀ root edge, edge ∈ graph root → edge.gain * scaling edge.target ≤ scaling root) :
    Nonexpanding graph := by
  intro root word allowed closed
  have bound := scaled_path graph scaling rows root word allowed
  rw [closed] at bound
  exact le_of_mul_le_mul_right (by simpa using bound) (positive root)

/-- The infinite cycle condition has this finite arithmetic check. -/
def check [Fintype Q] [DecidableEq Q] (graph : Graph Q) : Bool :=
  decide (∀ root edge, edge ∈ graph root → edge.gain * scale graph edge.target ≤ scale graph root)

theorem check_correct [Fintype Q] [DecidableEq Q] (graph : Graph Q) :
    check graph = true ↔ Nonexpanding graph := by
  constructor
  · intro verified
    have rows : ∀ root edge, edge ∈ graph root →
        edge.gain * scale graph edge.target ≤ scale graph root := of_decide_eq_true verified
    exact nonexpanding_of_scaling graph (scale graph) (scale_pos graph) rows
  · intro nonexpanding
    exact decide_eq_true (scale_edge graph nonexpanding)

end Monodromy.Research.ReturnGains


namespace Monodromy.Research.ReturnGains

variable {Q : Type*} [Fintype Q]

/-- One finite product clears every chart-weight denominator. -/
def commonDenominator (weight : Q → ℚ) : ℕ := ∏ root : Q, (weight root).den

def integerScale (weight : Q → ℚ) (root : Q) : ℕ :=
  (commonDenominator weight / (weight root).den) * (weight root).num.toNat

theorem commonDenominator_pos (weight : Q → ℚ) : 0 < commonDenominator weight := by
  exact Finset.prod_pos (fun root _ => (weight root).den_pos)

theorem denominator_dvd (weight : Q → ℚ) (root : Q) :
    (weight root).den ∣ commonDenominator weight :=
  Finset.dvd_prod_of_mem (fun root : Q => (weight root).den) (Finset.mem_univ root)

/-- Positive rational chart weights give positive integer scales by exact finite arithmetic. -/
theorem integerScale_pos (weight : Q → ℚ) (positive : ∀ root, 0 < weight root) (root : Q) :
    0 < integerScale weight root := by
  have quotient : 0 < commonDenominator weight / (weight root).den :=
    Nat.div_pos (Nat.le_of_dvd (commonDenominator_pos weight) (denominator_dvd weight root))
      (weight root).den_pos
  have number_positive : 0 < (weight root).num.toNat := by
    have number := Rat.num_pos.mpr (positive root)
    omega
  exact Nat.mul_pos quotient number_positive

/-- The finite integer scale is exactly a common positive multiple of its rational weight. -/
theorem integerScale_cast (weight : Q → ℚ) (positive : ∀ root, 0 < weight root) (root : Q) :
    (integerScale weight root : ℚ) = (commonDenominator weight : ℚ) * weight root := by
  have factor : ((commonDenominator weight / (weight root).den : ℕ) : ℚ) *
      ((weight root).den : ℚ) = (commonDenominator weight : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (denominator_dvd weight root)
  have number : (((weight root).num.toNat : ℕ) : ℚ) = ((weight root).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr (positive root)))
  have denominator : ((weight root).den : ℚ) ≠ 0 := by
    exact_mod_cast (weight root).den_ne_zero
  have numerator : ((weight root).num : ℚ) = weight root * ((weight root).den : ℚ) :=
    (div_eq_iff denominator).mp (Rat.num_div_den (weight root))
  calc
    _ = ((commonDenominator weight / (weight root).den : ℕ) : ℚ) * ((weight root).num : ℚ) := by
      rw [integerScale, Nat.cast_mul, number]
    _ = (((commonDenominator weight / (weight root).den : ℕ) : ℚ) *
        ((weight root).den : ℚ)) * weight root := by rw [numerator]; ring
    _ = _ := by rw [factor]

/-- Clearing common denominators preserves every edge scaling inequality. -/
theorem integerScale_gain_le (weight : Q → ℚ) (positive : ∀ root, 0 < weight root)
    (source target : Q) (gain : ℚ) (bounded : weight target * gain ≤ weight source) :
    (integerScale weight target : ℚ) * gain ≤ (integerScale weight source : ℚ) := by
  have common_positive : 0 ≤ (commonDenominator weight : ℚ) := by positivity
  rw [integerScale_cast weight positive target, integerScale_cast weight positive source, mul_assoc]
  exact mul_le_mul_of_nonneg_left bounded common_positive

/-- Integer chart scales satisfy the coefficient inequality required by affine rescaling. -/
theorem integerScale_affine_le (weight : Q → ℚ) (positive : ∀ root, 0 < weight root)
    (source target : Q) (term : Symbolic.Affine)
    (bounded : weight target * ((term.slope : ℚ) / (term.denominator : ℚ)) ≤ weight source) :
    (integerScale weight target : ℤ) * term.slope ≤
      (integerScale weight source : ℤ) * term.denominator := by
  have inequality := integerScale_gain_le weight positive source target
    ((term.slope : ℚ) / (term.denominator : ℚ)) bounded
  have denominator : (0 : ℚ) < (term.denominator : ℚ) := by exact_mod_cast term.positive
  have fraction : ((integerScale weight target : ℚ) * (term.slope : ℚ)) /
      (term.denominator : ℚ) ≤ (integerScale weight source : ℚ) := by
    simpa only [mul_div_assoc] using inequality
  have multiplied := (div_le_iff₀ denominator).mp fraction
  exact_mod_cast multiplied

end Monodromy.Research.ReturnGains


namespace Monodromy.Research.Symbolic

theorem Affine.unit_jump (term : Affine) (input : ℤ)
    (integral : term.exact.eval input = true) (unit : term.slope = term.denominator) :
    (term.eval input - input).natAbs ≤ term.offset.natAbs := by
  have equation := term.eval_mul input integral
  dsimp only [Affine.numerator] at equation
  rw [unit] at equation
  have difference : (term.eval input - input) * term.denominator = term.offset := by nlinarith
  have magnitude := congrArg Int.natAbs difference
  rw [Int.natAbs_mul] at magnitude
  have positive : 0 < term.denominator.natAbs := Int.natAbs_pos.mpr (ne_of_gt term.positive)
  have minor := Nat.mul_le_mul_left (term.eval input - input).natAbs
    (show 1 ≤ term.denominator.natAbs by omega)
  simpa only [Nat.mul_one, magnitude] using minor

theorem Affine.contraction_bound (term : Affine) (input : ℤ) (C B : ℕ)
    (integral : term.exact.eval input = true)
    (nonnegative : 0 ≤ term.slope) (contractive : term.slope < term.denominator)
    (denominator_bound : term.denominator.natAbs ≤ C) (offset_bound : term.offset.natAbs ≤ B) :
    (C + 1) * (term.eval input).natAbs ≤ C * input.natAbs + (C + 1) * B := by
  have equation := congrArg Int.natAbs (term.eval_mul input integral)
  rw [Int.natAbs_mul] at equation
  have triangle := Int.natAbs_add_le (term.slope * input) term.offset
  rw [Int.natAbs_mul] at triangle
  have exact_bound : term.denominator.natAbs * (term.eval input).natAbs ≤
      term.slope.natAbs * input.natAbs + B := by
    dsimp only [Affine.numerator] at equation
    nlinarith
  have slope_lt := Int.natAbs_lt_natAbs_of_nonneg_of_lt nonnegative contractive
  have positive : 0 < term.denominator.natAbs := Int.natAbs_pos.mpr (ne_of_gt term.positive)
  have gain : (C + 1) * term.slope.natAbs ≤ C * term.denominator.natAbs := by nlinarith
  have scaled := Nat.mul_le_mul_left (C + 1) exact_bound
  have scaled_gain := Nat.mul_le_mul_right input.natAbs gain
  have scaled_offset : (C + 1) * B ≤ term.denominator.natAbs * ((C + 1) * B) := by
    exact Nat.le_mul_of_pos_left _ positive
  have final : term.denominator.natAbs * ((C + 1) * (term.eval input).natAbs) ≤
      term.denominator.natAbs * (C * input.natAbs + (C + 1) * B) := by nlinarith
  exact Nat.le_of_mul_le_mul_left final positive

end Monodromy.Research.Symbolic

namespace Monodromy.Research.AffineDecision

open Symbolic CounterOrbit

variable {Q : Type*}

structure Entry (Q : Type*) where
  guard : Guard
  update : Affine
  target : Q

def Entry.enabled (entry : Entry Q) : Guard := .conj entry.guard entry.update.exact

def selected (table : Q → List (Entry Q)) (state : ℤ × Q) : Option (Entry Q) :=
  (table state.2).find? (fun entry => entry.enabled.eval state.1)

def step (table : Q → List (Entry Q)) (escape : Q) (state : ℤ × Q) : ℤ × Q :=
  match selected table state with
  | none => (state.1, escape)
  | some entry => (entry.update.eval state.1, entry.target)

def unit (table : Q → List (Entry Q)) (state : ℤ × Q) : Bool :=
  match selected table state with
  | none => true
  | some entry => decide (entry.update.slope = entry.update.denominator)

def rowBound (weight : Entry Q → ℕ) : List (Entry Q) → ℕ
  | [] => 0
  | entry :: rest => max (weight entry) (rowBound weight rest)

private theorem member_rowBound (weight : Entry Q → ℕ) (row : List (Entry Q))
    (entry : Entry Q) (member : entry ∈ row) : weight entry ≤ rowBound weight row := by
  induction row with
  | nil => simp at member
  | cons head rest previous =>
    rcases List.mem_cons.mp member with same | later
    · subst entry; exact le_max_left _ _
    · exact (previous later).trans (le_max_right _ _)

def maximum [Fintype Q] (table : Q → List (Entry Q)) (weight : Entry Q → ℕ) : ℕ :=
  Finset.univ.sup fun root => rowBound weight (table root)

private theorem member_maximum [Fintype Q] (table : Q → List (Entry Q))
    (weight : Entry Q → ℕ) (root : Q) (entry : Entry Q) (member : entry ∈ table root) :
    weight entry ≤ maximum table weight :=
  (member_rowBound weight _ entry member).trans (Finset.le_sup (f := fun root =>
    rowBound weight (table root)) (Finset.mem_univ root))

def radius [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  maximum table (fun entry => entry.enabled.tailBound)

def offsetBound [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  maximum table (fun entry => entry.update.offset.natAbs)

def denominatorBound [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  maximum table (fun entry => entry.update.denominator.natAbs)

def rowPeriod : List (Entry Q) → ℕ
  | [] => 1
  | entry :: rest => entry.enabled.tailPeriod * rowPeriod rest

private theorem rowPeriod_pos (row : List (Entry Q)) : 0 < rowPeriod row := by
  induction row with
  | nil => exact Nat.zero_lt_one
  | cons entry rest previous => exact Nat.mul_pos entry.enabled.tailPeriod_pos previous

private theorem member_rowPeriod (row : List (Entry Q)) (entry : Entry Q) (member : entry ∈ row) :
    entry.enabled.tailPeriod ∣ rowPeriod row := by
  induction row with
  | nil => simp at member
  | cons head rest previous =>
    rcases List.mem_cons.mp member with same | later
    · subst entry; exact dvd_mul_right _ _
    · exact (previous later).trans (dvd_mul_left _ _)

def period [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  ∏ root : Q, rowPeriod (table root)

theorem period_pos [Fintype Q] (table : Q → List (Entry Q)) : 0 < period table :=
  Finset.prod_pos fun root _ => rowPeriod_pos (table root)

private theorem find_eq (row : List (Entry Q)) (first second : ℤ)
    (same : ∀ entry ∈ row, entry.enabled.eval first = entry.enabled.eval second) :
    row.find? (fun entry => entry.enabled.eval first) =
      row.find? (fun entry => entry.enabled.eval second) := by
  induction row with
  | nil => rfl
  | cons head rest previous =>
    have equal := same head (by simp)
    have tail := previous fun entry belongs => same entry (by simp [belongs])
    simp only [List.find?_cons, equal, tail]

private theorem selected_tail [Fintype Q] (table : Q → List (Entry Q)) (state : ℤ × Q)
    (amount : ℤ) (multiple : (period table : ℤ) ∣ amount)
    (outward : ((radius table : ℤ) < state.1 ∧ 0 ≤ amount) ∨
      (state.1 < -(radius table : ℤ) ∧ amount ≤ 0)) :
    selected table (shift amount state) = selected table state := by
  change (table state.2).find? (fun entry => entry.enabled.eval (state.1 + amount)) =
    (table state.2).find? (fun entry => entry.enabled.eval state.1)
  apply find_eq
  intro entry member
  have bound : (entry.enabled.tailBound : ℤ) ≤ radius table := by
    exact_mod_cast member_maximum table (fun entry => entry.enabled.tailBound) state.2 entry member
  have divides : entry.enabled.tailPeriod ∣ period table :=
    (member_rowPeriod _ entry member).trans
      (Finset.dvd_prod_of_mem (fun root => rowPeriod (table root)) (Finset.mem_univ state.2))
  have cast_divides : (entry.enabled.tailPeriod : ℤ) ∣ period table := by exact_mod_cast divides
  apply entry.enabled.tail_periodic _ _ _ (by simpa using cast_divides.trans multiple)
  rcases outward with right | left
  · left; constructor <;> omega
  · right; constructor <;> omega

private theorem selected_exact (table : Q → List (Entry Q)) (state : ℤ × Q)
    {entry : Entry Q} (chosen : selected table state = some entry) :
    entry.update.exact.eval state.1 = true := by
  have enabled := List.find?_some chosen
  exact (Bool.and_eq_true_iff.mp enabled).2

private theorem unit_shift (update : Affine) (same : update.slope = update.denominator)
    (input amount : ℤ) (integral : update.exact.eval input = true) :
    update.eval (input + amount) = update.eval input + amount := by
  apply update.eval_eq_of_mul
  have base := update.eval_mul input integral
  dsimp only [Affine.numerator] at base ⊢
  rw [same] at base ⊢
  nlinarith

/-- Periodicity includes selection of contractions and exits, not only unit branches. -/
theorem unit_periodic [Fintype Q] (table : Q → List (Entry Q)) (escape : Q) :
    Nonexpanding.UnitPeriodic (step table escape) (unit table) (period table) (radius table) := by
  intro state amount multiple outward
  have same := selected_tail table state amount multiple outward
  change selected table (state.1 + amount, state.2) = selected table state at same
  constructor
  · simp only [unit, shift, same]
  · intro enabled
    cases chosen : selected table state with
    | none => simp only [step, shift, same, chosen]
    | some entry =>
      have slope : entry.update.slope = entry.update.denominator := by
        simpa only [unit, chosen, decide_eq_true_eq] using enabled
      have transported := unit_shift entry.update slope state.1 amount (selected_exact table state chosen)
      simp only [step, shift, same, chosen]
      exact Prod.ext transported rfl

theorem unit_jump [Fintype Q] (table : Q → List (Entry Q)) (escape : Q) (state : ℤ × Q)
    (enabled : unit table state = true) :
    ((step table escape state).1 - state.1).natAbs ≤ offsetBound table := by
  cases chosen : selected table state with
  | none => simp [step, chosen]
  | some entry =>
    have slope : entry.update.slope = entry.update.denominator := by
      simpa only [unit, chosen, decide_eq_true_eq] using enabled
    have bound := member_maximum table (fun entry => entry.update.offset.natAbs) state.2 entry
      (List.mem_of_find?_eq_some chosen)
    simpa only [step, chosen, offsetBound] using
      (entry.update.unit_jump state.1 (selected_exact table state chosen) slope).trans bound

def Nonexpanding (table : Q → List (Entry Q)) : Prop :=
  ∀ root entry, entry ∈ table root →
    0 ≤ entry.update.slope ∧ entry.update.slope ≤ entry.update.denominator

theorem nonunit_contracts [Fintype Q] (table : Q → List (Entry Q)) (escape : Q)
    (nonexpanding : Nonexpanding table) (state : ℤ × Q) (contracting : unit table state = false) :
    (denominatorBound table + 1) * (step table escape state).1.natAbs ≤
      denominatorBound table * state.1.natAbs +
        (denominatorBound table + 1) * offsetBound table := by
  cases chosen : selected table state with
  | none => simp [unit, chosen] at contracting
  | some entry =>
    have member := List.mem_of_find?_eq_some chosen
    have conditions := nonexpanding state.2 entry member
    have different : entry.update.slope ≠ entry.update.denominator := by
      simpa only [unit, chosen, decide_eq_false_iff_not] using contracting
    have strict : entry.update.slope < entry.update.denominator := by omega
    have denominator := member_maximum table (fun entry => entry.update.denominator.natAbs) state.2 entry member
    have offset := member_maximum table (fun entry => entry.update.offset.natAbs) state.2 entry member
    simpa only [step, chosen] using entry.update.contraction_bound state.1
      (denominatorBound table) (offsetBound table) (selected_exact table state chosen)
      conditions.1 strict denominator offset

/-- A finite bounded search through the exact priority semantics of the supplied table. -/
def halts [Fintype Q] (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool)
    (state : ℤ × Q) : Bool :=
  Monodromy.Research.Nonexpanding.halts (step table escape) halt (period table) (radius table) (offsetBound table)
    (denominatorBound table) (denominatorBound table + 1) state

theorem halts_correct [Fintype Q] (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool)
    (nonexpanding : Nonexpanding table) (state : ℤ × Q) :
    halts table escape halt state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom :=
  Monodromy.Research.Nonexpanding.halts_correct (step table escape) halt (unit table) (period table) (radius table)
    (offsetBound table) (denominatorBound table) (denominatorBound table + 1)
    (period_pos table) (by omega) (unit_periodic table escape) (unit_jump table escape)
    (nonunit_contracts table escape nonexpanding) state

end Monodromy.Research.AffineDecision



namespace Monodromy.Research.AffineDecision

open Symbolic

variable {Q : Type*}

/-- Rescale the stored affine update while retaining its original exact domain. -/
def rescaleEntry (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (source : Q) (entry : Entry Q) : Entry Q where
  guard := rescaleGuard (scale source) (positive source) entry.update entry.guard
  update := entry.update.rescale (scale source) (scale entry.target) (positive source)
  target := entry.target

def rescaleTable (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (source : Q) : List (Entry Q) :=
  (table source).map (rescaleEntry scale positive source)

def encode (scale : Q → ℕ) (state : ℤ × Q) : ℤ × Q :=
  ((scale state.2 : ℤ) * state.1, state.2)

theorem rescaleEntry_enabled (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (source : Q) (entry : Entry Q) (input : ℤ) :
    (rescaleEntry scale positive source entry).enabled.eval ((scale source : ℤ) * input) =
      entry.enabled.eval input := by
  apply Bool.eq_iff_iff.mpr
  change ((rescaleGuard (scale source) (positive source) entry.update entry.guard).eval
      ((scale source : ℤ) * input) &&
      (entry.update.rescale (scale source) (scale entry.target) (positive source)).exact.eval
        ((scale source : ℤ) * input)) = true ↔
      (entry.guard.eval input && entry.update.exact.eval input) = true
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, rescaleGuard_image]
  constructor
  · rintro ⟨enabled, _⟩
    exact enabled
  · intro enabled
    exact ⟨enabled, (Affine.rescale_exact_eval (scale source) (scale entry.target)
      (positive source) entry.update input enabled.2).1⟩

/-- Mapping a row preserves its first enabled instruction, including exactness tests. -/
theorem selected_encode (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (state : ℤ × Q) :
    selected (rescaleTable scale positive table) (encode scale state) =
      (selected table state).map (rescaleEntry scale positive state.2) := by
  change ((table state.2).map (rescaleEntry scale positive state.2)).find?
      (fun entry => entry.enabled.eval ((scale state.2 : ℤ) * state.1)) =
    ((table state.2).find? (fun entry => entry.enabled.eval state.1)).map
      (rescaleEntry scale positive state.2)
  induction table state.2 with
  | nil => rfl
  | cons head rest previous =>
    simp only [List.map_cons, List.find?_cons, rescaleEntry_enabled]
    rw [previous]
    cases checked : head.enabled.eval state.1 <;> rfl

/-- At escape only the control matters: the missing-row convention keeps the old integer. -/
def Related (scale : Q → ℕ) (escape : Q) (source coded : ℤ × Q) : Prop :=
  source.2 = coded.2 ∧ (source.2 = escape ∨ coded.1 = (scale source.2 : ℤ) * source.1)

theorem encode_related (scale : Q → ℕ) (escape : Q) (state : ℤ × Q) :
    Related scale escape state (encode scale state) := ⟨rfl, Or.inr rfl⟩

/-- This simulation uses the compiled rows themselves, not a supplied transition oracle. -/
theorem step_related (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = [])
    (source coded : ℤ × Q) (related : Related scale escape source coded) :
    Related scale escape (step table escape source)
      (step (rescaleTable scale positive table) escape coded) := by
  classical
  rcases source with ⟨input, root⟩
  rcases coded with ⟨value, other⟩
  obtain ⟨same, escaped | image⟩ := related
  · dsimp only at same escaped
    subst other
    subst root
    simp [Related, step, selected, rescaleTable, empty]
  · dsimp only at same image
    subst other
    subst value
    cases chosen : selected table (input, root) with
    | none =>
      have compiled := selected_encode scale positive table (input, root)
      rw [chosen] at compiled
      simp only [Option.map_none] at compiled
      change selected (rescaleTable scale positive table) ((scale root : ℤ) * input, root) = none at compiled
      simp only [step, chosen, compiled]
      exact ⟨rfl, Or.inl rfl⟩
    | some entry =>
      have compiled := selected_encode scale positive table (input, root)
      rw [chosen] at compiled
      simp only [Option.map_some] at compiled
      change selected (rescaleTable scale positive table) ((scale root : ℤ) * input, root) =
        some (rescaleEntry scale positive root entry) at compiled
      have active : entry.enabled.eval input = true :=
        List.find?_some (p := fun term : Entry Q => term.enabled.eval input) (l := table root) chosen
      have exact : entry.update.exact.eval input = true := (Bool.and_eq_true_iff.mp active).2
      simp only [step, chosen, compiled]
      exact ⟨rfl, Or.inr (Affine.rescale_exact_eval (scale root) (scale entry.target)
        (positive root) entry.update input exact).2⟩

theorem iterate_related (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = [])
    (source coded : ℤ × Q) (related : Related scale escape source coded) (time : ℕ) :
    Related scale escape (((step table escape)^[time]) source)
      (((step (rescaleTable scale positive table) escape)^[time]) coded) := by
  induction time with
  | zero => exact related
  | succ time previous =>
    simpa only [Function.iterate_succ_apply'] using
      step_related scale positive table escape empty _ _ previous

/-- Stopping and divergence are preserved, including entry into absent-row escape. -/
theorem related_dom_iff (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = []) (halt : Q → Bool)
    (source coded : ℤ × Q) (related : Related scale escape source coded) :
    (StateTransition.eval (Observation.stopped (step table escape) (fun state => halt state.2)) source).Dom ↔
      (StateTransition.eval (Observation.stopped (step (rescaleTable scale positive table) escape)
        (fun state => halt state.2)) coded).Dom := by
  rw [Observation.stopped_dom_iff, Observation.stopped_dom_iff]
  have equal (time : ℕ) := congrArg halt
    (iterate_related scale positive table escape empty source coded related time).1
  constructor
  · rintro ⟨time, stopped⟩
    exact ⟨time, (equal time).symm.trans stopped⟩
  · rintro ⟨time, stopped⟩
    exact ⟨time, (equal time).trans stopped⟩

theorem rescaleTable_nonexpanding (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q))
    (bounds : ∀ source entry, entry ∈ table source → 0 ≤ entry.update.slope ∧
      (scale entry.target : ℤ) * entry.update.slope ≤ (scale source : ℤ) * entry.update.denominator) :
    Nonexpanding (rescaleTable scale positive table) := by
  intro source entry member
  obtain ⟨old, belongs, rfl⟩ := List.mem_map.mp member
  exact Affine.rescale_coefficients (scale source) (scale old.target) (positive source)
    old.update (bounds source old belongs).1 (bounds source old belongs).2

/-- Compute on scaled analysis coordinates without changing the original machine. -/
def rescaledHalts [Fintype Q] (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool) (state : ℤ × Q) : Bool :=
  halts (rescaleTable scale positive table) escape halt (encode scale state)

theorem rescaledHalts_correct [Fintype Q] (scale : Q → ℕ) (positive : ∀ root, 0 < scale root)
    (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = []) (halt : Q → Bool)
    (bounds : ∀ source entry, entry ∈ table source → 0 ≤ entry.update.slope ∧
      (scale entry.target : ℤ) * entry.update.slope ≤ (scale source : ℤ) * entry.update.denominator)
    (state : ℤ × Q) :
    rescaledHalts scale positive table escape halt state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom :=
  (halts_correct (rescaleTable scale positive table) escape halt
    (rescaleTable_nonexpanding scale positive table bounds) (encode scale state)).trans
    (related_dom_iff scale positive table escape empty halt state (encode scale state)
      (encode_related scale escape state)).symm

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision

open Symbolic
variable {Q : Type*}

/-- Positive gains of literal entries; zero-slope reset edges carry no cycle gain. -/
def gainEdge (entry : Entry Q) (positive : 0 < entry.update.slope) : ReturnGains.Edge Q where
  target := entry.target
  gain := (entry.update.slope : ℚ) / (entry.update.denominator : ℚ)
  positive := div_pos (by exact_mod_cast positive) (by exact_mod_cast entry.update.positive)

/-- A conservative static graph: enabledness and priority remain in the original table. -/
def gainGraph (table : Q → List (Entry Q)) : ReturnGains.Graph Q := fun root =>
  (table root).filterMap fun entry => if positive : 0 < entry.update.slope then
    some (gainEdge entry positive) else none

theorem gainGraph_member (table : Q → List (Entry Q)) (root : Q) (entry : Entry Q)
    (member : entry ∈ table root) (positive : 0 < entry.update.slope) :
    gainEdge entry positive ∈ gainGraph table root := by
  apply List.mem_filterMap.mpr
  exact ⟨entry, member, by simp [positive]⟩

variable [Fintype Q]

/-- Integer scales computed only from the table's finite gain graph. -/
def scales (table : Q → List (Entry Q)) : Q → ℕ :=
  ReturnGains.integerScale (ReturnGains.scale (gainGraph table))

theorem scales_pos (table : Q → List (Entry Q)) (root : Q) : 0 < scales table root :=
  ReturnGains.integerScale_pos _ (ReturnGains.scale_pos _) root

/-- A nonexpanding gain graph gives precisely the integer coefficient inequalities. -/
theorem scales_coefficients (table : Q → List (Entry Q))
    (cycles : ReturnGains.Nonexpanding (gainGraph table))
    (nonnegative : ∀ root entry, entry ∈ table root → 0 ≤ entry.update.slope)
    (root : Q) (entry : Entry Q) (member : entry ∈ table root) :
    (scales table entry.target : ℤ) * entry.update.slope ≤
      (scales table root : ℤ) * entry.update.denominator := by
  by_cases positive : 0 < entry.update.slope
  · have edge_bound := ReturnGains.scale_edge (gainGraph table) cycles root
      (gainEdge entry positive) (gainGraph_member table root entry member positive)
    have reordered : ReturnGains.scale (gainGraph table) entry.target *
        ((entry.update.slope : ℚ) / (entry.update.denominator : ℚ)) ≤
          ReturnGains.scale (gainGraph table) root := by
      simpa only [gainEdge, mul_comm] using edge_bound
    exact ReturnGains.integerScale_affine_le _ (ReturnGains.scale_pos _) root entry.target entry.update reordered
  · have zero : entry.update.slope = 0 := by have lower := nonnegative root entry member; omega
    rw [zero, mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt entry.update.positive)

/-- The cycle restriction and sign hypothesis are both checked on finite input data. -/
def cycleCheck [DecidableEq Q] (table : Q → List (Entry Q)) : Bool :=
  decide (∀ root entry, entry ∈ table root → 0 ≤ entry.update.slope) &&
    ReturnGains.check (gainGraph table)

theorem cycleCheck_correct [DecidableEq Q] (table : Q → List (Entry Q)) :
    cycleCheck table = true ↔
      (∀ root entry, entry ∈ table root → 0 ≤ entry.update.slope) ∧
        ReturnGains.Nonexpanding (gainGraph table) := by
  simp [cycleCheck, ReturnGains.check_correct]

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision

open Symbolic

variable {Q : Type*}

def orientationSign : Bool → ℤ
  | false => 1
  | true => -1

def nextOrientation (update : Affine) (orientation : Bool) : Bool :=
  if update.slope < 0 then !orientation else orientation

/-- Orientation is a redundant analysis chart, not another machine register. -/
def orientUpdate (orientation : Bool) (update : Affine) : Affine where
  slope := |update.slope|
  offset := orientationSign (nextOrientation update orientation) * update.offset
  denominator := update.denominator
  positive := update.positive

private theorem orientation_inverse (orientation : Bool) (input : ℤ) :
    orientationSign orientation * (orientationSign orientation * input) = input := by
  cases orientation <;> simp [orientationSign]

private theorem orientation_slope (orientation : Bool) (update : Affine) :
    |update.slope| * orientationSign orientation =
      orientationSign (nextOrientation update orientation) * update.slope := by
  by_cases negative : update.slope < 0
  · rw [abs_of_neg negative]
    cases orientation <;> simp [orientationSign, nextOrientation, negative]
  · rw [abs_of_nonneg (le_of_not_gt negative)]
    cases orientation <;> simp [orientationSign, nextOrientation, negative]

private theorem orientUpdate_numerator (orientation : Bool) (update : Affine) (input : ℤ) :
    (orientUpdate orientation update).numerator (orientationSign orientation * input) =
      orientationSign (nextOrientation update orientation) * update.numerator input := by
  change |update.slope| * (orientationSign orientation * input) +
    orientationSign (nextOrientation update orientation) * update.offset = _
  rw [← mul_assoc, orientation_slope]
  dsimp only [Affine.numerator]
  ring

/-- Reflection preserves the original exact divisibility domain in both directions. -/
theorem orientUpdate_exact_image (orientation : Bool) (update : Affine) (input : ℤ) :
    (orientUpdate orientation update).exact.eval (orientationSign orientation * input) =
      update.exact.eval input := by
  change decide (update.denominator ∣
    (orientUpdate orientation update).numerator (orientationSign orientation * input)) =
      decide (update.denominator ∣ update.numerator input)
  rw [orientUpdate_numerator]
  cases nextOrientation update orientation <;> simp [orientationSign]

theorem orientUpdate_eval (orientation : Bool) (update : Affine) (input : ℤ)
    (integral : update.exact.eval input = true) :
    (orientUpdate orientation update).eval (orientationSign orientation * input) =
      orientationSign (nextOrientation update orientation) * update.eval input := by
  apply Affine.eval_eq_of_mul
  rw [orientUpdate_numerator, ← update.eval_mul input integral]
  simp only [orientUpdate, mul_assoc]

def orientEntry (orientation : Bool) (entry : Entry Q) : Entry (Q × Bool) where
  guard := Guard.pullback (Affine.integer (orientationSign orientation) 0) entry.enabled
  update := orientUpdate orientation entry.update
  target := (entry.target, nextOrientation entry.update orientation)

def orientTable (table : Q → List (Entry Q)) (control : Q × Bool) : List (Entry (Q × Bool)) :=
  (table control.1).map (orientEntry control.2)

def orientEncode (orientation : Bool) (state : ℤ × Q) : ℤ × (Q × Bool) :=
  (orientationSign orientation * state.1, (state.2, orientation))

theorem orientEntry_enabled (orientation : Bool) (entry : Entry Q) (input : ℤ) :
    (orientEntry orientation entry).enabled.eval (orientationSign orientation * input) =
      entry.enabled.eval input := by
  have inverse_exact : (Affine.integer (orientationSign orientation) 0).exact.eval
      (orientationSign orientation * input) = true := by
    simp [Affine.integer, Affine.exact, Guard.eval]
  have inverse : (Affine.integer (orientationSign orientation) 0).eval
      (orientationSign orientation * input) = input := by
    rw [Affine.integer_eval]
    simpa using orientation_inverse orientation input
  have observation := Guard.pullback_eval (Affine.integer (orientationSign orientation) 0)
    entry.enabled (orientationSign orientation * input) inverse_exact
  rw [inverse] at observation
  change ((Guard.pullback (Affine.integer (orientationSign orientation) 0) entry.enabled).eval
      (orientationSign orientation * input) &&
    (orientUpdate orientation entry.update).exact.eval (orientationSign orientation * input)) =
      entry.enabled.eval input
  rw [observation, orientUpdate_exact_image]
  change ((entry.guard.eval input && entry.update.exact.eval input) && entry.update.exact.eval input) =
    (entry.guard.eval input && entry.update.exact.eval input)
  simp only [Bool.and_assoc, Bool.and_self]

theorem orientSelected (table : Q → List (Entry Q)) (orientation : Bool) (state : ℤ × Q) :
    selected (orientTable table) (orientEncode orientation state) =
      (selected table state).map (orientEntry orientation) := by
  change ((table state.2).map (orientEntry orientation)).find?
      (fun entry => entry.enabled.eval (orientationSign orientation * state.1)) =
    ((table state.2).find? (fun entry => entry.enabled.eval state.1)).map (orientEntry orientation)
  induction table state.2 with
  | nil => rfl
  | cons head rest previous =>
    simp only [List.map_cons, List.find?_cons, orientEntry_enabled]
    rw [previous]
    cases tested : head.enabled.eval state.1 <;> rfl

/-- Escape forgets both the unused integer and its redundant orientation label. -/
def OrientationRelated (escape : Q) (source : ℤ × Q) (coded : ℤ × (Q × Bool)) : Prop :=
  source.2 = coded.2.1 ∧
    (source.2 = escape ∨ coded.1 = orientationSign coded.2.2 * source.1)

theorem orientEncode_related (escape : Q) (orientation : Bool) (state : ℤ × Q) :
    OrientationRelated escape state (orientEncode orientation state) := ⟨rfl, Or.inr rfl⟩

theorem orient_step_related (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = [])
    (source : ℤ × Q) (coded : ℤ × (Q × Bool))
    (related : OrientationRelated escape source coded) :
    OrientationRelated escape (step table escape source)
      (step (orientTable table) (escape, false) coded) := by
  classical
  rcases source with ⟨input, root⟩
  rcases coded with ⟨value, other, orientation⟩
  obtain ⟨same, escaped | image⟩ := related
  · dsimp only at same escaped
    subst other
    subst root
    simp [OrientationRelated, step, selected, orientTable, empty]
  · dsimp only at same image
    subst other
    subst value
    cases chosen : selected table (input, root) with
    | none =>
      have compiled := orientSelected table orientation (input, root)
      rw [chosen] at compiled
      simp only [Option.map_none] at compiled
      change selected (orientTable table) (orientationSign orientation * input, (root, orientation)) = none at compiled
      simp only [step, chosen, compiled]
      exact ⟨rfl, Or.inl rfl⟩
    | some entry =>
      have compiled := orientSelected table orientation (input, root)
      rw [chosen] at compiled
      simp only [Option.map_some] at compiled
      change selected (orientTable table) (orientationSign orientation * input, (root, orientation)) =
        some (orientEntry orientation entry) at compiled
      have active : entry.enabled.eval input = true :=
        List.find?_some (p := fun entry : Entry Q => entry.enabled.eval input) (l := table root) chosen
      have integral := (Bool.and_eq_true_iff.mp active).2
      simp only [step, chosen, compiled]
      exact ⟨rfl, Or.inr (orientUpdate_eval orientation entry.update input integral)⟩

theorem orient_iterate_related (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = [])
    (source : ℤ × Q) (coded : ℤ × (Q × Bool))
    (related : OrientationRelated escape source coded) (time : ℕ) :
    OrientationRelated escape (((step table escape)^[time]) source)
      (((step (orientTable table) (escape, false))^[time]) coded) := by
  induction time with
  | zero => exact related
  | succ time previous =>
    simpa only [Function.iterate_succ_apply'] using orient_step_related table escape empty _ _ previous

/-- Arbitrary signed affine execution is faithfully described by a nonnegative-slope table. -/
theorem orient_dom_iff (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = [])
    (halt : Q → Bool) (orientation : Bool) (state : ℤ × Q) :
    (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom ↔
      (StateTransition.eval (Observation.stopped (step (orientTable table) (escape, false))
        (fun current => halt current.2.1)) (orientEncode orientation state)).Dom := by
  rw [Observation.stopped_dom_iff, Observation.stopped_dom_iff]
  have equal (time : ℕ) := congrArg halt
    (orient_iterate_related table escape empty state (orientEncode orientation state)
      (orientEncode_related escape orientation state) time).1
  constructor
  · rintro ⟨time, stopped⟩
    exact ⟨time, (equal time).symm.trans stopped⟩
  · rintro ⟨time, stopped⟩
    exact ⟨time, (equal time).trans stopped⟩

theorem orientTable_nonnegative (table : Q → List (Entry Q)) (source : Q × Bool)
    (entry : Entry (Q × Bool)) (member : entry ∈ orientTable table source) :
    0 ≤ entry.update.slope := by
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp member
  exact abs_nonneg old.update.slope

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision

variable {Q : Type*} [Fintype Q]

/-- The finite gain graph computes the scales used by the existing bounded search. -/
def cycleHalts (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool)
    (state : ℤ × Q) : Bool :=
  rescaledHalts (scales table) (scales_pos table) table escape halt state

theorem cycleHalts_correct (table : Q → List (Entry Q)) (escape : Q)
    (empty : table escape = []) (halt : Q → Bool)
    (nonnegative : ∀ root entry, entry ∈ table root → 0 ≤ entry.update.slope)
    (cycles : ReturnGains.Nonexpanding (gainGraph table)) (state : ℤ × Q) :
    cycleHalts table escape halt state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom := by
  apply rescaledHalts_correct (scales table) (scales_pos table) table escape empty halt
  intro root entry member
  exact ⟨nonnegative root entry member, scales_coefficients table cycles nonnegative root entry member⟩

/-- Signed updates use redundant orientation charts, then the same computed normalization. -/
def signedCycleHalts (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool)
    (state : ℤ × Q) : Bool :=
  cycleHalts (orientTable table) (escape, false) (fun control => halt control.1)
    (orientEncode false state)

/-- A finite check on the actual signed table gives its complete halting decision. -/
theorem signedCycleHalts_correct [DecidableEq Q]
    (table : Q → List (Entry Q)) (escape : Q) (empty : table escape = []) (halt : Q → Bool)
    (checked : cycleCheck (orientTable table) = true) (state : ℤ × Q) :
    signedCycleHalts table escape halt state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom := by
  have empty_oriented : orientTable table (escape, false) = [] := by
    simp [orientTable, empty]
  obtain ⟨nonnegative, cycles⟩ := (cycleCheck_correct (orientTable table)).mp checked
  exact (cycleHalts_correct (orientTable table) (escape, false) empty_oriented
    (fun control => halt control.1) nonnegative cycles (orientEncode false state)).trans
      (orient_dom_iff table escape empty halt false state).symm

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision
open Symbolic
variable {Q : Type*}

def Entry.pointEntry (entry : Entry Q) (point : ℤ) : Entry Q :=
  ⟨Guard.equal 1 (-point), Affine.integer 0 (entry.update.eval point), entry.target⟩

def Entry.finitePieces (entry : Entry Q) : List (Entry Q) :=
  (((Finset.Icc (-(entry.enabled.tailBound : ℤ)) entry.enabled.tailBound).sort (· ≤ ·)).filter
    (fun point => entry.enabled.eval point)).map entry.pointEntry

theorem Entry.pointEntry_enabled (entry : Entry Q) (point input : ℤ) :
    (entry.pointEntry point).enabled.eval input = true ↔ input = point := by
  change ((Guard.equal 1 (-point)).eval input &&
    (Affine.integer 0 (entry.update.eval point)).exact.eval input) = true ↔ _
  simp only [Affine.integer, Affine.exact, Guard.eval, one_dvd, decide_true, Bool.and_true]
  rw [Guard.equal_eval]
  omega

/-- Every enabled replacement has the original action, target and domain. -/
theorem Entry.finitePieces_sound (entry : Entry Q) (input : ℤ) (piece : Entry Q)
    (member : piece ∈ entry.finitePieces) (enabled : piece.enabled.eval input = true) :
    entry.enabled.eval input = true ∧ piece.update.eval input = entry.update.eval input ∧
      piece.target = entry.target := by
  dsimp only [Entry.finitePieces] at member
  have mapped : ∃ point ∈ ((Finset.Icc (-(entry.enabled.tailBound : ℤ)) entry.enabled.tailBound).sort (· ≤ ·)).filter
      (fun value => entry.enabled.eval value), entry.pointEntry point = piece := List.mem_map.mp member
  obtain ⟨point, point_member, same_piece⟩ := mapped
  subst piece
  have old_enabled := (List.mem_filter.mp point_member).2
  have same := (entry.pointEntry_enabled point input).mp enabled
  subst input
  exact ⟨old_enabled, by simp [Entry.pointEntry, Affine.integer_eval], rfl⟩

/-- Every enabled input of a bounded entry appears in its finite replacement. -/
theorem Entry.finitePieces_complete (entry : Entry Q) (bounded : entry.enabled.isBounded = true)
    (input : ℤ) (enabled : entry.enabled.eval input = true) :
    ∃ piece ∈ entry.finitePieces, piece.enabled.eval input = true := by
  have magnitude := (Guard.isBounded_correct entry.enabled).mp bounded input enabled
  have absolute : |input| ≤ (entry.enabled.tailBound : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast magnitude
  have interval : input ∈ Finset.Icc (-(entry.enabled.tailBound : ℤ)) entry.enabled.tailBound :=
    Finset.mem_Icc.mpr (abs_le.mp absolute)
  have listed : input ∈ (Finset.Icc (-(entry.enabled.tailBound : ℤ)) entry.enabled.tailBound).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr interval
  refine ⟨entry.pointEntry input, List.mem_map.mpr ⟨input, List.mem_filter.mpr ⟨listed, enabled⟩, rfl⟩, ?_⟩
  exact (entry.pointEntry_enabled input input).mpr rfl


private def rowAction : List (Entry Q) → ℤ → Option (ℤ × Q)
  | [], _ => none
  | entry :: rest, input => if entry.enabled.eval input then
      some (entry.update.eval input, entry.target) else rowAction rest input

private theorem rowAction_find (row : List (Entry Q)) (input : ℤ) :
    rowAction row input = (row.find? (fun entry => entry.enabled.eval input)).map
      (fun entry => (entry.update.eval input, entry.target)) := by
  induction row with
  | nil => rfl
  | cons entry rest previous =>
    cases tested : entry.enabled.eval input <;> simp [rowAction, tested, previous]

private theorem rowAction_append (first second : List (Entry Q)) (input : ℤ) :
    rowAction (first ++ second) input = (rowAction first input).or (rowAction second input) := by
  induction first with
  | nil => rfl
  | cons entry rest previous =>
    cases tested : entry.enabled.eval input <;> simp [rowAction, tested, previous]

private theorem rowAction_finitePieces (entry : Entry Q) (bounded : entry.enabled.isBounded = true)
    (input : ℤ) : rowAction entry.finitePieces input = rowAction [entry] input := by
  rw [rowAction_find]
  cases chosen : entry.finitePieces.find? (fun piece => piece.enabled.eval input) with
  | none =>
    have disabled : entry.enabled.eval input = false := by
      apply Bool.eq_false_iff.mpr
      intro enabled
      obtain ⟨piece, member, active⟩ := entry.finitePieces_complete bounded input enabled
      exact (List.find?_eq_none.mp chosen) piece member active
    simp [rowAction, disabled]
  | some piece =>
    have active : piece.enabled.eval input = true :=
      List.find?_some (p := fun term : Entry Q => term.enabled.eval input) (l := entry.finitePieces) chosen
    have actual := entry.finitePieces_sound input piece (List.mem_of_find?_eq_some chosen) active
    simp [rowAction, actual.1, actual.2.1, actual.2.2]

/-- Replace only finite effective domains; keep their position in the original priority row. -/
def finiteRow (row : List (Entry Q)) : List (Entry Q) :=
  row.flatMap fun entry => if entry.enabled.isBounded then entry.finitePieces else [entry]

private theorem finiteRow_action (row : List (Entry Q)) (input : ℤ) :
    rowAction (finiteRow row) input = rowAction row input := by
  induction row with
  | nil => rfl
  | cons entry rest previous =>
    change rowAction ((if entry.enabled.isBounded then entry.finitePieces else [entry]) ++
      finiteRow rest) input = _
    rw [rowAction_append, previous]
    by_cases bounded : entry.enabled.isBounded = true
    · rw [ite_eq_left bounded, rowAction_finitePieces entry bounded]
      cases tested : entry.enabled.eval input <;> simp [rowAction, tested]
    · rw [ite_eq_right bounded]
      cases tested : entry.enabled.eval input <;> simp [rowAction, tested]

def finiteTable (table : Q → List (Entry Q)) (root : Q) : List (Entry Q) :=
  finiteRow (table root)

/-- Static finite-domain elimination preserves the exact original priority transition. -/
theorem finiteTable_step (table : Q → List (Entry Q)) (escape : Q) (state : ℤ × Q) :
    step (finiteTable table) escape state = step table escape state := by
  have action := finiteRow_action (table state.2) state.1
  rw [rowAction_find, rowAction_find] at action
  dsimp only [step, selected, finiteTable]
  cases oldChosen : (table state.2).find? (fun entry => entry.enabled.eval state.1) <;>
    cases newChosen : (finiteRow (table state.2)).find? (fun entry => entry.enabled.eval state.1) <;>
    simp_all

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision
variable {Q : Type*} [Fintype Q]

/-- Normalized return dynamics has at most additive height growth per event. -/
theorem step_height_le (table : Q → List (Entry Q)) (escape : Q)
    (nonexpanding : Nonexpanding table) (state : ℤ × Q) :
    (step table escape state).1.natAbs ≤ state.1.natAbs + offsetBound table := by
  by_cases enabled : unit table state = true
  · have jump := unit_jump table escape state enabled
    have triangle := Int.natAbs_add_le ((step table escape state).1 - state.1) state.1
    have same : (step table escape state).1 - state.1 + state.1 =
        (step table escape state).1 := by omega
    rw [same] at triangle
    omega
  · have contracts := nonunit_contracts table escape nonexpanding state
      (Bool.eq_false_iff.mpr enabled)
    have compared : (denominatorBound table + 1) * (step table escape state).1.natAbs ≤
        (denominatorBound table + 1) * (state.1.natAbs + offsetBound table) := by
      calc
        _ ≤ denominatorBound table * state.1.natAbs +
            (denominatorBound table + 1) * offsetBound table := contracts
        _ ≤ (denominatorBound table + 1) * state.1.natAbs +
            (denominatorBound table + 1) * offsetBound table :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
        _ = _ := by rw [Nat.mul_add]
    exact Nat.le_of_mul_le_mul_left compared (by omega)

/-- The bound concerns all trajectories, including divergent ones. -/
theorem iterate_height_le (table : Q → List (Entry Q)) (escape : Q)
    (nonexpanding : Nonexpanding table) (state : ℤ × Q) (count : ℕ) :
    (((step table escape)^[count]) state).1.natAbs ≤ state.1.natAbs + count * offsetBound table := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [Function.iterate_succ_apply']
    have next := step_height_le table escape nonexpanding (((step table escape)^[count]) state)
    nlinarith
end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision

open Symbolic

variable {Q : Type*}

theorem finiteTable_scale (table : Q → List (Entry Q)) (scale : Q → ℕ)
    (bounds : ∀ source entry, entry ∈ table source → entry.enabled.isBounded = false →
      (scale entry.target : ℤ) * |entry.update.slope| ≤
        (scale source : ℤ) * entry.update.denominator)
    (source : Q) (entry : Entry Q) (member : entry ∈ finiteTable table source) :
    (scale entry.target : ℤ) * |entry.update.slope| ≤
      (scale source : ℤ) * entry.update.denominator := by
  obtain ⟨old, old_member, piece⟩ := List.mem_flatMap.mp member
  by_cases bounded : old.enabled.isBounded = true
  · simp only [bounded, ite_true] at piece
    obtain ⟨point, _, rfl⟩ := List.mem_map.mp piece
    simp [Entry.pointEntry, Affine.integer]
  · have unbounded : old.enabled.isBounded = false := Bool.eq_false_iff.mpr bounded
    have same : entry = old := by simpa [unbounded] using piece
    subst entry
    exact bounds source old old_member unbounded

/-- A positive integer scaling certifies the check computed from the actual preprocessed table. -/
theorem cycleCheck_finiteTable_of_scaling [Fintype Q] [DecidableEq Q]
    (table : Q → List (Entry Q)) (scale : Q → ℕ) (positive : ∀ source, 0 < scale source)
    (bounds : ∀ source entry, entry ∈ table source → entry.enabled.isBounded = false →
      (scale entry.target : ℤ) * |entry.update.slope| ≤
        (scale source : ℤ) * entry.update.denominator) :
    cycleCheck (orientTable (finiteTable table)) = true := by
  have oriented_bound (source : Q × Bool) (entry : Entry (Q × Bool))
      (member : entry ∈ orientTable (finiteTable table) source) :
      (scale entry.target.1 : ℤ) * entry.update.slope ≤
        (scale source.1 : ℤ) * entry.update.denominator := by
    obtain ⟨old, old_member, rfl⟩ := List.mem_map.mp member
    exact finiteTable_scale table scale bounds source.1 old old_member
  apply (cycleCheck_correct _).mpr
  refine ⟨orientTable_nonnegative _, ?_⟩
  apply ReturnGains.nonexpanding_of_scaling _ (fun source : Q × Bool => (scale source.1 : ℚ))
  · intro source
    exact_mod_cast positive source.1
  · intro source edge member
    obtain ⟨entry, entry_member, selected⟩ := List.mem_filterMap.mp member
    split_ifs at selected with slope_positive
    · have same := Option.some.inj selected
      subst edge
      have integer_bound := oriented_bound source entry entry_member
      have rational_bound : (scale entry.target.1 : ℚ) * (entry.update.slope : ℚ) ≤
          (scale source.1 : ℚ) * (entry.update.denominator : ℚ) := by
        exact_mod_cast integer_bound
      change ((entry.update.slope : ℚ) / (entry.update.denominator : ℚ)) *
        (scale entry.target.1 : ℚ) ≤ (scale source.1 : ℚ)
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by exact_mod_cast entry.update.positive)).mpr
      simpa only [mul_comm] using rational_bound

end Monodromy.Research.AffineDecision
