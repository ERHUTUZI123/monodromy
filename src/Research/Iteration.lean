module

public import Research.Atlas
public import Research.CounterBound
public import Mathlib.Data.Fintype.Sets
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Monodromy.IntegerPrimrec
public import Monodromy.Structure
public import Monodromy.FormalCompilation

/-!
# Iteration of native return events

The integer character below is a proof quantity on the two existing deck
coordinates. A finite control correction can make it invariant off the
probe lines. Its defect at a real return is then determined by finite root
data. No coordinate or instruction is added to native execution.

The finite holonomy test constructs the correction exactly when the character
annihilates every nonstopping far closed-path displacement. Transversality
makes the corrected height proper on the event section. Native execution
then compiles to finite guarded integer translations with a proved halting
algorithm, including event-free escape and off-section stopping. The same
fixed numeric interface gives a primitive-recursive input halting domain.
These are sufficient conditions on exact integer branch preparations.
-/

@[expose] public section

namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

def linear (first second : ℤ) (point : ℤ × ℤ) : ℤ :=
  first * point.1 + second * point.2

def height (first second : ℤ) (potential : Fin degree → ℤ) (state : State degree) : ℤ :=
  linear first second state.1 - potential state.2

private theorem linear_add (first second : ℤ) (point displacement : ℤ × ℤ) :
    linear first second (point + displacement) =
      linear first second point + linear first second displacement := by
  dsimp [linear]
  ring

theorem farNext_conserves (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (running : stop program state = false) :
    height first second potential (farNext program state) = height first second potential state := by
  change linear first second (state.1 + displacement program state.2) -
    potential (farTurn program state.2) = linear first second state.1 - potential state.2
  rw [linear_add, rows state.2 running]
  ring

theorem next_defect (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (running : stop program state = false) :
    height first second potential (next program state) - height first second potential state =
      potential (farTurn program state.2) - potential (next program state).2 := by
  have memories : (next program state).1 = state.1 + displacement program state.2 := by
    have formula := congrArg Prod.fst
      (next_on_line program state.1 (0 : ℤ × ℤ) state.2 (0 : ℤ))
    simpa only [zero_smul, add_zero] using formula
  change linear first second (next program state).1 - potential (next program state).2 -
    (linear first second state.1 - potential state.2) = _
  rw [memories, linear_add, rows state.2 running]
  ring

private theorem far_iterate_conserves (program : CoupledContinuation.Program degree)
    (first second : ℤ) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (rounds : ℕ)
    (running : ∀ index < rounds, stop program (((farNext program)^[index]) state) = false) :
    height first second potential (((farNext program)^[rounds]) state) =
      height first second potential state := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
    rw [Function.iterate_succ_apply', farNext_conserves program first second potential rows _
      (running rounds (by omega))]
    exact previous (fun index bounded => running index (by omega))

theorem nextEvent_defect (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (running : stop program state = false)
    {time : ℕ} {target : State degree}
    (found : nextEvent program state = some (time, target)) :
    height first second potential target - height first second potential state =
      potential (farTurn program state.2) - potential (next program state).2 := by
  simp only [nextEvent, running, Bool.false_eq_true, ite_false] at found
  obtain ⟨rounds, chosen, same⟩ := Option.map_eq_some_iff.mp found
  have endpoint : ((farNext program)^[rounds]) (next program state) = target :=
    congrArg Prod.snd same
  have clear := (firstFar_first program (next program state) chosen).2
  have conserved := far_iterate_conserves program first second potential rows
    (next program state) rounds (fun index bounded => (clear index bounded).1)
  rw [endpoint] at conserved
  rw [conserved]
  exact next_defect program first second potential rows state running

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- Every nonstopping far cycle has zero displacement under the character. -/
theorem far_cycle_annihilated (program : CoupledContinuation.Program degree)
    (first second : ℤ) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (rounds : ℕ)
    (running : ∀ index < rounds, stop program (((farNext program)^[index]) state) = false)
    (closed : (((farNext program)^[rounds]) state).2 = state.2) :
    linear first second ((((farNext program)^[rounds]) state).1 - state.1) = 0 := by
  have conserved := far_iterate_conserves program first second potential rows state rounds running
  change linear first second (((farNext program)^[rounds]) state).1 -
    potential (((farNext program)^[rounds]) state).2 =
      linear first second state.1 - potential state.2 at conserved
  rw [closed] at conserved
  calc
    _ = linear first second (((farNext program)^[rounds]) state).1 -
        linear first second state.1 := by dsimp [linear]; ring
    _ = 0 := by omega

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.Iteration

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- Absence remains absence; it denotes an event-free divergent native tail. -/
def eventAdvance (program : CoupledContinuation.Program degree)
    (state : Option (State degree)) : Option (State degree) :=
  state.bind fun source => (nextEvent program source).map Prod.snd

/-- Only an actual stopping root is accepted; absence is never a halt. -/
def eventStop (program : CoupledContinuation.Program degree)
    (state : Option (State degree)) : Bool :=
  Option.any (stop program) state

private theorem nextEvent_positive (program : CoupledContinuation.Program degree)
    (state : State degree) (running : stop program state = false)
    {time : ℕ} {target : State degree}
    (found : nextEvent program state = some (time, target)) : 0 < time := by
  have mapped : (firstFar program (next program state)).map
      (fun count => (count + 1, ((farNext program)^[count]) (next program state))) =
        some (time, target) := by
    simpa [nextEvent, running] using found
  obtain ⟨count, _, stamp⟩ := Option.map_eq_some_iff.mp mapped
  have equal := congrArg Prod.fst stamp
  change count + 1 = time at equal
  omega

private theorem word_halt_to_event (program : CoupledContinuation.Program degree)
    (wordTime : ℕ) :
    ∀ state : State degree, stop program (((next program)^[wordTime]) state) = true →
      ∃ count : ℕ, eventStop program (((eventAdvance program)^[count]) (some state)) = true := by
  induction wordTime using Nat.strong_induction_on with
  | h wordTime previous =>
    intro state finished
    by_cases done : stop program state = true
    · exact ⟨0, by simpa [eventStop] using done⟩
    · have running : stop program state = false := Bool.eq_false_iff.mpr done
      cases found : nextEvent program state with
      | none =>
        have clear := nextEvent_none_clear program state found
        have impossible : stop program (((next program)^[wordTime]) state) = false := by
          cases wordTime with
          | zero => exact clear.1
          | succ wordTime => exact (clear.2 (wordTime + 1) (by omega)).1
        exact False.elim (Bool.noConfusion (impossible.symm.trans finished))
      | some pair =>
        obtain ⟨time, target⟩ := pair
        have positive := nextEvent_positive program state running found
        have bounded : time ≤ wordTime := by
          by_contra exceeds
          have clear := nextEvent_before program state found wordTime (by omega)
          exact Bool.noConfusion (clear.symm.trans finished)
        have remaining : stop program (((next program)^[wordTime - time]) target) = true := by
          rw [(nextEvent_sound program state found).1, ← Function.iterate_add_apply]
          rw [show wordTime - time + time = wordTime by omega]
          exact finished
        obtain ⟨count, stops⟩ := previous (wordTime - time) (by omega) target remaining
        refine ⟨count + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have advance : eventAdvance program (some state) = some target := by
          simp [eventAdvance, found]
        rw [advance]
        exact stops

private theorem event_halt_to_word (program : CoupledContinuation.Program degree)
    (count : ℕ) :
    ∀ state : State degree,
      eventStop program (((eventAdvance program)^[count]) (some state)) = true →
        ∃ wordTime : ℕ, stop program (((next program)^[wordTime]) state) = true := by
  induction count with
  | zero =>
    intro state finished
    exact ⟨0, by simpa [eventStop] using finished⟩
  | succ count previous =>
    intro state finished
    rw [Function.iterate_succ_apply] at finished
    cases found : nextEvent program state with
    | none =>
      have advance : eventAdvance program (some state) = none := by
        simp [eventAdvance, found]
      rw [advance, Function.iterate_fixed (show eventAdvance program none = none from rfl)] at finished
      simp [eventStop] at finished
    | some pair =>
      obtain ⟨time, target⟩ := pair
      have advance : eventAdvance program (some state) = some target := by
        simp [eventAdvance, found]
      rw [advance] at finished
      obtain ⟨wordTime, stops⟩ := previous target finished
      refine ⟨wordTime + time, ?_⟩
      rw [Function.iterate_add_apply, ← (nextEvent_sound program state found).1]
      exact stops

/-- Iterating genuine event endpoints preserves the complete halting predicate. -/
theorem event_halting_iff (program : CoupledContinuation.Program degree) (state : State degree) :
    (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom ↔
      ∃ count : ℕ, eventStop program (((eventAdvance program)^[count]) (some state)) = true := by
  rw [Observation.stopped_dom_iff]
  constructor
  · rintro ⟨wordTime, finished⟩
    exact word_halt_to_event program wordTime state finished
  · rintro ⟨count, finished⟩
    exact event_halt_to_word program count state finished

/-- The event iteration is faithful to the existing covering-space execution. -/
theorem native_event_halting_iff (program : CoupledContinuation.Program degree) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔
      ∃ count : ℕ,
        eventStop program (((eventAdvance program)^[count]) (some (observe labels))) = true := by
  rw [Returns.native_dom, event_halting_iff]

end Monodromy.Research.Iteration


namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns

variable {degree : ℕ}

def potentialBound (potential : Fin degree → ℤ) : ℕ :=
  Finset.univ.sup (fun root => (potential root).natAbs)

def sectionBound (A B : Finset ℤ) (first second : ℤ) (potential : Fin degree → ℤ)
    (radius : ℕ) : ℕ :=
  let supports := A.sup Int.natAbs + B.sup Int.natAbs
  supports + radius + (first.natAbs + second.natAbs) * supports +
    potentialBound potential

private theorem other_coordinate_bound (first second x y correction : ℤ)
    (moving : second ≠ 0) (support radius corrections : ℕ)
    (fixed : x.natAbs ≤ support)
    (bounded : (first * x + second * y - correction).natAbs ≤ radius)
    (controlled : correction.natAbs ≤ corrections) :
    y.natAbs ≤ radius + first.natAbs * support + corrections := by
  have triangle : (second * y).natAbs ≤
      (first * x + second * y - correction).natAbs + (first * x).natAbs + correction.natAbs := by
    calc
      _ = ((first * x + second * y - correction) - first * x + correction).natAbs := by
        congr 1
        ring
      _ ≤ ((first * x + second * y - correction) - first * x).natAbs + correction.natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ _ := Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
  rw [Int.natAbs_mul, Int.natAbs_mul] at triangle
  have unit : 1 ≤ second.natAbs := Int.natAbs_pos.mpr moving
  have observed : y.natAbs ≤ second.natAbs * y.natAbs := by
    simpa only [one_mul] using Nat.mul_le_mul_right y.natAbs unit
  have scaled := Nat.mul_le_mul_left first.natAbs fixed
  omega

/-- Bounded corrected height confines both coordinates on the finite probe section. -/
theorem section_height_bound (A B : Finset ℤ) (first second : ℤ)
    (potential : Fin degree → ℤ) (radius : ℕ) (state : State degree)
    (first_nonzero : first ≠ 0) (second_nonzero : second ≠ 0)
    (on_section : state.1.1 ∈ A ∨ state.1.2 ∈ B)
    (bounded : (height first second potential state).natAbs ≤ radius) :
    state.1.1.natAbs ≤ sectionBound A B first second potential radius ∧
      state.1.2.natAbs ≤ sectionBound A B first second potential radius := by
  let supports := A.sup Int.natAbs + B.sup Int.natAbs
  let corrections := potentialBound potential
  have controlled : (potential state.2).natAbs ≤ corrections :=
    Finset.le_sup (f := fun root => (potential root).natAbs) (by simp)
  change state.1.1.natAbs ≤ supports + radius + (first.natAbs + second.natAbs) * supports + corrections ∧
    state.1.2.natAbs ≤ supports + radius + (first.natAbs + second.natAbs) * supports + corrections
  simp only [Nat.add_mul]
  rcases on_section with left | right
  · have fixed : state.1.1.natAbs ≤ supports := by
      have here := Finset.le_sup (f := Int.natAbs) left
      dsimp only [supports]
      omega
    have other := other_coordinate_bound first second state.1.1 state.1.2 (potential state.2)
      second_nonzero supports radius corrections fixed bounded controlled
    constructor <;> omega
  · have fixed : state.1.2.natAbs ≤ supports := by
      have here := Finset.le_sup (f := Int.natAbs) right
      dsimp only [supports]
      omega
    have swapped : (second * state.1.2 + first * state.1.1 - potential state.2).natAbs ≤ radius := by
      simpa only [height, linear, add_comm] using bounded
    have other := other_coordinate_bound second first state.1.2 state.1.1 (potential state.2)
      first_nonzero supports radius corrections fixed swapped controlled
    constructor <;> omega

/-- The same explicit bound applies to the existing native event section. -/
theorem event_height_bound (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ) (radius : ℕ) (state : State degree)
    (first_nonzero : first ≠ 0) (second_nonzero : second ≠ 0)
    (at_event : event program state = true)
    (bounded : (height first second potential state).natAbs ≤ radius) :
    state.1.1.natAbs ≤ sectionBound (leftEvents program) (rightEvents program) first second potential radius ∧
      state.1.2.natAbs ≤ sectionBound (leftEvents program) (rightEvents program) first second potential radius :=
  section_height_bound (leftEvents program) (rightEvents program) first second potential radius state
    first_nonzero second_nonzero (by simpa only [event, decide_eq_true_eq] using at_event) bounded

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.ReturnWitness

open CoupledContinuation Returns FarIntegral

/-- A finite correction of the existing control root, without changing execution. -/
def potential (root : Fin 4) : ℤ := if root.val = 2 then 2 else 0

/-- The original four-root word table supplies the complete finite certificate. -/
theorem integral_rows : ∀ root : Fin 4, program.stop root = false →
    linear 2 1 (displacement program root) =
      potential (farTurn program root) - potential root := by decide

private theorem far_potential_zero : ∀ root : Fin 4, program.stop root = false →
    potential (farTurn program root) = 0 := by decide

/-- At every successful positive event, the corrected level either stays put or drops by two. -/
theorem nextEvent_height_defect (state : State 4) (running : stop program state = false)
    {time : ℕ} {target : State 4} (found : nextEvent program state = some (time, target)) :
    height 2 1 potential target - height 2 1 potential state = 0 ∨
      height 2 1 potential target - height 2 1 potential state = -2 := by
  rw [nextEvent_defect program 2 1 potential integral_rows state running found]
  rw [far_potential_zero state.2 running]
  by_cases second : (next program state).2.val = 2
  · right
    simp [potential, second]
  · left
    simp [potential, second]

/-- These local control returns start at different memory points. Their two
deck displacements are independent; they are not two loops of one fixed orbit. -/
example :
    (program.nextInt^[1]) (((2, 0), 0) : Labels) = ((1, 2), 0) ∧
    (program.nextInt^[5]) (((1, 4), 0) : Labels) = ((2, 0), 0) ∧
    ((-1 : ℤ) * (-4) - 2 * 1) ≠ 0 := by decide

end Monodromy.Research.ReturnWitness


namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- The number of words inside a successful excursion does not affect its height bound. -/
theorem nextEvent_height_bound (program : CoupledContinuation.Program degree)
    (first second : ℤ) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (running : stop program state = false)
    {time : ℕ} {target : State degree}
    (found : nextEvent program state = some (time, target)) :
    (height first second potential target - height first second potential state).natAbs ≤
      2 * potentialBound potential := by
  rw [nextEvent_defect program first second potential rows state running found]
  have first_bound : (potential (farTurn program state.2)).natAbs ≤ potentialBound potential :=
    Finset.le_sup (f := fun root => (potential root).natAbs) (by simp)
  have second_bound : (potential (next program state).2).natAbs ≤ potentialBound potential :=
    Finset.le_sup (f := fun root => (potential root).natAbs) (by simp)
  have triangle := Int.natAbs_sub_le (potential (farTurn program state.2))
    (potential (next program state).2)
  omega

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.FarIntegral

open Returns

variable {degree : ℕ}

/-- Restricting the corrected winding character to an event line is affine. -/
theorem height_on_line (first second : ℤ) (potential : Fin degree → ℤ)
    (point direction : ℤ × ℤ) (root : Fin degree) (parameter : ℤ) :
    height first second potential (point + parameter • direction, root) =
      linear first second direction * parameter + height first second potential (point, root) := by
  simp [height, linear, zsmul_eq_mul]
  ring

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.Symbolic

/-- The original line parameter, recovered on its exact integer height image. -/
def inverseParameter (slope offset : ℤ) (moving : slope ≠ 0) : Affine where
  slope := slope.sign
  offset := -slope.sign * offset
  denominator := slope.natAbs
  positive := by exact_mod_cast Int.natAbs_pos.mpr moving

private theorem inverseParameter_numerator_image (slope offset : ℤ) (moving : slope ≠ 0)
    (parameter : ℤ) :
    (inverseParameter slope offset moving).numerator (slope * parameter + offset) =
      parameter * (inverseParameter slope offset moving).denominator := by
  change slope.sign * (slope * parameter + offset) + (-slope.sign * offset) =
    parameter * (slope.natAbs : ℤ)
  calc
    _ = parameter * (slope.sign * slope) := by ring
    _ = _ := by rw [Int.sign_mul_self]

/-- Encoding and decoding preserve every integer parameter, including negative ones. -/
theorem inverseParameter_image (slope offset : ℤ) (moving : slope ≠ 0) (parameter : ℤ) :
    (inverseParameter slope offset moving).exact.eval (slope * parameter + offset) = true ∧
      (inverseParameter slope offset moving).eval (slope * parameter + offset) = parameter := by
  have numerator := inverseParameter_numerator_image slope offset moving parameter
  constructor
  · simp only [Affine.exact, Guard.eval, decide_eq_true_eq]
    change (inverseParameter slope offset moving).denominator ∣
      (inverseParameter slope offset moving).numerator (slope * parameter + offset)
    rw [numerator]
    exact Int.dvd_mul_left parameter _
  · exact Affine.eval_eq_of_mul _ _ _ numerator

/-- The exactness guard excludes every invalid height residue. -/
theorem inverseParameter_reconstruct (slope offset : ℤ) (moving : slope ≠ 0) (value : ℤ)
    (integral : (inverseParameter slope offset moving).exact.eval value = true) :
    slope * (inverseParameter slope offset moving).eval value + offset = value := by
  have same := (inverseParameter_numerator_image slope offset moving
    ((inverseParameter slope offset moving).eval value)).trans
      (Affine.eval_mul _ _ integral)
  change slope.sign * (slope * (inverseParameter slope offset moving).eval value + offset) +
      (-slope.sign * offset) = slope.sign * value + (-slope.sign * offset) at same
  have nonzero : slope.sign ≠ 0 :=
    fun zero => moving (Int.eq_zero_of_sign_eq_zero zero)
  exact Int.eq_of_mul_eq_mul_left nonzero (add_right_cancel same)

end Monodromy.Research.Symbolic


namespace Monodromy.Research.Symbolic
open CoupledContinuation Returns FarIntegral
variable {degree : ℕ} [NeZero degree]
/-- A compiled first-word root piece fixes the height increment of its whole excursion. -/
theorem nativePiece_height (program : CoupledContinuation.Program degree)
    (first second : ℤ) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (point direction : ℤ × ℤ) (root : Fin degree) (running : program.stop root = false)
    (piece : Guard × Fin degree) (piece_member : piece ∈ rootPieces program point direction root)
    (term : Candidate degree)
    (term_member : term ∈ farTable program (point + displacement program root) direction piece.2)
    (input : ℤ) (enabled : (shiftUnder piece.1 term).guard.eval input = true) :
    height first second potential ((shiftUnder piece.1 term).output input).2 -
      height first second potential (point + input • direction, root) =
        potential (farTurn program root) - potential piece.2 := by
  have active : piece.1.eval input = true := (Bool.and_eq_true_iff.mp enabled).1
  have first_step := congrArg Prod.snd
    (rootPieces_sound program point direction root input piece_member active)
  have member : shiftUnder piece.1 term ∈ nativeTable program point direction root := by
    simp only [nativeTable, running, Bool.false_eq_true, ite_false]
    exact List.mem_flatMap.mpr ⟨piece, piece_member, List.mem_map.mpr ⟨term, term_member, rfl⟩⟩
  have found := nativeTable_each program point direction root input _ member enabled
  have result := nextEvent_defect program first second potential rows
    (point + input • direction, root) running found
  rw [first_step] at result
  exact result
end Monodromy.Research.Symbolic


namespace Monodromy.Research.GuardTranslations

open Symbolic CounterOrbit

structure Entry (Q : Type*) where
  guard : Guard
  amount : ℤ
  target : Q

variable {Q : Type*}

def rowRadius : List (Entry Q) → ℕ
  | [] => 0
  | entry :: rest => max (max entry.guard.tailBound entry.amount.natAbs) (rowRadius rest)

def rowPeriod : List (Entry Q) → ℕ
  | [] => 1
  | entry :: rest => entry.guard.tailPeriod * rowPeriod rest

theorem rowPeriod_pos (row : List (Entry Q)) : 0 < rowPeriod row := by
  induction row with
  | nil => exact Nat.zero_lt_one
  | cons entry rest previous => exact Nat.mul_pos entry.guard.tailPeriod_pos previous

private theorem member_radius (row : List (Entry Q)) (entry : Entry Q) (member : entry ∈ row) :
    entry.guard.tailBound ≤ rowRadius row ∧ entry.amount.natAbs ≤ rowRadius row := by
  induction row with
  | nil => simp at member
  | cons head rest previous =>
    rcases List.mem_cons.mp member with same | later
    · subst entry
      exact ⟨(le_max_left _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _)⟩
    · obtain ⟨one, two⟩ := previous later
      exact ⟨one.trans (le_max_right _ _), two.trans (le_max_right _ _)⟩

private theorem member_period (row : List (Entry Q)) (entry : Entry Q) (member : entry ∈ row) :
    entry.guard.tailPeriod ∣ rowPeriod row := by
  induction row with
  | nil => simp at member
  | cons head rest previous =>
    rcases List.mem_cons.mp member with same | later
    · subst entry
      exact dvd_mul_right _ _
    · exact (previous later).trans (dvd_mul_left _ _)

def radius [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  Finset.univ.sup fun control => rowRadius (table control)

def period [Fintype Q] (table : Q → List (Entry Q)) : ℕ :=
  ∏ control : Q, rowPeriod (table control)

theorem period_pos [Fintype Q] (table : Q → List (Entry Q)) : 0 < period table := by
  exact Finset.prod_pos fun control _ => rowPeriod_pos (table control)

def step (table : Q → List (Entry Q)) (escape : Q) (state : ℤ × Q) : ℤ × Q :=
  match (table state.2).find? (fun entry => entry.guard.eval state.1) with
  | none => (state.1, escape)
  | some entry => (state.1 + entry.amount, entry.target)

theorem step_jump [Fintype Q] (table : Q → List (Entry Q)) (escape : Q) (state : ℤ × Q) :
    ((step table escape state).1 - state.1).natAbs ≤ radius table := by
  cases chosen : (table state.2).find? (fun entry => entry.guard.eval state.1) with
  | none => simp [step, chosen]
  | some entry =>
    have local_bound := (member_radius _ entry (List.mem_of_find?_eq_some chosen)).2
    have row_bound : rowRadius (table state.2) ≤ radius table :=
      Finset.le_sup (f := fun control => rowRadius (table control)) (by simp)
    simpa [step, chosen] using local_bound.trans row_bound

private theorem find_eq (row : List (Entry Q)) (first second : ℤ)
    (same : ∀ entry ∈ row, entry.guard.eval first = entry.guard.eval second) :
    row.find? (fun entry => entry.guard.eval first) = row.find? (fun entry => entry.guard.eval second) := by
  induction row with
  | nil => rfl
  | cons head rest previous =>
    have equal := same head (by simp)
    have tail := previous fun entry belongs => same entry (by simp [belongs])
    simp only [List.find?_cons, equal, tail]

/-- Tails commute with outward translations by the effectively computed period. -/
theorem tail_commute [Fintype Q] (table : Q → List (Entry Q)) (escape : Q)
    (state : ℤ × Q) (amount : ℤ)
    (multiple : (period table : ℤ) ∣ amount)
    (outward : ((radius table : ℤ) < state.1 ∧ 0 ≤ amount) ∨
      (state.1 < -(radius table : ℤ) ∧ amount ≤ 0)) :
    step table escape (shift amount state) = shift amount (step table escape state) := by
  have selected : (table state.2).find? (fun entry => entry.guard.eval (state.1 + amount)) =
      (table state.2).find? (fun entry => entry.guard.eval state.1) := by
    apply find_eq
    intro entry member
    have local_bound := (member_radius _ entry member).1
    have row_bound : rowRadius (table state.2) ≤ radius table :=
      Finset.le_sup (f := fun control => rowRadius (table control)) (by simp)
    have cast_bound : (entry.guard.tailBound : ℤ) ≤ radius table := by
      exact_mod_cast local_bound.trans row_bound
    have divides : entry.guard.tailPeriod ∣ period table :=
      (member_period _ entry member).trans
        (Finset.dvd_prod_of_mem (fun control => rowPeriod (table control)) (by simp))
    have cast_divides : (entry.guard.tailPeriod : ℤ) ∣ period table := by exact_mod_cast divides
    have congruent : (entry.guard.tailPeriod : ℤ) ∣ (state.1 + amount) - state.1 := by
      simpa using cast_divides.trans multiple
    apply entry.guard.tail_periodic _ _ _ congruent
    rcases outward with right | left
    · left; constructor <;> omega
    · right; constructor <;> omega
  simp only [step, shift]
  rw [selected]
  cases (table state.2).find? (fun entry => entry.guard.eval state.1) with
  | none => rfl
  | some entry =>
    apply Prod.ext
    · dsimp
      ring
    · rfl

/-- An empty escape row is genuinely absorbing in the analysis semantics. -/
theorem escape_fixed (table : Q → List (Entry Q)) (escape : Q)
    (empty : table escape = []) (value : ℤ) :
    step table escape (value, escape) = (value, escape) := by
  simp [step, empty]

end Monodromy.Research.GuardTranslations

namespace Monodromy.Research.SectionCode

open Returns FarIntegral Symbolic

variable {degree : ℕ}

/-- A finite probe line and its existing root; vertical lines take precedence. -/
abbrev Chart (degree : ℕ) (A B : Finset ℤ) :=
  (↥A × Fin degree) ⊕ (↥B × Fin degree)

example (A B : Finset ℤ) : Fintype (Chart degree A B) := inferInstance
example (A B : Finset ℤ) : DecidableEq (Chart degree A B) := inferInstance

/-- The corrected height and the canonical chart are computed from the existing state. -/
def encode (first second : ℤ) (potential : Fin degree → ℤ) (A B : Finset ℤ)
    (state : State degree) : Option (ℤ × Chart degree A B) :=
  if left : state.1.1 ∈ A then
    some (height first second potential state, .inl (⟨state.1.1, left⟩, state.2))
  else if right : state.1.2 ∈ B then
    some (height first second potential state, .inr (⟨state.1.2, right⟩, state.2))
  else none

/-- Exact residues reconstruct the original branch labels. Horizontal charts
reject intersections already represented by a vertical chart. -/
def decode (first second : ℤ) (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (potential : Fin degree → ℤ) (A B : Finset ℤ) (code : ℤ × Chart degree A B) :
    Option (State degree) :=
  match code.2 with
  | .inl (point, root) =>
      let inverse := inverseParameter second (first * point.val - potential root) second_ne
      if inverse.exact.eval code.1 = true then
        some ((point.val, inverse.eval code.1), root)
      else none
  | .inr (point, root) =>
      let inverse := inverseParameter first (second * point.val - potential root) first_ne
      if inverse.exact.eval code.1 = true then
        if inverse.eval code.1 ∈ A then none
        else some ((inverse.eval code.1, point.val), root)
      else none

/-- Every probe state has a computable code whose decoding is exact. -/
theorem decode_encode (first second : ℤ) (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (potential : Fin degree → ℤ) (A B : Finset ℤ) (state : State degree)
    (probed : state.1.1 ∈ A ∨ state.1.2 ∈ B) :
    (encode first second potential A B state).bind
      (decode first second first_ne second_ne potential A B) = some state := by
  rcases state with ⟨⟨left, right⟩, root⟩
  by_cases inLeft : left ∈ A
  · have formula : height first second potential ((left, right), root) =
        second * right + (first * left - potential root) := by
      simp only [height, linear]
      ring
    have image := inverseParameter_image second (first * left - potential root) second_ne right
    rw [← formula] at image
    simp [encode, inLeft, decode, image.1, image.2]
  · have inRight : right ∈ B := probed.resolve_left inLeft
    have formula : height first second potential ((left, right), root) =
        first * left + (second * right - potential root) := by
      simp only [height, linear]
      ring
    have image := inverseParameter_image first (second * right - potential root) first_ne left
    rw [← formula] at image
    simp [encode, inLeft, inRight, decode, image.1, image.2]

/-- Successful decoding recovers both the height and the unique canonical chart. -/
theorem encode_decode (first second : ℤ) (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (potential : Fin degree → ℤ) (A B : Finset ℤ) (code : ℤ × Chart degree A B)
    (state : State degree)
    (decoded : decode first second first_ne second_ne potential A B code = some state) :
    height first second potential state = code.1 ∧
      encode first second potential A B state = some code := by
  rcases code with ⟨value, chart⟩
  rcases chart with vertical | horizontal
  · rcases vertical with ⟨⟨left, inLeft⟩, root⟩
    let inverse := inverseParameter second (first * left - potential root) second_ne
    change (if inverse.exact.eval value = true then some ((left, inverse.eval value), root)
      else none) = some state at decoded
    by_cases integral : inverse.exact.eval value = true
    · rw [ite_eq_left integral] at decoded
      cases Option.some.inj decoded
      have reconstructed := inverseParameter_reconstruct second
        (first * left - potential root) second_ne value integral
      have formula : height first second potential ((left, inverse.eval value), root) = value := by
        change first * left + second * inverse.eval value - potential root = value
        calc
          _ = second * inverse.eval value + (first * left - potential root) := by ring
          _ = value := reconstructed
      exact ⟨formula, by simp [encode, inLeft, formula]⟩
    · simp [integral] at decoded
  · rcases horizontal with ⟨⟨right, inRight⟩, root⟩
    let inverse := inverseParameter first (second * right - potential root) first_ne
    change (if inverse.exact.eval value = true then
      if inverse.eval value ∈ A then none else some ((inverse.eval value, right), root)
      else none) = some state at decoded
    by_cases integral : inverse.exact.eval value = true
    · rw [ite_eq_left integral] at decoded
      by_cases inLeft : inverse.eval value ∈ A
      · simp [inLeft] at decoded
      · rw [ite_eq_right inLeft] at decoded
        cases Option.some.inj decoded
        have reconstructed := inverseParameter_reconstruct first
          (second * right - potential root) first_ne value integral
        have formula : height first second potential ((inverse.eval value, right), root) = value := by
          change first * inverse.eval value + second * right - potential root = value
          calc
            _ = first * inverse.eval value + (second * right - potential root) := by ring
            _ = value := reconstructed
        exact ⟨formula, by simp [encode, inLeft, inRight, formula]⟩
    · simp [integral] at decoded

/-- Encoding is defined exactly on the program's probe section. -/
theorem actual_event_iff [NeZero degree] (program : CoupledContinuation.Program degree)
    (first second : ℤ) (potential : Fin degree → ℤ) (state : State degree) :
    (encode first second potential (leftEvents program) (rightEvents program) state).isSome = true ↔
      Returns.event program state = true := by
  by_cases left : state.1.1 ∈ leftEvents program
  · simp [encode, left, Returns.event]
  · by_cases right : state.1.2 ∈ rightEvents program
    · simp [encode, left, right, Returns.event]
    · simp [encode, left, right, Returns.event]

/-- The generic codec applies exactly to the native program's probe event set. -/
theorem actual_event_roundtrip [NeZero degree] (program : CoupledContinuation.Program degree)
    (first second : ℤ) (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (potential : Fin degree → ℤ) (state : State degree)
    (probed : Returns.event program state = true) :
    (encode first second potential (leftEvents program) (rightEvents program) state).bind
      (decode first second first_ne second_ne potential (leftEvents program) (rightEvents program)) =
        some state := by
  apply decode_encode first second first_ne second_ne potential _ _ state
  simpa only [Returns.event, decide_eq_true_eq] using probed

end Monodromy.Research.SectionCode


namespace Monodromy.Research.Returns
open CoupledContinuation
variable {degree : ℕ} [NeZero degree]
/-- Replacing a finite safe excursion by its endpoint preserves the complete shadow result. -/
theorem nextEvent_eval_eq (program : CoupledContinuation.Program degree)
    (state : State degree) {time : ℕ} {target : State degree}
    (found : nextEvent program state = some (time, target)) :
    StateTransition.eval (Observation.stopped (next program) (stop program)) state =
      StateTransition.eval (Observation.stopped (next program) (stop program)) target := by
  have safe := nextEvent_before program state found
  have reaches : ∀ count ≤ time,
      StateTransition.Reaches (Observation.stopped (next program) (stop program)) state
        (((next program)^[count]) state) := by
    intro count
    induction count with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ count previous =>
      intro within
      apply (previous (by omega)).trans
      apply Relation.ReflTransGen.single
      simp [Observation.stopped, safe count (by omega), Function.iterate_succ_apply']
  have final := reaches time le_rfl
  rw [← (nextEvent_sound program state found).1] at final
  exact StateTransition.reaches_eval final
/-- A successful first-event calculation also handles native inputs outside the section. -/
theorem native_nextEvent_dom (program : CoupledContinuation.Program degree) (labels : Labels)
    {time : ℕ} {target : State degree}
    (found : nextEvent program (observe labels) = some (time, target)) :
    (program.eval (Labels.prepare labels)).Dom ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) target).Dom := by
  rw [native_dom, nextEvent_eval_eq program (observe labels) found]
end Monodromy.Research.Returns


namespace Monodromy.Research.GuardTranslations
variable {Q : Type*} [Fintype Q]
/-- A bounded decision procedure for the finite guarded translation table. -/
def halts (table : Q → List (Entry Q)) (escape : Q) (stop : Q → Bool) (state : ℤ × Q) : Bool :=
  PeriodicCounter.halts (step table escape) stop (period table) (radius table) state

theorem halts_correct (table : Q → List (Entry Q)) (escape : Q) (stop : Q → Bool) (state : ℤ × Q) :
    halts table escape stop state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun s => stop s.2)) state).Dom :=
  PeriodicCounter.halts_correct _ _ _ _ (period_pos table)
    (tail_commute table escape) (step_jump table escape) state

omit [Fintype Q] in
/-- An absorbing control with false stopping bit represents divergence. -/
theorem escape_diverges (table : Q → List (Entry Q)) (escape : Q) (stop : Q → Bool)
    (empty : table escape = []) (nonaccepting : stop escape = false) (value : ℤ) :
    ¬ (StateTransition.eval (Observation.stopped (step table escape) (fun s => stop s.2))
      (value, escape)).Dom := by
  rw [Observation.stopped_dom_iff]
  rintro ⟨rounds, accepted⟩
  rw [Function.iterate_fixed (escape_fixed table escape empty value)] at accepted
  simp [nonaccepting] at accepted
end Monodromy.Research.GuardTranslations


namespace Monodromy.Research.Symbolic

open CoupledContinuation Returns FarIntegral

def Affine.eqGuard (term : Affine) (value : ℤ) : Guard :=
  .conj term.exact (Guard.equal term.slope (term.offset - value * term.denominator))

theorem Affine.eqGuard_eval (term : Affine) (value input : ℤ) :
    (term.eqGuard value).eval input = true ↔ term.exact.eval input = true ∧ term.eval input = value := by
  change (term.exact.eval input &&
    (Guard.equal term.slope (term.offset - value * term.denominator)).eval input) = true ↔ _
  rw [Bool.and_eq_true, Guard.equal_eval]
  constructor
  · rintro ⟨integral, equation⟩
    refine ⟨integral, Affine.eval_eq_of_mul term input value ?_⟩
    dsimp [Affine.numerator]
    nlinarith
  · rintro ⟨integral, value_eq⟩
    refine ⟨integral, ?_⟩
    have equation := term.eval_mul input integral
    rw [value_eq] at equation
    dsimp [Affine.numerator] at equation
    nlinarith

variable {degree : ℕ}

abbrev HeightTarget (program : CoupledContinuation.Program degree) :=
  Unit ⊕ (((↥(leftEvents program)) × Fin degree) ⊕ ((↥(rightEvents program)) × Fin degree))

def targetMatches (program : CoupledContinuation.Program degree) :
    HeightTarget program → State degree → Prop
  | .inl _, state => stop program state = true
  | .inr (.inl (axis, root)), state =>
      stop program state = false ∧ state.2 = root ∧ state.1.1 = axis.val
  | .inr (.inr (axis, root)), state =>
      stop program state = false ∧ state.2 = root ∧
        state.1.1 ∉ leftEvents program ∧ state.1.2 = axis.val

def targetPieces (program : CoupledContinuation.Program degree) (term : Candidate degree) :
    List (Guard × HeightTarget program) :=
  if program.stop term.root then [(term.guard, .inl ())]
  else
    ((leftEvents program).attach.sort (· ≤ ·)).map (fun axis =>
      (.conj term.guard (term.left.eqGuard axis.val), .inr (.inl (axis, term.root)))) ++
    ((rightEvents program).attach.sort (· ≤ ·)).map (fun axis =>
      (.conj term.guard (.conj
        (.neg (Guard.any (((leftEvents program).attach.sort (· ≤ ·)).map
          fun left => term.left.eqGuard left.val))) (term.right.eqGuard axis.val)),
        .inr (.inr (axis, term.root))))

private theorem anyCoordinate_eval (support : Finset ℤ) (term : Affine) (input : ℤ)
    (integral : term.exact.eval input = true) :
    (Guard.any ((support.attach.sort (· ≤ ·)).map fun axis => term.eqGuard axis.val)).eval input = true ↔
      term.eval input ∈ support := by
  rw [Guard.any_eval]
  constructor
  · rintro ⟨guard, member, enabled⟩
    obtain ⟨axis, _, rfl⟩ := List.mem_map.mp member
    have value_eq := ((Affine.eqGuard_eval _ _ _).mp enabled).2
    rw [value_eq]
    exact axis.property
  · intro member
    let axis : ↥support := ⟨term.eval input, member⟩
    refine ⟨term.eqGuard axis.val, List.mem_map.mpr ⟨axis, ?_, rfl⟩, ?_⟩
    · exact (Finset.mem_sort (· ≤ ·)).mpr (by simp)
    · exact (Affine.eqGuard_eval _ _ _).mpr ⟨integral, rfl⟩

theorem targetPieces_sound (program : CoupledContinuation.Program degree) (term : Candidate degree)
    (valid : term.Valid) (input : ℤ) {piece : Guard × HeightTarget program}
    (member : piece ∈ targetPieces program term) (enabled : piece.1.eval input = true) :
    term.guard.eval input = true ∧ targetMatches program piece.2 (term.output input).2 := by
  by_cases stopped : program.stop term.root = true
  · have same : piece = (term.guard, Sum.inl ()) := by simpa [targetPieces, stopped] using member
    cases same
    exact ⟨enabled, stopped⟩
  · have running : program.stop term.root = false := Bool.eq_false_iff.mpr stopped
    simp only [targetPieces, running, Bool.false_eq_true, ite_false] at member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨axis, _, rfl⟩ := List.mem_map.mp left
      have active := Bool.and_eq_true_iff.mp enabled
      have coordinate := ((Affine.eqGuard_eval _ _ _).mp active.2).2
      exact ⟨active.1, running, rfl, coordinate⟩
    · obtain ⟨axis, _, rfl⟩ := List.mem_map.mp right
      have active := Bool.and_eq_true_iff.mp enabled
      have inner := Bool.and_eq_true_iff.mp active.2
      have coordinate := ((Affine.eqGuard_eval _ _ _).mp inner.2).2
      have absent : term.left.eval input ∉ leftEvents program := by
        intro inside
        have present := (anyCoordinate_eval (leftEvents program) term.left input
          ((valid input active.1).2.2.1)).mpr inside
        have excluded := inner.1
        simp only [Guard.eval, present, Bool.not_true, Bool.false_eq_true] at excluded
      exact ⟨active.1, running, rfl, absent, coordinate⟩

theorem targetPieces_complete (program : CoupledContinuation.Program degree) (term : Candidate degree)
    (valid : term.Valid) (input : ℤ) (enabled : term.guard.eval input = true)
    (hit : stop program (term.output input).2 = true ∨ event program (term.output input).2 = true) :
    ∃ piece ∈ targetPieces program term, piece.1.eval input = true := by
  by_cases stopped : program.stop term.root = true
  · exact ⟨(term.guard, .inl ()), by simp [targetPieces, stopped], enabled⟩
  · have running : program.stop term.root = false := Bool.eq_false_iff.mpr stopped
    have observed : term.left.eval input ∈ leftEvents program ∨ term.right.eval input ∈ rightEvents program := by
      rcases hit with done | probed
      · simp [stop, Candidate.output, running] at done
      · exact of_decide_eq_true probed
    by_cases left : term.left.eval input ∈ leftEvents program
    · let axis : ↥(leftEvents program) := ⟨term.left.eval input, left⟩
      refine ⟨(Guard.conj term.guard (term.left.eqGuard axis.val), .inr (.inl (axis, term.root))), ?_, ?_⟩
      · simp only [targetPieces, running, Bool.false_eq_true, ite_false]
        apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨axis, (Finset.mem_sort (· ≤ ·)).mpr (by simp), rfl⟩)
      · have coordinate := (Affine.eqGuard_eval term.left axis.val input).mpr
          ⟨(valid input enabled).2.2.1, rfl⟩
        simp [Guard.eval, enabled, coordinate]
    · have right := observed.resolve_left left
      let axis : ↥(rightEvents program) := ⟨term.right.eval input, right⟩
      let excluded := Guard.neg (Guard.any (((leftEvents program).attach.sort (· ≤ ·)).map
        fun line => term.left.eqGuard line.val))
      refine ⟨(Guard.conj term.guard (Guard.conj excluded (term.right.eqGuard axis.val)),
        .inr (.inr (axis, term.root))), ?_, ?_⟩
      · simp only [targetPieces, running, Bool.false_eq_true, ite_false]
        apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨axis, (Finset.mem_sort (· ≤ ·)).mpr (by simp), rfl⟩)
      · have coordinate := (Affine.eqGuard_eval term.right axis.val input).mpr
          ⟨(valid input enabled).2.2.2, rfl⟩
        have absent : (Guard.any (((leftEvents program).attach.sort (· ≤ ·)).map
            fun line => term.left.eqGuard line.val)).eval input = false :=
          Bool.eq_false_iff.mpr (fun present => left
            ((anyCoordinate_eval (leftEvents program) term.left input (valid input enabled).2.2.1).mp present))
        have exclusion : excluded.eval input = true := by
          change !(Guard.any (((leftEvents program).attach.sort (· ≤ ·)).map
            fun line => term.left.eqGuard line.val)).eval input = true
          rw [absent]
          rfl
        change (term.guard.eval input && (excluded.eval input &&
          (term.right.eqGuard axis.val).eval input)) = true
        rw [enabled, exclusion, coordinate]
        rfl

structure HeightEntry (program : CoupledContinuation.Program degree) where
  guard : Guard
  amount : ℤ
  target : HeightTarget program

variable [NeZero degree]

/-- Compile the existing native table into fixed height increments and finite target charts. -/
def heightTable (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ) (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) : List (HeightEntry program) :=
  let inverse := inverseParameter (linear first second direction)
    (height first second potential (point, root)) moving
  if program.stop root then [{ guard := inverse.exact, amount := 0, target := .inl () }]
  else (rootPieces program point direction root).flatMap fun route =>
    (farTable program (point + displacement program root) direction route.2).flatMap fun far =>
      (targetPieces program (shiftUnder route.1 far)).map fun destination =>
        { guard := .conj inverse.exact (Guard.pullback inverse destination.1)
          amount := potential (farTurn program root) - potential route.2
          target := destination.2 }

theorem heightTable_sound (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (point direction : ℤ × ℤ) (root : Fin degree) (moving : linear first second direction ≠ 0)
    (level : ℤ) (entry : HeightEntry program)
    (member : entry ∈ heightTable program first second potential point direction root moving)
    (enabled : entry.guard.eval level = true) :
    ∃ time target, nextEvent program
        (point + (inverseParameter (linear first second direction)
          (height first second potential (point, root)) moving).eval level • direction, root) =
        some (time, target) ∧
      targetMatches program entry.target target ∧
      height first second potential target = level + entry.amount := by
  let inverse := inverseParameter (linear first second direction)
    (height first second potential (point, root)) moving
  have source_height (integral : inverse.exact.eval level = true) :
      height first second potential (point + inverse.eval level • direction, root) = level := by
    rw [height_on_line]
    exact inverseParameter_reconstruct (linear first second direction)
      (height first second potential (point, root)) moving level integral
  by_cases stopped : program.stop root = true
  · have same : entry = { guard := inverse.exact, amount := 0, target := Sum.inl () } := by
      simpa [heightTable, stopped, inverse] using member
    cases same
    refine ⟨0, (point + inverse.eval level • direction, root), ?_, stopped, ?_⟩
    · simp [nextEvent, stop, stopped, inverse]
    · simpa only [add_zero] using source_height enabled
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    simp only [heightTable, running, Bool.false_eq_true, ite_false] at member
    obtain ⟨route, route_member, branch⟩ := List.mem_flatMap.mp member
    obtain ⟨far, far_member, mapped⟩ := List.mem_flatMap.mp branch
    obtain ⟨destination, destination_member, rfl⟩ := List.mem_map.mp mapped
    have active := Bool.and_eq_true_iff.mp enabled
    have destination_enabled : destination.1.eval (inverse.eval level) = true := by
      rw [← Guard.pullback_eval inverse destination.1 level active.1]
      exact active.2
    have valid := shiftUnder_valid route.1 far
      (farTable_valid program (point + displacement program root) direction route.2 far far_member)
    have selected := targetPieces_sound program (shiftUnder route.1 far) valid (inverse.eval level)
      destination_member destination_enabled
    have native_member : shiftUnder route.1 far ∈ nativeTable program point direction root := by
      simp only [nativeTable, running, Bool.false_eq_true, ite_false]
      exact List.mem_flatMap.mpr ⟨route, route_member, List.mem_map.mpr ⟨far, far_member, rfl⟩⟩
    have found := nativeTable_each program point direction root (inverse.eval level) _
      native_member selected.1
    have increment := nativePiece_height program first second potential rows point direction root running
      route route_member far far_member (inverse.eval level) selected.1
    refine ⟨((shiftUnder route.1 far).output (inverse.eval level)).1,
      ((shiftUnder route.1 far).output (inverse.eval level)).2, found, selected.2, ?_⟩
    have initial_height := source_height active.1
    change height first second potential ((shiftUnder route.1 far).output (inverse.eval level)).2 =
      level + (potential (farTurn program root) - potential route.2)
    omega

/-- Every successful native return from a valid source line activates a compiled height entry. -/
theorem heightTable_complete (program : CoupledContinuation.Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ) (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) (input : ℤ)
    (result : ℕ × State degree)
    (found : nextEvent program (point + input • direction, root) = some result) :
    ∃ entry ∈ heightTable program first second potential point direction root moving,
      entry.guard.eval (height first second potential (point + input • direction, root)) = true := by
  let inverse := inverseParameter (linear first second direction)
    (height first second potential (point, root)) moving
  let level := height first second potential (point + input • direction, root)
  have image : inverse.exact.eval level = true ∧ inverse.eval level = input := by
    dsimp only [level]
    simpa only [height_on_line] using inverseParameter_image (linear first second direction)
      (height first second potential (point, root)) moving input
  by_cases stopped : program.stop root = true
  · refine ⟨{ guard := inverse.exact, amount := 0, target := .inl () }, ?_, image.1⟩
    simp [heightTable, stopped, inverse]
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    obtain ⟨term, native_member, native_enabled⟩ :=
      nativeTable_complete program point direction root input result found
    have correct := nativeTable_each program point direction root input term native_member native_enabled
    have hit := (nextEvent_sound program (point + input • direction, root) correct).2.1
    simp only [nativeTable, running, Bool.false_eq_true, ite_false] at native_member
    obtain ⟨route, route_member, mapped⟩ := List.mem_flatMap.mp native_member
    obtain ⟨far, far_member, rfl⟩ := List.mem_map.mp mapped
    have valid := shiftUnder_valid route.1 far
      (farTable_valid program (point + displacement program root) direction route.2 far far_member)
    obtain ⟨destination, destination_member, destination_enabled⟩ :=
      targetPieces_complete program (shiftUnder route.1 far) valid input native_enabled hit
    let compiled : HeightEntry program :=
      { guard := .conj inverse.exact (Guard.pullback inverse destination.1)
        amount := potential (farTurn program root) - potential route.2
        target := destination.2 }
    refine ⟨compiled, ?_, ?_⟩
    · simp only [heightTable, running, Bool.false_eq_true, ite_false]
      exact List.mem_flatMap.mpr ⟨route, route_member,
        List.mem_flatMap.mpr ⟨far, far_member, List.mem_map.mpr ⟨destination, destination_member, rfl⟩⟩⟩
    · change (inverse.exact.eval level && (Guard.pullback inverse destination.1).eval level) = true
      rw [image.1, Guard.pullback_eval inverse destination.1 level image.1, image.2, destination_enabled]
      rfl

end Monodromy.Research.Symbolic


namespace Monodromy.Research.NativeDecision
open CoupledContinuation Returns FarIntegral Symbolic
variable {degree : ℕ} [NeZero degree]
abbrev Chart (program : Program degree) :=
  SectionCode.Chart degree (leftEvents program) (rightEvents program)
abbrev Control (program : Program degree) := Option (Unit ⊕ Chart program)
def chartPoint (program : Program degree) : Chart program → ℤ × ℤ
  | .inl (axis, _) => (axis.val, 0)
  | .inr (axis, _) => (0, axis.val)
def chartDirection (program : Program degree) : Chart program → ℤ × ℤ
  | .inl _ => (0, 1)
  | .inr _ => (1, 0)
def chartRoot (program : Program degree) : Chart program → Fin degree
  | .inl (_, root) => root
  | .inr (_, root) => root
omit [NeZero degree] in
theorem chart_moving (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0) (chart : Chart program) :
    linear first second (chartDirection program chart) ≠ 0 := by
  cases chart with
  | inl _ => simpa [chartDirection, linear] using second_ne
  | inr _ => simpa [chartDirection, linear] using first_ne

def entries (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ) (chart : Chart program) :
    List (HeightEntry program) :=
  heightTable program first second potential (chartPoint program chart)
    (chartDirection program chart) (chartRoot program chart)
    (chart_moving program first second first_ne second_ne chart)

def convert (program : Program degree) (entry : HeightEntry program) :
    GuardTranslations.Entry (Control program) :=
  ⟨entry.guard, entry.amount, some entry.target⟩

def table (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ) :
    Control program → List (GuardTranslations.Entry (Control program))
  | none => []
  | some (.inl _) => [⟨.constant true, 0, some (.inl ())⟩]
  | some (.inr chart) =>
      (entries program first second first_ne second_ne potential chart).map (convert program)

def accepting (program : Program degree) : Control program → Bool
  | some (.inl _) => true
  | _ => false

def Related (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (native : Option (State degree)) (code : ℤ × Control program) : Prop :=
  match code.2 with
  | none => native = none
  | some (.inl _) => ∃ state, native = some state ∧ stop program state = true
  | some (.inr chart) => ∃ state, native = some state ∧ stop program state = false ∧
      SectionCode.decode first second first_ne second_ne potential
        (leftEvents program) (rightEvents program) (code.1, chart) = some state

omit [NeZero degree] in
theorem decoded_line (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) (level, chart) = some state) :
    (chartPoint program chart + (inverseParameter
        (linear first second (chartDirection program chart))
        (height first second potential (chartPoint program chart, chartRoot program chart))
        (chart_moving program first second first_ne second_ne chart)).eval level •
          chartDirection program chart, chartRoot program chart) = state := by
  rcases chart with ⟨axis, root⟩ | ⟨axis, root⟩
  · simp only [SectionCode.decode] at decoded
    split at decoded
    · simpa [chartPoint, chartDirection, chartRoot, linear, height] using Option.some.inj decoded
    · contradiction
  · simp only [SectionCode.decode] at decoded
    split at decoded
    · split at decoded
      · contradiction
      · simpa [chartPoint, chartDirection, chartRoot, linear, height] using Option.some.inj decoded
    · contradiction

omit [NeZero degree] in
theorem decoded_parameter (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) (level, chart) = some state) :
    ∃ input : ℤ,
      state = (chartPoint program chart + input • chartDirection program chart, chartRoot program chart) := by
  exact ⟨_, (decoded_line program first second first_ne second_ne potential level chart state decoded).symm⟩

omit [NeZero degree] in
theorem matches_encode (program : Program degree) (first second : ℤ)
    (potential : Fin degree → ℤ) (chart : Chart program) (state : State degree)
    (matched : targetMatches program (.inr chart) state) :
    SectionCode.encode first second potential (leftEvents program) (rightEvents program) state =
      some (height first second potential state, chart) := by
  rcases chart with ⟨axis, root⟩ | ⟨axis, root⟩
  · obtain ⟨_, root_eq, coordinate⟩ := matched
    have inside : state.1.1 ∈ leftEvents program := by rw [coordinate]; exact axis.property
    simp only [SectionCode.encode, inside, dite_true]
    have axis_eq : (⟨state.1.1, inside⟩ : ↥(leftEvents program)) = axis := Subtype.ext coordinate
    rw [axis_eq, root_eq]
  · obtain ⟨_, root_eq, outside, coordinate⟩ := matched
    have inside : state.1.2 ∈ rightEvents program := by rw [coordinate]; exact axis.property
    simp only [SectionCode.encode, outside, dite_false, inside, dite_true]
    have axis_eq : (⟨state.1.2, inside⟩ : ↥(rightEvents program)) = axis := Subtype.ext coordinate
    rw [axis_eq, root_eq]

omit [NeZero degree] in
theorem matches_decode (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (level : ℤ) (chart : Chart program) (state : State degree)
    (matched : targetMatches program (.inr chart) state)
    (level_eq : height first second potential state = level) :
    SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) (level, chart) = some state := by
  have encoded := matches_encode program first second potential chart state matched
  have probed : state.1.1 ∈ leftEvents program ∨ state.1.2 ∈ rightEvents program := by
    cases chart with
    | inl v => left; rw [matched.2.2]; exact v.1.property
    | inr h => right; rw [matched.2.2.2]; exact h.1.property
  have roundtrip := SectionCode.decode_encode first second first_ne second_ne potential
    (leftEvents program) (rightEvents program) state probed
  rw [encoded, level_eq] at roundtrip
  exact roundtrip

theorem entries_sound (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) (level, chart) = some state)
    (entry : HeightEntry program)
    (member : entry ∈ entries program first second first_ne second_ne potential chart)
    (enabled : entry.guard.eval level = true) :
    ∃ time target, nextEvent program state = some (time, target) ∧
      targetMatches program entry.target target ∧
      height first second potential target = level + entry.amount := by
  have success := heightTable_sound program first second potential rows
    (chartPoint program chart) (chartDirection program chart) (chartRoot program chart)
    (chart_moving program first second first_ne second_ne chart) level entry member enabled
  rw [decoded_line program first second first_ne second_ne potential level chart state decoded] at success
  exact success

theorem entries_complete (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) (level, chart) = some state)
    (result : ℕ × State degree) (found : nextEvent program state = some result) :
    ∃ entry ∈ entries program first second first_ne second_ne potential chart,
      entry.guard.eval level = true := by
  obtain ⟨input, source_eq⟩ := decoded_parameter program first second first_ne second_ne potential
    level chart state decoded
  have success := heightTable_complete program first second potential
    (chartPoint program chart) (chartDirection program chart) (chartRoot program chart)
    (chart_moving program first second first_ne second_ne chart) input result (by rw [← source_eq]; exact found)
  have initial_height := (SectionCode.encode_decode first second first_ne second_ne potential
    (leftEvents program) (rightEvents program) (level, chart) state decoded).1
  rw [← source_eq, initial_height] at success
  exact success

omit [NeZero degree] in
theorem related_accepting (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (native : Option (State degree)) (code : ℤ × Control program)
    (related : Related program first second first_ne second_ne potential native code) :
    accepting program code.2 = Iteration.eventStop program native := by
  rcases code with ⟨level, control⟩
  cases control with
  | none =>
    change native = none at related
    subst native
    rfl
  | some tag =>
    cases tag with
    | inl marker =>
      obtain ⟨state, rfl, stopped⟩ := related
      simpa [accepting, Iteration.eventStop] using stopped.symm
    | inr chart =>
      obtain ⟨state, rfl, running, _⟩ := related
      simpa [accepting, Iteration.eventStop] using running.symm

theorem related_step (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (native : Option (State degree)) (code : ℤ × Control program)
    (related : Related program first second first_ne second_ne potential native code) :
    Related program first second first_ne second_ne potential
      (Iteration.eventAdvance program native)
      (GuardTranslations.step (table program first second first_ne second_ne potential) none code) := by
  rcases code with ⟨level, control⟩
  cases control with
  | none =>
    change native = none at related
    subst native
    simp [GuardTranslations.step, table, Iteration.eventAdvance, Related]
  | some tag =>
    cases tag with
    | inl marker =>
      cases marker
      obtain ⟨state, rfl, stopped⟩ := related
      have advances : Iteration.eventAdvance program (some state) = some state := by
        simp [Iteration.eventAdvance, nextEvent, stopped]
      rw [advances]
      simpa [GuardTranslations.step, table, Guard.eval, Related] using
        (show ∃ target, some state = some target ∧ stop program target = true from ⟨state, rfl, stopped⟩)
    | inr chart =>
      obtain ⟨state, rfl, running, decoded⟩ := related
      cases chosen : ((table program first second first_ne second_ne potential) (some (.inr chart))).find?
          (fun entry => entry.guard.eval level) with
      | none =>
        have absent : nextEvent program state = none := by
          cases found : nextEvent program state with
          | none => rfl
          | some result =>
            obtain ⟨entry, member, enabled⟩ := entries_complete program first second first_ne second_ne
              potential level chart state decoded result found
            have mapped : convert program entry ∈
                table program first second first_ne second_ne potential (some (.inr chart)) :=
              List.mem_map.mpr ⟨entry, member, rfl⟩
            exact False.elim ((List.find?_eq_none.mp chosen) (convert program entry) mapped enabled)
        simp [GuardTranslations.step, chosen, Iteration.eventAdvance, absent, Related]
      | some selected =>
        have selected_member := List.mem_of_find?_eq_some chosen
        obtain ⟨entry, member, selected_eq⟩ := List.mem_map.mp selected_member
        subst selected
        have enabled := List.find?_some chosen
        change entry.guard.eval level = true at enabled
        obtain ⟨time, target, found, matched, level_eq⟩ := entries_sound program first second first_ne
          second_ne potential rows level chart state decoded entry member enabled
        have advances : Iteration.eventAdvance program (some state) = some target := by
          simp [Iteration.eventAdvance, found]
        rw [advances]
        have transitioned : GuardTranslations.step (table program first second first_ne second_ne potential)
            none (level, some (.inr chart)) = (level + entry.amount, some entry.target) := by
          simp [GuardTranslations.step, chosen, convert]
        rw [transitioned]
        cases destination : entry.target with
        | inl marker =>
          refine ⟨target, rfl, ?_⟩
          simpa [destination, targetMatches] using matched
        | inr destinationChart =>
          refine ⟨target, rfl, ?_, ?_⟩
          · rw [destination] at matched
            cases destinationChart <;> exact matched.1
          · apply matches_decode program first second first_ne second_ne potential
              (level + entry.amount) destinationChart target
            · simpa [destination] using matched
            · exact level_eq

theorem related_iterate (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (native : Option (State degree)) (code : ℤ × Control program)
    (related : Related program first second first_ne second_ne potential native code) (count : ℕ) :
    Related program first second first_ne second_ne potential
      (((Iteration.eventAdvance program)^[count]) native)
      (((GuardTranslations.step (table program first second first_ne second_ne potential) none)^[count]) code) := by
  induction count with
  | zero => exact related
  | succ count previous =>
    simpa only [Function.iterate_succ_apply'] using
      related_step program first second first_ne second_ne potential rows _ _ previous

theorem compiled_halting_iff (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (code : ℤ × Control program)
    (related : Related program first second first_ne second_ne potential (some state) code) :
    GuardTranslations.halts (table program first second first_ne second_ne potential) none
        (accepting program) code = true ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  rw [GuardTranslations.halts_correct, Observation.stopped_dom_iff, Iteration.event_halting_iff]
  apply exists_congr
  intro count
  rw [related_accepting program first second first_ne second_ne potential _ _
    (related_iterate program first second first_ne second_ne potential rows _ _ related count)]

/-- Decide an actual event endpoint, accepting a stopping root before any chart encoding. -/
def sectionHalts (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ) (state : State degree) : Bool :=
  if stop program state then true
  else match SectionCode.encode first second potential (leftEvents program) (rightEvents program) state with
    | none => false
    | some code => GuardTranslations.halts
        (table program first second first_ne second_ne potential) none (accepting program)
        (code.1, some (.inr code.2))

theorem sectionHalts_correct (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (state : State degree) (hit : stop program state = true ∨ event program state = true) :
    sectionHalts program first second first_ne second_ne potential state = true ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  by_cases finished : stop program state = true
  · have halts : (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
      rw [Observation.stopped_dom_iff]
      exact ⟨0, finished⟩
    simp [sectionHalts, finished, halts]
  · have running : stop program state = false := Bool.eq_false_iff.mpr finished
    have probed : event program state = true := hit.resolve_left finished
    have present := (SectionCode.actual_event_iff program first second potential state).mpr probed
    obtain ⟨code, encoded⟩ := Option.isSome_iff_exists.mp present
    have decoded := SectionCode.actual_event_roundtrip program first second first_ne second_ne
      potential state probed
    rw [encoded] at decoded
    change SectionCode.decode first second first_ne second_ne potential
      (leftEvents program) (rightEvents program) code = some state at decoded
    have related : Related program first second first_ne second_ne potential (some state)
        (code.1, some (.inr code.2)) := ⟨state, rfl, running, decoded⟩
    simpa [sectionHalts, running, encoded] using
      compiled_halting_iff program first second first_ne second_ne potential rows state _ related

/-- Analyze the first actual excursion, then run the finite guarded-translation decider. -/
def halts (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ) (labels : Labels) : Bool :=
  match nextEvent program (observe labels) with
  | none => false
  | some result => sectionHalts program first second first_ne second_ne potential result.2

/-- The analysis decides the original native execution, including off-section inputs. -/
theorem halts_correct (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (labels : Labels) :
    halts program first second first_ne second_ne potential labels = true ↔
      (program.eval (Labels.prepare labels)).Dom := by
  cases found : nextEvent program (observe labels) with
  | none =>
    have diverges := nextEvent_none_diverges program labels found
    simp [halts, found, diverges]
  | some result =>
    have correct := sectionHalts_correct program first second first_ne second_ne potential rows
      result.2 (nextEvent_sound program (observe labels) found).2.1
    rw [native_nextEvent_dom program labels found]
    simpa [halts, found] using correct

end Monodromy.Research.NativeDecision


namespace Monodromy.Research.Symbolic

private theorem integer_nonnegative_primrec : Primrec (fun value : ℤ => decide (0 ≤ value)) := by
  have pieces := IntegerPrimrec.cases (α := ℤ) (β := Bool) Primrec.id
    (Primrec.const true).to₂ (Primrec.const false).to₂
  exact pieces.of_eq (fun value => by cases value <;> rfl)

private theorem constant_divisibility_primrec (divisor : ℤ) :
    Primrec (fun value : ℤ => decide (divisor ∣ value)) := by
  by_cases zero : divisor = 0
  · subst divisor
    exact ((Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))).decide).of_eq
      (fun value => by simp only [zero_dvd_iff, id_eq])
  · let base := divisor.natAbs - 1
    have positive : 0 < divisor.natAbs := Int.natAbs_pos.mpr zero
    have denominator : base + 1 = divisor.natAbs := by dsimp only [base]; omega
    have residue : Primrec (fun value : ℤ => (value % (divisor.natAbs : ℤ)).toNat) := by
      simpa only [denominator] using IntegerPrimrec.remainder base
    apply ((Primrec.eq.comp residue (Primrec.const 0)).decide).of_eq
    intro value
    apply decide_eq_decide.mpr
    have nonzero : (divisor.natAbs : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
    have nonnegative := Int.emod_nonneg value nonzero
    rw [Int.toNat_eq_zero, ← Int.natAbs_dvd (a := divisor), Int.dvd_iff_emod_eq_zero]
    omega

/-- Every fixed symbolic guard has primitive-recursive integer Boolean semantics. -/
theorem Guard.primrec_eval (term : Guard) : Primrec term.eval := by
  induction term with
  | constant value => exact Primrec.const value
  | nonneg slope offset =>
    exact integer_nonnegative_primrec.comp
      (IntegerPrimrec.add.comp (IntegerPrimrec.scale slope) (Primrec.const offset))
  | divides divisor slope offset =>
    exact (constant_divisibility_primrec divisor).comp
      (IntegerPrimrec.add.comp (IntegerPrimrec.scale slope) (Primrec.const offset))
  | conj first second one two => exact Primrec.and.comp one two
  | disj first second one two => exact Primrec.or.comp one two
  | neg term primitive => exact Primrec.not.comp primitive

end Monodromy.Research.Symbolic

namespace Monodromy.Research.GuardTranslations

open Symbolic

/-- Priority selection in a fixed row uses only its primitive-recursive guards. -/
theorem row_primrec {Q : Type*} [Primcodable Q] (row : List (Entry Q)) (escape : Q) :
    Primrec (fun value : ℤ =>
      match row.find? (fun entry => entry.guard.eval value) with
      | none => (value, escape)
      | some entry => (value + entry.amount, entry.target)) := by
  induction row with
  | nil => exact Primrec.id.pair (Primrec.const escape)
  | cons entry rest previous =>
    have selected : Primrec (fun value : ℤ => (value + entry.amount, entry.target)) :=
      (IntegerPrimrec.add.comp Primrec.id (Primrec.const entry.amount)).pair (Primrec.const entry.target)
    exact (Primrec.cond entry.guard.primrec_eval selected previous).of_eq fun value => by
      cases tested : entry.guard.eval value <;> simp [tested]

/-- Finite control and a fixed finite table give an ordinary primitive-recursive step. -/
theorem step_primrec {Q : Type*} [Fintype Q] [Primcodable Q]
    (table : Q → List (Entry Q)) (escape : Q) :
    Primrec (step table escape) := by
  let coding := Fintype.equivFin Q
  have row : ∀ control : Fin (Fintype.card Q),
      Primrec (fun value : ℤ => step table escape (value, coding.symm control)) := by
    intro control
    exact (row_primrec (table (coding.symm control)) escape).of_eq (fun value => by
      unfold step
      cases (table (coding.symm control)).find? (fun entry => entry.guard.eval value) <;> rfl)
  have curried : Primrec₂ (fun control : Fin (Fintype.card Q) => fun value : ℤ =>
      step table escape (value, coding.symm control)) :=
    Primrec.fin_curry₁.mpr row
  exact (curried.comp ((Primrec.dom_finite coding).comp Primrec.snd) Primrec.fst).of_eq
    (fun state => by simp)

private theorem integer_natAbs_primrec : Primrec Int.natAbs := by
  have pieces := IntegerPrimrec.cases (α := ℤ) (β := ℕ) Primrec.id
    Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂
  exact pieces.of_eq (fun value => by cases value <;> rfl)

/-- The proved first-stopping bound makes the complete halting predicate primitive recursive. -/
theorem halting_primrec {Q : Type*} [Fintype Q] [Primcodable Q]
    (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool) :
    PrimrecPred (fun state : ℤ × Q =>
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom) := by
  have heights : Primrec (PeriodicCounter.height (Q := Q) (period table) (radius table)) :=
    Primrec.nat_add.comp
      (Primrec.nat_max.comp (integer_natAbs_primrec.comp Primrec.fst) (Primrec.const (radius table)))
      (Primrec.const ((Fintype.card Q * period table + 1) * radius table))
  have bound : Primrec (fun state : ℤ × Q => Fintype.card Q *
      (2 * PeriodicCounter.height (period table) (radius table) state + 1)) :=
    Primrec.nat_mul.comp (Primrec.const (Fintype.card Q))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) heights))
  exact halting_primrec_of_bound (step table escape) (fun current => halt current.2)
    (fun state => Fintype.card Q * (2 * PeriodicCounter.height (period table) (radius table) state + 1))
    (step_primrec table escape) ((Primrec.dom_finite halt).comp Primrec.snd) bound
    (fun state => PeriodicCounter.halting_bound (step table escape) halt (period table) (radius table)
      (period_pos table) (tail_commute table escape) (step_jump table escape) state)

/-- The existing executable bounded search itself realizes the primitive-recursive predicate. -/
theorem halts_primrec {Q : Type*} [Fintype Q] [Primcodable Q]
    (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool) :
    Primrec (halts table escape halt) := by
  have accepted : PrimrecPred (fun state : ℤ × Q => halts table escape halt state = true) :=
    (halting_primrec table escape halt).of_eq (fun state => (halts_correct table escape halt state).symm)
  exact accepted.decide.of_eq (fun state => by simp)

end Monodromy.Research.GuardTranslations


namespace Monodromy.Research.NativeDecision
open CoupledContinuation Returns FarIntegral Symbolic
variable {degree : ℕ} [NeZero degree]

/-- A fixed affine input line uses one finite initializer row, then the existing decider. -/
def lineHalts (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) (input : ℤ) : Bool :=
  let level := height first second potential (point + input • direction, root)
  match (heightTable program first second potential point direction root moving).find?
      (fun entry => entry.guard.eval level) with
  | none => false
  | some entry => GuardTranslations.halts (table program first second first_ne second_ne potential)
      none (accepting program) (level + entry.amount, some entry.target)

theorem lineHalts_correct (program : Program degree) (first second : ℤ) (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) (input : ℤ) :
    lineHalts program first second first_ne second_ne potential point direction root moving input = true ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program))
        (point + input • direction, root)).Dom := by
  let source : State degree := (point + input • direction, root)
  let level := height first second potential source
  have recovered : (inverseParameter (linear first second direction)
      (height first second potential (point, root)) moving).eval level = input := by
    dsimp only [level, source]
    rw [height_on_line]
    exact (inverseParameter_image (linear first second direction)
      (height first second potential (point, root)) moving input).2
  change (match (heightTable program first second potential point direction root moving).find?
      (fun entry => entry.guard.eval level) with
      | none => false
      | some entry => GuardTranslations.halts (table program first second first_ne second_ne potential)
          none (accepting program) (level + entry.amount, some entry.target)) = true ↔
    (StateTransition.eval (Observation.stopped (next program) (stop program)) source).Dom
  cases chosen : (heightTable program first second potential point direction root moving).find?
      (fun entry => entry.guard.eval level) with
  | none =>
    have absent : nextEvent program source = none := by
      cases found : nextEvent program source with
      | none => rfl
      | some result =>
        obtain ⟨entry, member, enabled⟩ := heightTable_complete program first second potential
          point direction root moving input result found
        exact False.elim ((List.find?_eq_none.mp chosen) entry member enabled)
    have diverges : ¬ (StateTransition.eval (Observation.stopped (next program) (stop program)) source).Dom := by
      have clear := nextEvent_none_clear program source absent
      rw [Observation.stopped_dom_iff]
      rintro ⟨time, finished⟩
      cases time with
      | zero => exact Bool.noConfusion (clear.1.symm.trans finished)
      | succ time => exact Bool.noConfusion ((clear.2 (time + 1) (by omega)).1.symm.trans finished)
    simpa only [chosen, Bool.false_eq_true, false_iff] using diverges
  | some entry =>
    have member := List.mem_of_find?_eq_some chosen
    have enabled := List.find?_some chosen
    obtain ⟨time, target, found, matched, level_eq⟩ := heightTable_sound program first second potential
      rows point direction root moving level entry member enabled
    rw [recovered] at found
    have related : Related program first second first_ne second_ne potential (some target)
        (level + entry.amount, some entry.target) := by
      cases destination : entry.target with
      | inl marker =>
        exact ⟨target, rfl, by simpa [destination, targetMatches] using matched⟩
      | inr destinationChart =>
        refine ⟨target, rfl, ?_, ?_⟩
        · rw [destination] at matched
          cases destinationChart <;> exact matched.1
        · apply matches_decode program first second first_ne second_ne potential
            (level + entry.amount) destinationChart target
          · simpa [destination] using matched
          · exact level_eq
    have correct := compiled_halting_iff program first second first_ne second_ne potential rows target _ related
    have equal := nextEvent_eval_eq program source found
    rw [equal]
    simpa only [chosen] using correct

end Monodromy.Research.NativeDecision


namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- Stopped roots become zero-weight absorbing vertices for this finite check. -/
def quietTurn (program : Program degree) (root : Fin degree) : Fin degree :=
  if program.stop root then root else farTurn program root

/-- Ignored stopping rows carry zero deck weight. -/
def quietWeight (program : Program degree) (first second : ℤ) (root : Fin degree) : ℤ :=
  if program.stop root then 0 else linear first second (displacement program root)

/-- A finite test of the character on all far closed-path displacements. -/
def holonomyCheck (program : Program degree) (first second : ℤ) : Bool :=
  FiniteDrift.cycleCheck (quietTurn program) (quietWeight program first second)

def holonomyPotential (program : Program degree) (first second : ℤ) : Fin degree → ℤ :=
  FiniteDrift.cyclePotential (quietTurn program) (quietWeight program first second)

/-- The height correction is constructed from finite path data, rather than supplied. -/
theorem holonomyPotential_rows (program : Program degree) (first second : ℤ)
    (verified : holonomyCheck program first second = true) (root : Fin degree)
    (running : program.stop root = false) :
    linear first second (displacement program root) =
      holonomyPotential program first second (farTurn program root) -
        holonomyPotential program first second root := by
  have cycles := (FiniteDrift.cycleCheck_correct _ _).mp verified
  have row := FiniteDrift.cyclePotential_spec _ _ cycles root
  simpa only [holonomyPotential, quietWeight, quietTurn, running, Bool.false_eq_true, ite_false] using row

/-- Closed-path annihilation is exactly the obstruction measured by the row certificate. -/
theorem holonomyCheck_iff_potential (program : Program degree) (first second : ℤ) :
    holonomyCheck program first second = true ↔ ∃ potential : Fin degree → ℤ,
      ∀ root, program.stop root = false →
        linear first second (displacement program root) = potential (farTurn program root) - potential root := by
  constructor
  · intro verified
    exact ⟨holonomyPotential program first second, holonomyPotential_rows program first second verified⟩
  · rintro ⟨potential, rows⟩
    apply (FiniteDrift.cycleCheck_correct _ _).mpr
    apply FiniteDrift.cycleZero_of_coboundary _ _ potential
    intro root
    cases stopped : program.stop root with
    | false => simpa [quietWeight, quietTurn, stopped] using rows root stopped
    | true => simp [quietWeight, quietTurn, stopped]

/-- A transverse annihilator of far holonomy gives a native halting algorithm. -/
theorem holonomy_halting_correct (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (verified : holonomyCheck program first second = true) (labels : Labels) :
    NativeDecision.halts program first second first_ne second_ne
      (holonomyPotential program first second) labels = true ↔
        (program.eval (Labels.prepare labels)).Dom :=
  NativeDecision.halts_correct program first second first_ne second_ne _
    (holonomyPotential_rows program first second verified) labels

end Monodromy.Research.FarIntegral

namespace Monodromy.Research.ReturnWitness

example : FarIntegral.holonomyCheck program 2 1 = true := by decide

end Monodromy.Research.ReturnWitness


namespace Monodromy.Research.FiniteDrift

open FarIntegral

variable {Q : Type*}

/-- Summing edge characters gives the character of the actual deck displacement. -/
theorem prefixWeight_deck (turn : Q → Q) (jump : Q → ℤ × ℤ)
    (first second : ℤ) (rounds : ℕ) (root : Q) :
    prefixWeight turn (fun root => linear first second (jump root)) rounds root =
      linear first second (((step turn jump)^[rounds]) ((0, 0), root)).1 := by
  induction rounds with
  | zero => simp [prefixWeight, linear]
  | succ rounds previous =>
    change (∑ index ∈ Finset.range (rounds + 1),
      linear first second (jump ((turn^[index]) root))) = _
    rw [Finset.sum_range_succ]
    change prefixWeight turn (fun root => linear first second (jump root)) rounds root +
      linear first second (jump ((turn^[rounds]) root)) = _
    rw [previous, Function.iterate_succ_apply']
    change _ = linear first second
      ((((step turn jump)^[rounds]) ((0, 0), root)).1 +
        jump (((step turn jump)^[rounds]) ((0, 0), root)).2)
    rw [iterate_control]
    dsimp [linear]
    ring

end Monodromy.Research.FiniteDrift

namespace Monodromy.Research.FarIntegral

open CoupledContinuation Returns FiniteDrift

variable {degree : ℕ} [NeZero degree]

/-- The character vanishes on every closed far path consisting of running roots. -/
def ClosedDeckZero (program : Program degree) (first second : ℤ) : Prop :=
  ∀ root rounds,
    (∀ index < rounds, program.stop (((farTurn program)^[index]) root) = false) →
    ((farTurn program)^[rounds]) root = root →
      linear first second (((farNext program)^[rounds]) ((0, 0), root)).1 = 0

/-- The finite test is exactly the closed-deck condition on nonstopping paths. -/
theorem holonomyCheck_iff_closedDeckZero (program : Program degree) (first second : ℤ) :
    holonomyCheck program first second = true ↔ ClosedDeckZero program first second := by
  constructor
  · intro verified root rounds running closed
    have result := far_cycle_annihilated program first second
      (holonomyPotential program first second)
      (holonomyPotential_rows program first second verified) ((0, 0), root) rounds
      (fun index bounded => by
        change program.stop (((FiniteDrift.step (farTurn program) (displacement program))^[index])
          ((0, 0), root)).2 = false
        rw [iterate_control]
        exact running index bounded)
      (by
        change (((FiniteDrift.step (farTurn program) (displacement program))^[rounds])
          ((0, 0), root)).2 = root
        rw [iterate_control]
        exact closed)
    change linear first second
      ((((farNext program)^[rounds]) ((0, 0), root)).1 - (0 : ℤ × ℤ)) = 0 at result
    simpa only [sub_zero] using result
  · intro deck
    apply (cycleCheck_correct _ _).mpr
    intro root rounds closed
    cases stopped : program.stop root with
    | true =>
      have fixed : quietTurn program root = root := by simp [quietTurn, stopped]
      unfold prefixWeight
      apply Finset.sum_eq_zero
      intro index _
      rw [Function.iterate_fixed fixed]
      simp [quietWeight, stopped]
    | false =>
      have running : ∀ index < rounds,
          program.stop (((quietTurn program)^[index]) root) = false := by
        intro index bounded
        cases hit : program.stop (((quietTurn program)^[index]) root) with
        | false => rfl
        | true =>
          have fixed : quietTurn program (((quietTurn program)^[index]) root) =
              ((quietTurn program)^[index]) root := by simp [quietTurn, hit]
          have endpoint : ((quietTurn program)^[rounds]) root =
              ((quietTurn program)^[index]) root := by
            calc
              _ = ((quietTurn program)^[rounds - index + index]) root := by
                rw [Nat.sub_add_cancel (Nat.le_of_lt bounded)]
              _ = ((quietTurn program)^[rounds - index])
                  (((quietTurn program)^[index]) root) :=
                Function.iterate_add_apply _ _ _ _
              _ = _ := Function.iterate_fixed fixed _
          have same : root = ((quietTurn program)^[index]) root := closed.symm.trans endpoint
          rw [← same, stopped] at hit
          contradiction
      have same : ∀ index, index ≤ rounds →
          ((quietTurn program)^[index]) root = ((farTurn program)^[index]) root := by
        intro index
        induction index with
        | zero => intro _; rfl
        | succ index previous =>
          intro bounded
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          rw [show quietTurn program (((quietTurn program)^[index]) root) =
              farTurn program (((quietTurn program)^[index]) root) by
            simp [quietTurn, running index (by omega)]]
          rw [previous (by omega)]
      have actual := deck root rounds
        (fun index bounded => by
          rw [← same index (Nat.le_of_lt bounded)]
          exact running index bounded)
        (by rw [← same rounds (by omega)]; exact closed)
      calc
        _ = prefixWeight (farTurn program)
            (fun root => linear first second (displacement program root)) rounds root := by
          unfold prefixWeight
          apply Finset.sum_congr rfl
          intro index member
          have bounded := Finset.mem_range.mp member
          simp only [quietWeight, running index bounded, Bool.false_eq_true, ite_false]
          rw [same index (Nat.le_of_lt bounded)]
        _ = linear first second (((farNext program)^[rounds]) ((0, 0), root)).1 :=
          prefixWeight_deck (farTurn program) (displacement program) first second rounds root
        _ = 0 := actual

end Monodromy.Research.FarIntegral


namespace Monodromy.Research.NativeDecision

open CoupledContinuation Returns FarIntegral Symbolic

variable {degree : ℕ} [NeZero degree]

/-- A fixed input line has primitive-recursive halting semantics. -/
theorem lineHalts_primrec (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) :
    Primrec (lineHalts program first second first_ne second_ne potential point direction root moving) := by
  classical
  let : Primcodable (Control program) :=
    Primcodable.ofEquiv (Fin (Fintype.card (Control program))) (Fintype.equivFin (Control program))
  have continuation := GuardTranslations.halts_primrec
    (table program first second first_ne second_ne potential) none (accepting program)
  have rows : ∀ entries : List (HeightEntry program),
      Primrec (fun level : ℤ =>
        match entries.find? (fun entry => entry.guard.eval level) with
        | none => false
        | some entry => GuardTranslations.halts
            (table program first second first_ne second_ne potential) none (accepting program)
            (level + entry.amount, some entry.target)) := by
    intro entries
    induction entries with
    | nil => exact Primrec.const false
    | cons entry rest previous =>
      have chosen : Primrec (fun level : ℤ => GuardTranslations.halts
          (table program first second first_ne second_ne potential) none (accepting program)
          (level + entry.amount, some entry.target)) :=
        continuation.comp ((IntegerPrimrec.add.comp Primrec.id
          (Primrec.const entry.amount)).pair (Primrec.const (some entry.target)))
      exact (Primrec.cond entry.guard.primrec_eval chosen previous).of_eq (fun level => by
        cases tested : entry.guard.eval level <;> simp [tested])
  have level : Primrec (fun input : ℤ =>
      height first second potential (point + input • direction, root)) :=
    (IntegerPrimrec.add.comp (IntegerPrimrec.scale (linear first second direction))
      (Primrec.const (height first second potential (point, root)))).of_eq
      (fun input => (height_on_line first second potential point direction root input).symm)
  exact (rows (heightTable program first second potential point direction root moving)).comp level

/-- The geometric first integral gives a primitive-recursive halting predicate. -/
theorem line_halting_primrec (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root)
    (point direction : ℤ × ℤ) (root : Fin degree)
    (moving : linear first second direction ≠ 0) :
    PrimrecPred (fun input : ℤ =>
      (StateTransition.eval (Observation.stopped (next program) (stop program))
        (point + input • direction, root)).Dom) := by
  have primitive := Primrec.eq.comp
    (lineHalts_primrec program first second first_ne second_ne potential point direction root moving)
    (Primrec.const true)
  exact primitive.of_eq (fun input =>
    lineHalts_correct program first second first_ne second_ne potential rows point direction root moving input)

/-- The same decision remains primitive recursive under the project's fixed numeric input map. -/
theorem input_halting_primrec (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0) (potential : Fin degree → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root) :
    PrimrecPred (fun input : ℕ =>
      (program.eval (Labels.prepare (NativeInterface.inputLabels input))).Dom) := by
  have moving : linear first second (1, 0) ≠ 0 := by
    simpa [linear] using first_ne
  let test := fun root : Fin degree =>
    lineHalts program first second first_ne second_ne potential (0, 0) (1, 0) root moving
  have tests : Primrec₂ test := Primrec.fin_curry₁.mpr (fun root =>
    lineHalts_primrec program first second first_ne second_ne potential (0, 0) (1, 0) root moving)
  have memory : Primrec (fun input : ℕ => (NativeInterface.inputLabels input).1.1) :=
    (Primrec.fst.comp Primrec.fst).comp NativeInterface.primrec_inputLabels
  have root : Primrec (fun input : ℕ => Program.indexInt degree (NativeInterface.inputLabels input)) :=
    Program.primrec_indexInt.comp NativeInterface.primrec_inputLabels
  have test_primitive := tests.comp root memory
  have accepted := Primrec.eq.comp test_primitive (Primrec.const true)
  apply accepted.of_eq
  intro input
  have correct := lineHalts_correct program first second first_ne second_ne potential rows
    (0, 0) (1, 0) (Program.indexInt degree (NativeInterface.inputLabels input)) moving
    (NativeInterface.inputLabels input).1.1
  change test _ _ = true ↔ _ at correct
  apply correct.trans
  rw [native_dom]
  simp [observe, NativeInterface.inputLabels]

end Monodromy.Research.NativeDecision

namespace Monodromy.Research.FarIntegral

open CoupledContinuation

variable {degree : ℕ} [NeZero degree]

/-- A checked transverse annihilator gives a primitive-recursive native input domain. -/
theorem holonomy_input_halting_primrec (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (verified : holonomyCheck program first second = true) :
    PrimrecPred (fun input : ℕ =>
      (program.eval (Labels.prepare (NativeInterface.inputLabels input))).Dom) :=
  NativeDecision.input_halting_primrec program first second first_ne second_ne
    (holonomyPotential program first second) (holonomyPotential_rows program first second verified)

/-- The checked geometric class omits a partial function realized by the full native language. -/
theorem no_holonomy_hardFunction (program : Program degree) (first second : ℤ)
    (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (verified : holonomyCheck program first second = true) :
    ¬ Structure.Computes program ForwardBoundary.hardFunction := by
  intro realized
  have decision :=
    (holonomy_input_halting_primrec program first second first_ne second_ne verified).computablePred
  exact ForwardBoundary.hardFunction_undecidable
    (decision.of_eq (fun input => Structure.computes_dom realized input))

end Monodromy.Research.FarIntegral


namespace Monodromy.Research.FarIntegral
open CoupledContinuation
/-- The unchanged full language realizes an undecidable input domain outside every transverse check. -/
theorem exists_undecidable_outside :
    ∃ degree : ℕ, ∃ program : Program (degree + 1),
      Structure.Computes program ForwardBoundary.hardFunction ∧
      ¬ ComputablePred (fun input : ℕ =>
        (program.eval (Labels.prepare (NativeInterface.inputLabels input))).Dom) ∧
      ∀ first second : ℤ, first ≠ 0 → second ≠ 0 → holonomyCheck program first second = false := by
  obtain ⟨degree, program, realized⟩ :=
    Structure.realizable_of_partrec ForwardBoundary.hardFunction_partrec
  refine ⟨degree, program, realized, ?_, ?_⟩
  · intro decision
    exact ForwardBoundary.hardFunction_undecidable
      (decision.of_eq (fun input => Structure.computes_dom realized input))
  · intro first second first_ne second_ne
    apply Bool.eq_false_iff.mpr
    intro verified
    exact no_holonomy_hardFunction program first second first_ne second_ne verified realized
end Monodromy.Research.FarIntegral

namespace Monodromy.Research.IndependentCycles
open CoupledContinuation Returns FarIntegral

def program : Program 4 where
  table := fun root => match root.val with
    | 0 => [(.left, true), (.right, false), (.right, false), (.zeroLeft, false)]
    | 1 => [(.right, true), (.right, true), (.right, true), (.left, false), (.zeroRight, false)]
    | 2 => [(.left, true), (.zeroLeft, false), (.zeroLeft, false), (.zeroLeft, false),
        (.control, true), (.control, true)]
    | _ => []
  stop := fun root => root.val == 3

def delta (state : State 4) : State 4 :=
  match state.2.val with
  | 0 => ((state.1.1 - 1, state.1.2 + 2), if state.1.1 = 1 then 1 else 0)
  | 1 => ((state.1.1 + 1, state.1.2 - 3), if state.1.2 = 3 then 2 else 1)
  | 2 => ((state.1.1 - 1, state.1.2), if state.1.1 = 1 then 3 else 0)
  | _ => state

theorem next_delta (state : State 4) : next program state = delta state := by
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    all_goals simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
      Program.indexInt, zero, show left + -1 = 0 ↔ left = 1 by omega]; omega
  · by_cases zero : right = 3
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt, Program.indexInt, zero]
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
        Program.indexInt, zero, show right + -1 + -1 + -1 = 0 ↔ right = 3 by omega]
      omega
  · by_cases zero : left = 1
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt, Program.indexInt, zero]
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
        Program.indexInt, zero, show left + -1 = 0 ↔ left = 1 by omega]
      omega
  · simp [next, observe, program, delta, Word.evalInt, Program.indexInt]

def Good (state : State 4) : Prop :=
  match state.2.val with
  | 0 => 1 ≤ state.1.1 ∧ state.1.2 + 2 * state.1.1 = 3
  | 1 => state.1.1 ≤ 0 ∧ state.1.2 = 3 * (1 - state.1.1)
  | 2 => state.1.1 = 1 ∨ (2 ≤ state.1.1 ∧ state.1.2 + 2 * state.1.1 = 5)
  | _ => True

instance : DecidablePred Good := fun state => by
  unfold Good
  split <;> infer_instance

def rank (state : State 4) : ℕ :=
  match state.2.val with
  | 0 => state.1.1.toNat + 2
  | 1 => (-state.1.1).toNat + 2
  | 2 => if state.1.1 = 1 then 1 else state.1.1.toNat + 2
  | _ => 0

theorem good_next (state : State 4) : Good state ↔ Good (next program state) := by
  rw [next_delta]
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    · simp [Good, delta, zero]
    · simp [Good, delta, zero]
      omega
  · by_cases zero : right = 3 <;> simp [Good, delta, zero] <;> omega
  · by_cases zero : left = 1
    · simp [Good, delta, zero]
    · simp [Good, delta, zero]
      omega
  · rfl

theorem rank_drop (state : State 4) (good : Good state) (running : stop program state = false) :
    rank (next program state) < rank state := by
  rw [next_delta]
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    · simp [rank, delta, zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · by_cases zero : right = 3
    · simp [Good] at good
      have left_zero : left = 0 := by omega
      simp [rank, delta, zero, left_zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · by_cases zero : left = 1
    · simp [rank, delta, zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · simp [stop, program] at running


theorem stopped_good (state : State 4) (stopped : stop program state = true) : Good state := by
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root <;> simp [stop, program] at stopped
  trivial

theorem good_halts (state : State 4) (good : Good state) :
    (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  suffices ∀ bound : ℕ, ∀ current : State 4, rank current ≤ bound → Good current →
      (StateTransition.eval (Observation.stopped (next program) (stop program)) current).Dom by
    exact this (rank state) state le_rfl good
  intro bound
  induction bound using Nat.strong_induction_on with
  | h bound previous =>
    intro current within accepted
    rw [Observation.stopped_dom_iff]
    by_cases finished : stop program current = true
    · exact ⟨0, finished⟩
    · have running : stop program current = false := Bool.eq_false_iff.mpr finished
      have smaller := rank_drop current accepted running
      have future := previous (rank (next program current)) (by omega) (next program current) le_rfl
        ((good_next current).mp accepted)
      rw [Observation.stopped_dom_iff] at future
      obtain ⟨rounds, halted⟩ := future
      exact ⟨rounds + 1, by simpa only [Function.iterate_succ_apply] using halted⟩

/-- A complete arithmetic description of this native program's halting set. -/
theorem halting_iff (state : State 4) :
    (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom ↔ Good state := by
  constructor
  · rw [Observation.stopped_dom_iff]
    rintro ⟨rounds, finished⟩
    have same : ∀ time, Good state ↔ Good (((next program)^[time]) state) := by
      intro time
      induction time with
      | zero => rfl
      | succ time previous =>
        rw [Function.iterate_succ_apply']
        exact previous.trans (good_next _)
    exact (same rounds).mpr (stopped_good _ finished)
  · exact good_halts state

def halts (labels : Labels) : Bool := decide (Good (observe labels))

theorem halts_correct (labels : Labels) :
    halts labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  rw [native_dom, halting_iff]
  simp [halts]

/-- Both conditional probe families are present in the original finite words. -/
theorem probe_lines : leftEvents program = {1} ∧ rightEvents program = {3} := by decide

/-- The genuine far-root loops have independent deck drifts. -/
theorem character_zero (first second : ℤ) (potential : Fin 4 → ℤ)
    (rows : ∀ root, program.stop root = false →
      linear first second (displacement program root) = potential (farTurn program root) - potential root) :
    first = 0 ∧ second = 0 := by
  have first_row := rows 0 (by decide)
  have second_row := rows 1 (by decide)
  have first_shift : displacement program 0 = (-1, 2) := by decide
  have second_shift : displacement program 1 = (1, -3) := by decide
  have first_root : farTurn program 0 = 0 := by decide
  have second_root : farTurn program 1 = 1 := by decide
  rw [first_shift, first_root] at first_row
  rw [second_shift, second_root] at second_row
  dsimp only [linear] at first_row second_row
  omega


/-- The finite holonomy check fails for every nonzero character. -/
theorem holonomyCheck_iff (first second : ℤ) :
    holonomyCheck program first second = true ↔ first = 0 ∧ second = 0 := by
  constructor
  · intro verified
    exact character_zero first second _ (holonomyPotential_rows program first second verified)
  · rintro ⟨rfl, rfl⟩
    apply (holonomyCheck_iff_potential program 0 0).mpr
    exact ⟨fun _ => 0, fun _ _ => by simp [linear]⟩

/-- Changing either existing memory coordinate can change the native halting outcome. -/
theorem both_memories_matter :
    (program.eval (Labels.prepare (((1, 1), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((2, 1), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((1, 2), 0) : Labels))).Dom := by
  simp only [← halts_correct]
  decide

end Monodromy.Research.IndependentCycles


namespace Monodromy.Research.NativeArithmetic

open CoupledContinuation CounterContinuation

local instance (modulus : ℕ) : NeZero (Counter.DivMod.size modulus) :=
  ⟨by dsimp [Counter.DivMod.size]; omega⟩

local instance (modulus : ℕ) : NeZero (CounterPrimeProbe.size modulus) :=
  ⟨by dsimp [CounterPrimeProbe.size, Counter.DivMod.size]; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

/-- Fixed native words multiply every natural input by their fixed factor. -/
theorem multiply_eval (factor input : ℕ) :
    (compile (CounterMultiplication.program factor)).eval
      (encode (CounterMultiplication.configuration factor 0 input 0)) =
      Part.some (encode (CounterMultiplication.configuration factor
        (CounterMultiplication.finish factor) (factor * input) 0)) := by
  rw [eval_encode, CounterMultiplication.eval_result]
  rfl

/-- The quotient is returned in memory and its exact residue in finite control. -/
theorem divmod_eval (modulus : ℕ) [NeZero modulus] (input : ℕ) :
    (compile (Counter.DivMod.program modulus)).eval
      (encode (Counter.DivMod.configuration modulus (Counter.DivMod.consume modulus 0) input 0)) =
      Part.some (encode (Counter.DivMod.configuration modulus
        (Counter.DivMod.finish modulus (Counter.DivMod.residue modulus input))
        (input / modulus) 0)) := by
  rw [eval_encode, Counter.DivMod.eval_divmod]
  rfl

/-- Divisibility selects an exact quotient or a fully restored input at distinct exits. -/
theorem probe_eval (modulus : ℕ) [NeZero modulus] (input : ℕ) :
    (compile (CounterPrimeProbe.program modulus)).eval
      (encode (CounterPrimeProbe.configuration modulus (CounterPrimeProbe.entry modulus) input 0)) =
      Part.some (if modulus ∣ input then
        encode (CounterPrimeProbe.configuration modulus (CounterPrimeProbe.success modulus)
          (input / modulus) 0)
        else encode (CounterPrimeProbe.configuration modulus (CounterPrimeProbe.failure modulus) input 0)) := by
  rw [eval_encode, CounterPrimeProbe.eval_result]
  split <;> rfl

end Monodromy.Research.NativeArithmetic


noncomputable section

namespace Monodromy.Research.NativeFirstReturn

open CoupledContinuation

variable {m : ℕ} [NeZero m]

local instance (source : Counter.Program 3 m) : NeZero (Counter.Compression.size source) :=
  ⟨by have bounded := (Counter.Compression.dispatch source 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

/-- An abbreviation for the existing counter-to-native compiler. -/
abbrev native (source : Counter.Program 3 m) :=
  CounterContinuation.compile (Counter.Compression.program source)

def mark (source : Counter.Program 3 m) (position : Fin (Counter.Compression.size source)) : Bool :=
  @decide (Counter.Compression.Boundary source position)
    (by unfold Counter.Compression.Boundary; infer_instance)

/-- A phase-zero dispatch root, observed geometrically from the native state. -/
def Boundary (source : Counter.Program 3 m) (state : Memory) : Prop :=
  NativeTuring.MarkedBoundary (Counter.Compression.program source) (mark source) state

theorem boundary_encode_iff (source : Counter.Program 3 m)
    (state : Counter.Configuration 2 (Counter.Compression.size source)) :
    Boundary source (CounterContinuation.encode state) ↔
      Counter.Compression.Boundary source state.pc := by
  rw [Boundary, NativeTuring.markedBoundary_encode_iff]
  simp only [mark, decide_eq_true_eq]

private theorem lift_internal_step (source : Counter.Program 3 m)
    {first last : Counter.Configuration 2 (Counter.Compression.size source)}
    (edge : Counter.Compression.InternalStep source first last) :
    Relation.ReflTransGen
      (fun left right => (native source).step left = some right ∧ ¬ Boundary source left)
      (CounterContinuation.encode first) (CounterContinuation.encode last) := by
  obtain ⟨middle, initial, unmarked, final⟩ := NativeTuring.two_returns_marked
    (Counter.Compression.program source) (mark source) first last edge.1
  have first_unmarked : ¬ Boundary source (CounterContinuation.encode first) :=
    fun marked => edge.2 ((boundary_encode_iff source first).mp marked)
  exact Relation.ReflTransGen.head ⟨initial, first_unmarked⟩
    (Relation.ReflTransGen.single ⟨final, unmarked⟩)

private theorem lift_internal (source : Counter.Program 3 m)
    {first last : Counter.Configuration 2 (Counter.Compression.size source)}
    (run : Counter.Compression.InternalReaches source first last) :
    Relation.ReflTransGen
      (fun left right => (native source).step left = some right ∧ ¬ Boundary source left)
      (CounterContinuation.encode first) (CounterContinuation.encode last) := by
  induction run with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ edge previous => exact previous.trans (lift_internal_step source edge)

/-- A marked compression macro is a genuine positive native first return. -/
theorem lift_firstReturn (source : Counter.Program 3 m)
    {first last : Counter.Configuration 2 (Counter.Compression.size source)}
    (run : Counter.Compression.FirstReturn source first last)
    (marked_first : Counter.Compression.Boundary source first.pc)
    (marked_last : Counter.Compression.Boundary source last.pc) :
    ReversibleReturn.FirstReturn (native source).advance (Boundary source)
      (CounterContinuation.encode first) (CounterContinuation.encode last) := by
  obtain ⟨after, initial, interior⟩ := run
  obtain ⟨middle, departure, unmarked, arrival⟩ := NativeTuring.two_returns_marked
    (Counter.Compression.program source) (mark source) first after initial
  exact ReversibleReturn.firstReturn_of_relation
    (transition := fun left right => (native source).step left = some right)
    (fun edge => (native source).advance_of_step edge) departure
    (Relation.ReflTransGen.head ⟨arrival, unmarked⟩ (lift_internal source interior))
    ((boundary_encode_iff source first).mpr marked_first)
    ((boundary_encode_iff source last).mpr marked_last)

/-- Clean arithmetic data at an existing dispatch cell. -/
def point (source : Counter.Program 3 m) (position : Fin m) (value : ℕ) : Memory :=
  CounterContinuation.encode ⟨Counter.Compression.dispatch source position, ![value, 0]⟩

omit [NeZero m] in
private theorem dispatch_inc (source : Counter.Program 3 m) (row : Fin m)
    (register : Fin 3) (next : Fin m) (selected : source row = .inc register next) :
    Counter.Compression.program source (Counter.Compression.dispatch source row) =
      .dec 1 (Counter.Compression.mulTarget source row register next selected 0)
        (Counter.Compression.mulTarget source row register next selected 0) := by
  rw [Counter.Compression.program_dispatch]
  split
  next chosen => cases selected.symm.trans chosen
  next other target chosen =>
    rcases Counter.Instruction.inc.inj (selected.symm.trans chosen) with ⟨rfl, rfl⟩
    rfl
  next other zero nonzero chosen => cases selected.symm.trans chosen

omit [NeZero m] in
private theorem dispatch_dec (source : Counter.Program 3 m) (row : Fin m)
    (register : Fin 3) (zero nonzero : Fin m)
    (selected : source row = .dec register zero nonzero) :
    Counter.Compression.program source (Counter.Compression.dispatch source row) =
      .dec 1 (Counter.Compression.probeTarget source row register zero nonzero selected
        (CounterPrimeProbe.entry (PrimeCode.prime register)))
        (Counter.Compression.probeTarget source row register zero nonzero selected
          (CounterPrimeProbe.entry (PrimeCode.prime register))) := by
  rw [Counter.Compression.program_dispatch]
  split
  next chosen => cases selected.symm.trans chosen
  next other target chosen => cases selected.symm.trans chosen
  next other z nz chosen =>
    rcases Counter.Instruction.dec.inj (selected.symm.trans chosen) with ⟨rfl, rfl, rfl⟩
    rfl

/-- Every natural input is multiplied on its first native return to dispatch. -/
theorem multiply_firstReturn (source : Counter.Program 3 m) (row : Fin m)
    (register : Fin 3) (next : Fin m) (selected : source row = .inc register next) (value : ℕ) :
    ReversibleReturn.FirstReturn (native source).advance (Boundary source)
      (point source row value) (point source next (PrimeCode.prime register * value)) := by
  have run : Counter.Compression.FirstReturn source
      ⟨Counter.Compression.dispatch source row, ![value, 0]⟩
      ⟨Counter.Compression.dispatch source next, ![PrimeCode.prime register * value, 0]⟩ := by
    refine ⟨⟨Counter.Compression.mulTarget source row register next selected 0, ![value, 0]⟩,
      ?_, Counter.Compression.multiply_reaches source row register next selected value⟩
    exact Counter.step_dec_zero (Counter.Compression.program source) _
      (dispatch_inc source row register next selected) rfl
  exact lift_firstReturn source run ⟨row, rfl⟩ ⟨next, rfl⟩

/-- A successful native divisibility branch returns the exact quotient. -/
theorem divide_firstReturn (source : Counter.Program 3 m) (row : Fin m)
    (register : Fin 3) (zero nonzero : Fin m)
    (selected : source row = .dec register zero nonzero)
    (value : ℕ) (divides : PrimeCode.prime register ∣ value) :
    ReversibleReturn.FirstReturn (native source).advance (Boundary source)
      (point source row value) (point source nonzero (value / PrimeCode.prime register)) := by
  have run : Counter.Compression.FirstReturn source
      ⟨Counter.Compression.dispatch source row, ![value, 0]⟩
      ⟨Counter.Compression.dispatch source nonzero, ![value / PrimeCode.prime register, 0]⟩ := by
    refine ⟨⟨Counter.Compression.probeTarget source row register zero nonzero selected
        (CounterPrimeProbe.entry (PrimeCode.prime register)), ![value, 0]⟩,
      ?_, Counter.Compression.probe_success_reaches source row register zero nonzero selected value divides⟩
    exact Counter.step_dec_zero (Counter.Compression.program source) _
      (dispatch_dec source row register zero nonzero selected) rfl
  exact lift_firstReturn source run ⟨row, rfl⟩ ⟨nonzero, rfl⟩

/-- A failed divisibility branch returns the complete original input. -/
theorem restore_firstReturn (source : Counter.Program 3 m) (row : Fin m)
    (register : Fin 3) (zero nonzero : Fin m)
    (selected : source row = .dec register zero nonzero)
    (value : ℕ) (nondivides : ¬ PrimeCode.prime register ∣ value) :
    ReversibleReturn.FirstReturn (native source).advance (Boundary source)
      (point source row value) (point source zero value) := by
  have run : Counter.Compression.FirstReturn source
      ⟨Counter.Compression.dispatch source row, ![value, 0]⟩
      ⟨Counter.Compression.dispatch source zero, ![value, 0]⟩ := by
    refine ⟨⟨Counter.Compression.probeTarget source row register zero nonzero selected
        (CounterPrimeProbe.entry (PrimeCode.prime register)), ![value, 0]⟩,
      ?_, Counter.Compression.probe_failure_reaches source row register zero nonzero selected value nondivides⟩
    exact Counter.step_dec_zero (Counter.Compression.program source) _
      (dispatch_dec source row register zero nonzero selected) rfl
  exact lift_firstReturn source run ⟨row, rfl⟩ ⟨zero, rfl⟩

end Monodromy.Research.NativeFirstReturn


end


noncomputable section

namespace Monodromy.Research.TwoPrimeReturn

open CoupledContinuation

variable {m : ℕ}

private theorem register_injective : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) := by
  intro first second same
  apply Fin.ext
  exact congrArg (fun value : Fin 3 => value.val) same

def lifted (source : Counter.Program 2 m) : Counter.Program 3 m :=
  Counter.RegisterRelocation.program Fin.castSucc source

def liftState (state : Counter.Configuration 2 m) : Counter.Configuration 3 m :=
  Counter.RegisterRelocation.embed Fin.castSucc (fun _ => 0) state

theorem liftState_read (state : Counter.Configuration 2 m) (register : Fin 2) :
    (liftState state).counters register.castSucc = state.counters register :=
  Counter.RegisterRelocation.embed_read Fin.castSucc register_injective (fun _ => 0) state register

theorem liftState_third (state : Counter.Configuration 2 m) : (liftState state).counters 2 = 0 := by
  apply Counter.RegisterRelocation.embed_outside
  intro register same
  have values := congrArg (fun value : Fin 3 => value.val) same
  have bounded := register.isLt
  change register.val = 2 at values
  omega

theorem liftState_injective : Function.Injective (@liftState m) := by
  intro first second same
  have positions : first.pc = second.pc :=
    congrArg (fun state : Counter.Configuration 3 m => state.pc) same
  have values : first.counters = second.counters := by
    funext register
    rw [← liftState_read first register, ← liftState_read second register, same]
  cases first
  cases second
  simp_all

theorem step_liftState (source : Counter.Program 2 m) (state : Counter.Configuration 2 m) :
    Counter.step (lifted source) (liftState state) = (Counter.step source state).map liftState :=
  Counter.RegisterRelocation.step_embed Fin.castSucc register_injective (fun _ => 0) source state

def prime (register : Fin 2) : ℕ := if register = 0 then 2 else 3

theorem prime_castSucc (register : Fin 2) : PrimeCode.prime register.castSucc = prime register := by
  fin_cases register <;> rfl

def code (state : Counter.Configuration 2 m) : ℕ :=
  2 ^ state.counters 0 * 3 ^ state.counters 1

theorem encode_liftState (state : Counter.Configuration 2 m) :
    PrimeCode.encode (liftState state).counters = code state := by
  have first := liftState_read state 0
  have second := liftState_read state 1
  change (liftState state).counters 0 = state.counters 0 at first
  change (liftState state).counters 1 = state.counters 1 at second
  simp only [PrimeCode.encode, first, second, liftState_third, pow_zero, mul_one, code]

/-- Fresh divisibility tests read the two source registers exactly. -/
theorem prime_dvd_code (state : Counter.Configuration 2 m) (register : Fin 2) :
    prime register ∣ code state ↔ state.counters register ≠ 0 := by
  have meaning := PrimeCode.prime_dvd_encode_iff (liftState state).counters register.castSucc
  rw [prime_castSucc, encode_liftState, liftState_read] at meaning
  exact meaning

def iota (source : Counter.Program 2 m) (state : Counter.Configuration 2 m) : Memory :=
  CounterContinuation.encode (Counter.Compression.encode (lifted source) (liftState state))

theorem iota_injective (source : Counter.Program 2 m) : Function.Injective (iota source) :=
  CounterContinuation.encode_injective.comp
    ((Counter.Compression.encode_injective (lifted source)).comp liftState_injective)

theorem iota_point (source : Counter.Program 2 m) (state : Counter.Configuration 2 m) :
    iota source state = NativeFirstReturn.point (lifted source) state.pc (code state) := by
  change CounterContinuation.encode ⟨Counter.Compression.dispatch (lifted source) state.pc,
      ![PrimeCode.encode (liftState state).counters, 0]⟩ = _
  rw [encode_liftState]
  rfl

variable [NeZero m]

local instance (source : Counter.Program 2 m) : NeZero (Counter.Compression.size (lifted source)) :=
  ⟨by have bounded := (Counter.Compression.dispatch (lifted source) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

abbrev program (source : Counter.Program 2 m) := NativeFirstReturn.native (lifted source)

abbrev Boundary (source : Counter.Program 2 m) := NativeFirstReturn.Boundary (lifted source)

/-- The same native machine preserves the entire source result, halting, and divergence. -/
theorem eval_iota (source : Counter.Program 2 m) (state : Counter.Configuration 2 m) :
    (program source).eval (iota source state) = iota source <$> Counter.eval source state := by
  rw [program, iota, CounterContinuation.eval_encode, Counter.Compression.eval_encode]
  change CounterContinuation.encode <$> (Counter.Compression.encode (lifted source) <$>
    Counter.eval (Counter.RegisterRelocation.program Fin.castSucc source)
      (Counter.RegisterRelocation.embed Fin.castSucc (fun _ => 0) state)) = _
  rw [Counter.RegisterRelocation.eval_embed Fin.castSucc register_injective]
  simp only [Part.map_eq_map, Part.map_map]
  rfl

/-- Every source step is the positive first return of this one compiled word table. -/
theorem step_firstReturn (source : Counter.Program 2 m)
    {first last : Counter.Configuration 2 m} (transition : Counter.step source first = some last) :
    ReversibleReturn.FirstReturn (program source).advance (Boundary source)
      (iota source first) (iota source last) := by
  have relocated : Counter.step (lifted source) (liftState first) = some (liftState last) := by
    rw [step_liftState, transition]
    rfl
  exact NativeFirstReturn.lift_firstReturn (lifted source)
    (Counter.Compression.step_firstReturn (lifted source) relocated)
    ⟨first.pc, rfl⟩ ⟨last.pc, rfl⟩

/-- A source increment multiplies the branch code by its corresponding prime. -/
theorem multiply_firstReturn (source : Counter.Program 2 m) (state : Counter.Configuration 2 m)
    (register : Fin 2) (next : Fin m) (selected : source state.pc = .inc register next) :
    ReversibleReturn.FirstReturn (program source).advance (Boundary source)
      (iota source state)
      (NativeFirstReturn.point (lifted source) next (prime register * code state)) := by
  have instruction : lifted source state.pc = .inc register.castSucc next := by
    simp only [lifted, Counter.RegisterRelocation.program, selected, Counter.RegisterRelocation.instruction]
  rw [iota_point]
  simpa only [prime_castSucc] using NativeFirstReturn.multiply_firstReturn
    (lifted source) state.pc register.castSucc next instruction (code state)

/-- A nonzero source register selects exact division on the same native dispatch section. -/
theorem divide_firstReturn (source : Counter.Program 2 m) (state : Counter.Configuration 2 m)
    (register : Fin 2) (zero nonzero : Fin m)
    (selected : source state.pc = .dec register zero nonzero) (positive : state.counters register ≠ 0) :
    ReversibleReturn.FirstReturn (program source).advance (Boundary source)
      (iota source state)
      (NativeFirstReturn.point (lifted source) nonzero (code state / prime register)) := by
  have instruction : lifted source state.pc = .dec register.castSucc zero nonzero := by
    simp only [lifted, Counter.RegisterRelocation.program, selected, Counter.RegisterRelocation.instruction]
  have divides : PrimeCode.prime register.castSucc ∣ code state := by
    rw [prime_castSucc]
    exact (prime_dvd_code state register).mpr positive
  rw [iota_point]
  simpa only [prime_castSucc] using NativeFirstReturn.divide_firstReturn
    (lifted source) state.pc register.castSucc zero nonzero instruction (code state) divides

/-- A zero source register takes the complementary guard and retains the complete code. -/
theorem restore_firstReturn (source : Counter.Program 2 m) (state : Counter.Configuration 2 m)
    (register : Fin 2) (zero nonzero : Fin m)
    (selected : source state.pc = .dec register zero nonzero) (empty : state.counters register = 0) :
    ReversibleReturn.FirstReturn (program source).advance (Boundary source)
      (iota source state) (NativeFirstReturn.point (lifted source) zero (code state)) := by
  have instruction : lifted source state.pc = .dec register.castSucc zero nonzero := by
    simp only [lifted, Counter.RegisterRelocation.program, selected, Counter.RegisterRelocation.instruction]
  have nondivides : ¬ PrimeCode.prime register.castSucc ∣ code state := by
    rw [prime_castSucc, prime_dvd_code]
    exact not_not.mpr empty
  rw [iota_point]
  exact NativeFirstReturn.restore_firstReturn
    (lifted source) state.pc register.castSucc zero nonzero instruction (code state) nondivides

end Monodromy.Research.TwoPrimeReturn

end


noncomputable section

namespace Monodromy.Research.TwoPrimeBoundary

open Turing CoupledContinuation

local instance (source : ToPartrec.Code) :
    NeZero (Counter.Compression.size (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))) :=
  ⟨by have bounded := (Counter.Compression.dispatch
      (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

abbrev program (source : ToPartrec.Code) := TwoPrimeReturn.program (NativeInterface.counterProgram source)

def inputControl (source : ToPartrec.Code) (letter : Fin NativeInterface.letters) : ℤ :=
  CounterContinuation.label (Counter.Compression.dispatch
    (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))
    (Fin.castAdd (NativeInterface.bodySize source) letter)) 0

/-- The two source counters start at (3^rightCode,0), hence their new code is 2^(3^rightCode). -/
def inputLabels (source : ToPartrec.Code) (input : ℕ) : Labels :=
  ((Int.ofNat (2 ^ (3 ^ NativeInterface.rightCode input)), 0),
    inputControl source (NativeInterface.word input).headI)

theorem primrec_inputLabels (source : ToPartrec.Code) : Primrec (inputLabels source) := by
  have memory : Primrec (fun input : ℕ => Int.ofNat (2 ^ (3 ^ NativeInterface.rightCode input))) :=
    IntegerPrimrec.ofNat.comp ((PrimeReadout.primrec_power 2).comp
      ((PrimeReadout.primrec_power 3).comp NativeInterface.primrec_rightCode))
  have control : Primrec (fun input : ℕ => inputControl source (NativeInterface.word input).headI) :=
    (Primrec.dom_finite (inputControl source)).comp (Primrec.list_headI.comp NativeInterface.primrec_word)
  exact (memory.pair (Primrec.const 0)).pair control

/-- The explicit integer input is precisely the faithful source-configuration embedding. -/
theorem input_prepare (source : ToPartrec.Code) (input : ℕ) :
    Labels.prepare (inputLabels source input) =
      TwoPrimeReturn.iota (NativeInterface.counterProgram source) (NativeInterface.initial source input) := by
  rw [TwoPrimeReturn.iota_point]
  simp [NativeFirstReturn.point, CounterContinuation.encode, Labels.prepare, inputLabels, inputControl,
    TwoPrimeReturn.code, NativeInterface.initial, Counter.EntryDispatch.entryState]

/-- Every complete source result is retained by actual two-prime native execution. -/
theorem native_eval (source : ToPartrec.Code) (input : ℕ) :
    (program source).eval (Labels.prepare (inputLabels source input)) =
      TwoPrimeReturn.iota (NativeInterface.counterProgram source) <$>
        Counter.eval (NativeInterface.counterProgram source) (NativeInterface.initial source input) := by
  rw [input_prepare]
  exact TwoPrimeReturn.eval_iota (NativeInterface.counterProgram source) (NativeInterface.initial source input)

theorem input_dom (source : ToPartrec.Code) (input : ℕ) :
    ((program source).eval (Labels.prepare (inputLabels source input))).Dom ↔
      ((NativeInterface.program source).evalInt (NativeInterface.inputLabels input)).Dom := by
  calc
    _ ↔ (Counter.eval (NativeInterface.counterProgram source) (NativeInterface.initial source input)).Dom := by
      rw [native_eval]
      rfl
    _ ↔ ((NativeInterface.program source).eval (Labels.prepare (NativeInterface.inputLabels input))).Dom := by
      rw [← NativeInterface.initial_encode source input]
      exact (CounterContinuation.halting_iff (NativeInterface.counterProgram source)
        (NativeInterface.initial source input)).symm
    _ ↔ _ := Program.eval_dom_prepareInt _ _

/-- Every partial-recursive domain is a halting domain of the same two-prime dispatch family. -/
theorem every_partrec_domain {function : ℕ → Part ℕ} (effective : Partrec function) :
    ∃ source : ToPartrec.Code, ∀ input : ℕ,
      ((program source).eval (Labels.prepare (inputLabels source input))).Dom ↔ (function input).Dom := by
  obtain ⟨source, correct⟩ := NativeInterface.every_partrec effective
  refine ⟨source, fun input => ?_⟩
  exact (input_dom source input).trans ((congrArg Part.Dom (correct input)).to_iff)

/-- One fixed two-prime native word table has an undecidable halting predicate. -/
theorem exists_undecidable_halting :
    ∃ source : ToPartrec.Code,
      ¬ ComputablePred (fun labels : Labels => ((program source).eval (Labels.prepare labels)).Dom) := by
  obtain ⟨source, domains⟩ := every_partrec_domain ForwardBoundary.hardFunction_partrec
  refine ⟨source, ?_⟩
  intro decision
  have input_decision := ForwardBoundary.computablePred_comp decision (primrec_inputLabels source).to_comp
  exact ForwardBoundary.hardFunction_undecidable (input_decision.of_eq domains)

end Monodromy.Research.TwoPrimeBoundary

end


namespace Monodromy.Research.ExpansionCounterexample
open CoupledContinuation Returns FarIntegral

def program : Program 4 where
  table := fun root => match root.val with
    | 0 => [(.left, true), (.right, false), (.right, false), (.zeroLeft, false)]
    | 1 => [(.right, true), (.left, false), (.zeroRight, false)]
    | 2 => [(.left, true), (.zeroLeft, false), (.zeroLeft, false), (.zeroLeft, false),
        (.control, true), (.control, true)]
    | _ => []
  stop := fun root => root.val == 3

def delta (state : State 4) : State 4 :=
  match state.2.val with
  | 0 => ((state.1.1 - 1, state.1.2 + 2), if state.1.1 = 1 then 1 else 0)
  | 1 => ((state.1.1 + 1, state.1.2 - 1), if state.1.2 = 1 then 2 else 1)
  | 2 => ((state.1.1 - 1, state.1.2), if state.1.1 = 1 then 3 else 0)
  | _ => state

theorem next_delta (state : State 4) : next program state = delta state := by
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    all_goals simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
      Program.indexInt, zero, show left + -1 = 0 ↔ left = 1 by omega]; omega
  · by_cases zero : right = 1
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt, Program.indexInt, zero]
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
        Program.indexInt, zero, show right + -1 = 0 ↔ right = 1 by omega]
      omega
  · by_cases zero : left = 1
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt, Program.indexInt, zero]
    · simp [next, observe, program, delta, Word.evalInt, Gate.evalInt,
        Program.indexInt, zero, show left + -1 = 0 ↔ left = 1 by omega]
      omega
  · simp [next, observe, program, delta, Word.evalInt, Program.indexInt]

def Good (state : State 4) : Prop :=
  match state.2.val with
  | 0 => 1 ≤ state.1.1 ∧ state.1.2 + 2 * state.1.1 = 1
  | 1 => state.1.1 ≤ 0 ∧ state.1.2 = 1 - state.1.1
  | 2 => state.1.1 = 1 ∨ (2 ≤ state.1.1 ∧ state.1.2 + 2 * state.1.1 = 3)
  | _ => True

instance : DecidablePred Good := fun state => by
  unfold Good
  split <;> infer_instance

def rank (state : State 4) : ℕ :=
  match state.2.val with
  | 0 => state.1.1.toNat + 2
  | 1 => (-state.1.1).toNat + 2
  | 2 => if state.1.1 = 1 then 1 else state.1.1.toNat + 2
  | _ => 0

theorem good_next (state : State 4) : Good state ↔ Good (next program state) := by
  rw [next_delta]
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    · simp [Good, delta, zero]
    · simp [Good, delta, zero]
      omega
  · by_cases zero : right = 1 <;> simp [Good, delta, zero] <;> omega
  · by_cases zero : left = 1
    · simp [Good, delta, zero]
    · simp [Good, delta, zero]
      omega
  · rfl

theorem rank_drop (state : State 4) (good : Good state) (running : stop program state = false) :
    rank (next program state) < rank state := by
  rw [next_delta]
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  · by_cases zero : left = 1
    · simp [rank, delta, zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · by_cases zero : right = 1
    · simp [Good] at good
      have left_zero : left = 0 := by omega
      simp [rank, delta, zero, left_zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · by_cases zero : left = 1
    · simp [rank, delta, zero]
    · simp [Good] at good
      simp [rank, delta, zero]
      omega
  · simp [stop, program] at running

theorem stopped_good (state : State 4) (stopped : stop program state = true) : Good state := by
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root <;> simp [stop, program] at stopped
  trivial

theorem good_halts (state : State 4) (good : Good state) :
    (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  suffices ∀ bound : ℕ, ∀ current : State 4, rank current ≤ bound → Good current →
      (StateTransition.eval (Observation.stopped (next program) (stop program)) current).Dom by
    exact this (rank state) state le_rfl good
  intro bound
  induction bound using Nat.strong_induction_on with
  | h bound previous =>
    intro current within accepted
    rw [Observation.stopped_dom_iff]
    by_cases finished : stop program current = true
    · exact ⟨0, finished⟩
    · have running : stop program current = false := Bool.eq_false_iff.mpr finished
      have smaller := rank_drop current accepted running
      have future := previous (rank (next program current)) (by omega) (next program current) le_rfl
        ((good_next current).mp accepted)
      rw [Observation.stopped_dom_iff] at future
      obtain ⟨rounds, halted⟩ := future
      exact ⟨rounds + 1, by simpa only [Function.iterate_succ_apply] using halted⟩

/-- A complete arithmetic description of the halting set of the unchanged native words. -/
theorem halting_iff (state : State 4) :
    (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom ↔ Good state := by
  constructor
  · rw [Observation.stopped_dom_iff]
    rintro ⟨rounds, finished⟩
    have same : ∀ time, Good state ↔ Good (((next program)^[time]) state) := by
      intro time
      induction time with
      | zero => rfl
      | succ time previous =>
        rw [Function.iterate_succ_apply']
        exact previous.trans (good_next _)
    exact (same rounds).mpr (stopped_good _ finished)
  · exact good_halts state

def halts (labels : Labels) : Bool := decide (Good (observe labels))

theorem halts_correct (labels : Labels) :
    halts labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  rw [native_dom, halting_iff]
  simp [halts]

/-- Both conditional probe families are present in the original finite words. -/
theorem probe_lines : leftEvents program = {1} ∧ rightEvents program = {1} := by decide

private theorem next0 (left right : ℤ) :
    program.nextInt ((left, right), 0) = ((left - 1, right + 2), if left = 1 then 1 else 0) := by
  by_cases zero : left = 1
  all_goals simp [Program.nextInt, Program.indexInt, program, Word.evalInt, Gate.evalInt,
    zero, show left + -1 = 0 ↔ left = 1 by omega]; omega

private theorem next1 (left right : ℤ) :
    program.nextInt ((left, right), 1) = ((left + 1, right - 1), if right = 1 then 2 else 1) := by
  by_cases zero : right = 1
  · simp [Program.nextInt, Program.indexInt, program, Word.evalInt, Gate.evalInt, zero]
  · simp [Program.nextInt, Program.indexInt, program, Word.evalInt, Gate.evalInt,
      zero, show right + -1 = 0 ↔ right = 1 by omega]
    omega

private theorem next2 (left right : ℤ) :
    program.nextInt ((left, right), 2) = ((left - 1, right), if left = 1 then 3 else 0) := by
  by_cases zero : left = 1
  · simp [Program.nextInt, Program.indexInt, program, Word.evalInt, Gate.evalInt, zero]
  · simp [Program.nextInt, Program.indexInt, program, Word.evalInt, Gate.evalInt,
      zero, show left + -1 = 0 ↔ left = 1 by omega]
    omega

private theorem left_prefix (length time : ℕ) (right : ℤ) (before : time ≤ length) :
    ((program.nextInt^[time]) (((length : ℤ) + 1, right), 0)) =
      ((((length : ℤ) + 1 - time, right + 2 * time)), 0) := by
  induction time with
  | zero => simp
  | succ time previous =>
    rw [Function.iterate_succ_apply', previous (by omega), next0]
    have away : (length : ℤ) + 1 - time ≠ 1 := by omega
    rw [ite_eq_right away]
    congr 2 <;> omega

private theorem left_finish (length : ℕ) (right : ℤ) :
    ((program.nextInt^[length + 1]) (((length : ℤ) + 1, right), 0)) =
      ((0, right + 2 * (length + 1)), 1) := by
  rw [Function.iterate_succ_apply', left_prefix length length right le_rfl]
  have one : (length : ℤ) + 1 - length = 1 := by omega
  rw [one, next0]
  simp
  omega

private theorem right_prefix (length time : ℕ) (left : ℤ) (before : time ≤ length) :
    ((program.nextInt^[time]) ((left, (length : ℤ) + 1), 1)) =
      ((left + time, (length : ℤ) + 1 - time), 1) := by
  induction time with
  | zero => simp
  | succ time previous =>
    rw [Function.iterate_succ_apply', previous (by omega), next1]
    have away : (length : ℤ) + 1 - time ≠ 1 := by omega
    rw [ite_eq_right away]
    congr 2 <;> omega

private theorem right_finish (length : ℕ) (left : ℤ) :
    ((program.nextInt^[length + 1]) ((left, (length : ℤ) + 1), 1)) =
      ((left + (length + 1), 0), 2) := by
  rw [Function.iterate_succ_apply', right_prefix length length left le_rfl]
  have one : (length : ℤ) + 1 - length = 1 := by omega
  rw [one, next1]
  simp
  omega

/-- The section is the existing control root 2, not the probe-event section E. -/
def Boundary (state : Memory) : Prop := controlRoot 4 state = (Radix.omega 4 (2 : Fin 4) : ℂ)

private theorem boundary_prepare (left right : ℤ) (root : Fin 4) :
    Boundary (Labels.prepare ((left, right), root.val)) ↔ root = 2 := by
  have observed : controlRoot 4 (Labels.prepare ((left, right), root.val)) = (Radix.omega 4 root : ℂ) := by
    rw [Labels.prepare, controlRoot_prepare]
    have exact_root := congrArg (fun value : Circle => (value : ℂ)) (Radix.readRoot_digit 4 0 root)
    simpa only [mul_zero, zero_add] using exact_root
  rw [Boundary, observed]
  constructor
  · intro equal
    exact Radix.omega_injective 4 (Subtype.ext equal)
  · rintro rfl
    rfl

def initial (value : ℕ) : Labels := (((value : ℤ) + 2, 0), 2)
noncomputable def point (value : ℕ) : Memory := Labels.prepare (initial value)

theorem point_injective : Function.Injective point := by
  intro first second equal
  have labels_equal : initial first = initial second := prepare_injective equal
  have values := congrArg (fun labels : Labels => labels.1.1) labels_equal
  dsimp only [initial] at values
  omega

private theorem departure (value : ℕ) : program.nextInt (initial value) = (((value : ℤ) + 1, 0), 0) := by
  rw [initial, next2, ite_eq_right (by omega)]
  congr 2; omega

private theorem middle (value : ℕ) :
    ((program.nextInt^[value + 2]) (initial value)) = ((0, 2 * ((value : ℤ) + 1)), 1) := by
  rw [show value + 2 = (value + 1) + 1 by omega,
    Function.iterate_add_apply, Function.iterate_one, departure]
  simpa only [zero_add] using left_finish value 0

private theorem endpoint (value : ℕ) :
    ((program.nextInt^[3 * value + 4]) (initial value)) = initial (2 * value) := by
  have count : 3 * value + 4 = (2 * value + 2) + (value + 2) := by omega
  rw [count, Function.iterate_add_apply, middle]
  have data : 2 * ((value : ℤ) + 1) = ((2 * value + 1 : ℕ) : ℤ) + 1 := by omega
  rw [data]
  rw [show 2 * value + 2 = (2 * value + 1) + 1 by omega, right_finish]
  simp only [initial, zero_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 2

private theorem interior (value time : ℕ) (positive : 0 < time) (before : time < 3 * value + 4) :
    ∃ left right : ℤ, ((program.nextInt^[time]) (initial value)) = ((left, right), 0) ∨
      ((program.nextInt^[time]) (initial value)) = ((left, right), 1) := by
  by_cases early : time ≤ value + 1
  · have stamp : time = (time - 1) + 1 := by omega
    rw [stamp, Function.iterate_add_apply, Function.iterate_one, departure,
      left_prefix value (time - 1) 0 (by omega)]
    exact ⟨_, _, Or.inl rfl⟩
  · have stamp : time = (time - (value + 2)) + (value + 2) := by omega
    rw [stamp, Function.iterate_add_apply, middle]
    have data : 2 * ((value : ℤ) + 1) = ((2 * value + 1 : ℕ) : ℤ) + 1 := by omega
    rw [data, right_prefix (2 * value + 1) (time - (value + 2)) 0 (by omega)]
    exact ⟨_, _, Or.inr rfl⟩

/-- One fixed five-loop program doubles an unbounded parameter on actual positive first returns.
The same root-2 section is used after each composition. -/
theorem doubling_firstReturn (value : ℕ) :
    ReversibleReturn.FirstReturn program.advance Boundary (point value) (point (2 * value)) ∧
      ((program.advance^[3 * value + 4]) (point value)) = point (2 * value) ∧
      StateTransition.Reaches program.step (point value) (point (2 * value)) := by
  have lifts : Function.Semiconj Labels.prepare program.nextInt program.advance :=
    fun labels => (Program.advance_prepareInt program labels).symm
  have lifted (time : ℕ) : ((program.advance^[time]) (point value)) =
      Labels.prepare ((program.nextInt^[time]) (initial value)) :=
    (lifts.iterate_right time (initial value)).symm
  have final : ((program.advance^[3 * value + 4]) (point value)) = point (2 * value) := by
    rw [lifted, endpoint]
    rfl
  have marked (input : ℕ) : Boundary (point input) :=
    (boundary_prepare ((input : ℤ) + 2) 0 (2 : Fin 4)).mpr rfl
  have unmarked (time : ℕ) (positive : 0 < time) (before : time < 3 * value + 4) :
      ¬ Boundary (((program.advance^[time]) (point value))) := by
    rw [lifted]
    obtain ⟨left, right, zero | one⟩ := interior value time positive before
    · rw [zero]
      exact fun boundary => (by simpa using (boundary_prepare left right (0 : Fin 4)).mp boundary)
    · rw [one]
      exact fun boundary => (by simpa using (boundary_prepare left right (1 : Fin 4)).mp boundary)
  have safe (time : ℕ) (before : time < 3 * value + 4) :
      program.haltInt ((program.nextInt^[time]) (initial value)) = false := by
    by_cases zero : time = 0
    · subst time
      simp [initial, Program.haltInt, Program.indexInt, program]
    · obtain ⟨left, right, zero | one⟩ := interior value time (by omega) before
      · rw [zero]
        simp [Program.haltInt, Program.indexInt, program]
      · rw [one]
        simp [Program.haltInt, Program.indexInt, program]
  have reaches : ∀ time ≤ 3 * value + 4,
      StateTransition.Reaches program.step (point value)
        (Labels.prepare ((program.nextInt^[time]) (initial value))) := by
    intro time
    induction time with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ time previous =>
      intro within
      apply (previous (by omega)).trans
      apply Relation.ReflTransGen.single
      simp [Program.step_prepareInt, Program.stepInt, safe time (by omega), Function.iterate_succ_apply']
  refine ⟨⟨3 * value + 4, by omega, final, marked value, marked (2 * value), unmarked⟩, final, ?_⟩
  simpa only [endpoint, point] using reaches (3 * value + 4) le_rfl

private theorem event_labels (left right control : ℤ) :
    event program (observe ((left, right), control)) = decide (left = 1 ∨ right = 1) := by
  simp only [event, observe, probe_lines.1, probe_lines.2, Finset.mem_singleton]

private theorem next_event (source target : Labels) (count : ℕ) (positive : 0 < count)
    (arrived : ((program.nextInt^[count]) source) = target)
    (safe : ∀ time < count, program.haltInt ((program.nextInt^[time]) source) = false)
    (clear : ∀ time, 0 < time → time < count →
      event program (observe ((program.nextInt^[time]) source)) = false)
    (hit : event program (observe target) = true) :
    nextEvent program (observe source) = some (count, observe target) := by
  have roots : Function.Semiconj observe program.nextInt (next program) := observe_next program
  cases found : nextEvent program (observe source) with
  | none =>
    have absent := (nextEvent_none_clear program (observe source) found).2 count positive
    rw [← roots.iterate_right count source, arrived] at absent
    exact False.elim (Bool.noConfusion (absent.2.symm.trans hit))
  | some result =>
    have running : stop program (observe source) = false := safe 0 positive
    have mapped : (firstFar program (next program (observe source))).map
        (fun time => (time + 1, ((farNext program)^[time]) (next program (observe source)))) = some result := by
      simpa [nextEvent, running] using found
    obtain ⟨offset, _, same⟩ := Option.map_eq_some_iff.mp mapped
    have stamp := congrArg Prod.fst same
    have result_positive : 0 < result.1 := by change offset + 1 = result.1 at stamp; omega
    have sound := nextEvent_sound program (observe source) found
    have not_earlier : ¬ result.1 < count := by
      intro earlier
      have stop_clear : stop program result.2 = false := by
        rw [sound.1, ← roots.iterate_right result.1 source]
        exact safe result.1 earlier
      have event_clear : event program result.2 = false := by
        rw [sound.1, ← roots.iterate_right result.1 source]
        exact clear result.1 result_positive earlier
      rcases sound.2.1 with stopped | probed
      · exact Bool.noConfusion (stop_clear.symm.trans stopped)
      · exact Bool.noConfusion (event_clear.symm.trans probed)
    have not_later : ¬ count < result.1 := by
      intro later
      have absent := (sound.2.2 count positive later).2
      rw [← roots.iterate_right count source, arrived] at absent
      exact Bool.noConfusion (absent.symm.trans hit)
    have count_eq : result.1 = count := by omega
    have target_eq : result.2 = observe target := by
      rw [sound.1, count_eq, ← roots.iterate_right count source, arrived]
    simp only [show result = (count, observe target) from Prod.ext count_eq target_eq]

private theorem event_first (value : ℕ) :
    nextEvent program (((1, (value : ℤ) + 1), 0) : State 4) =
      some (2, (((1, (value : ℤ) + 2), 1) : State 4)) := by
  let source : Labels := ((1, (value : ℤ) + 1), 0)
  have first : program.nextInt source = ((0, (value : ℤ) + 3), 1) := by
    dsimp only [source]
    rw [next0]
    simp
    omega
  have arrived : ((program.nextInt^[2]) source) = ((1, (value : ℤ) + 2), 1) := by
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      first, next1, ite_eq_right (by omega)]
    congr 2; omega
  have actual := next_event source ((1, (value : ℤ) + 2), 1) 2 (by omega) arrived
    (by
      intro time before
      rcases (show time = 0 ∨ time = 1 by omega) with rfl | rfl
      · simp [source, Program.haltInt, Program.indexInt, program]
      · rw [Function.iterate_one, first]
        simp [Program.haltInt, Program.indexInt, program])
    (by
      intro time positive before
      have only : time = 1 := by omega
      subst time
      rw [Function.iterate_one, first, event_labels]
      simp
      omega)
    (by rw [event_labels]; simp)
  simpa [observe, Program.indexInt, source] using actual

private theorem event_second (value : ℕ) :
    nextEvent program (((1, (value : ℤ) + 2), 1) : State 4) =
      some (value + 1, ((((value : ℤ) + 2, 1), 1) : State 4)) := by
  let source : Labels := ((1, (value : ℤ) + 2), 1)
  have phase (time : ℕ) (before : time ≤ value + 1) :
      ((program.nextInt^[time]) source) = ((1 + (time : ℤ), (value : ℤ) + 2 - time), 1) := by
    have data : (value : ℤ) + 2 = ((value + 1 : ℕ) : ℤ) + 1 := by omega
    dsimp only [source]
    rw [data, right_prefix (value + 1) time 1 before]
  have arrived : ((program.nextInt^[value + 1]) source) = (((value : ℤ) + 2, 1), 1) := by
    rw [phase (value + 1) le_rfl]
    congr 2 <;> omega
  have actual := next_event source (((value : ℤ) + 2, 1), 1) (value + 1) (by omega) arrived
    (by intro time before; rw [phase time (by omega)]; simp [Program.haltInt, Program.indexInt, program])
    (by intro time positive before; rw [phase time (by omega), event_labels]
        simp only [decide_eq_false_iff_not, not_or]; constructor <;> omega)
    (by rw [event_labels]; simp)
  simpa [observe, Program.indexInt, source] using actual

private theorem event_third (value : ℕ) :
    nextEvent program ((((value : ℤ) + 2, 1), 1) : State 4) =
      some (value + 3, (((1, 2 * ((value : ℤ) + 1)), 0) : State 4)) := by
  let source : Labels := (((value : ℤ) + 2, 1), 1)
  have first : program.nextInt source = (((value : ℤ) + 3, 0), 2) := by
    dsimp only [source]
    rw [next1]
    simp
    omega
  have second : ((program.nextInt^[2]) source) = (((value : ℤ) + 2, 0), 0) := by
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      first, next2, ite_eq_right (by omega)]
    congr 2; omega
  have phase (time : ℕ) (after : 2 ≤ time) (before : time ≤ value + 3) :
      ((program.nextInt^[time]) source) =
        (((value : ℤ) + 2 - (time - 2 : ℕ), 2 * ((time - 2 : ℕ) : ℤ)), 0) := by
    have stamp : time = (time - 2) + 2 := by omega
    rw [stamp, Function.iterate_add_apply, second]
    have data : (value : ℤ) + 2 = ((value + 1 : ℕ) : ℤ) + 1 := by omega
    rw [data, left_prefix (value + 1) (time - 2) 0 (by omega)]
    simp only [zero_add, Nat.add_sub_cancel]
  have arrived : ((program.nextInt^[value + 3]) source) = ((1, 2 * ((value : ℤ) + 1)), 0) := by
    rw [phase (value + 3) (by omega) le_rfl]
    congr 2; omega
  have actual := next_event source ((1, 2 * ((value : ℤ) + 1)), 0) (value + 3) (by omega) arrived
    (by intro time before
        by_cases zero : time = 0
        · subst time; simp [source, Program.haltInt, Program.indexInt, program]
        · by_cases one : time = 1
          · subst time; rw [Function.iterate_one, first]; simp [Program.haltInt, Program.indexInt, program]
          · rw [phase time (by omega) (by omega)]; simp [Program.haltInt, Program.indexInt, program])
    (by intro time positive before
        by_cases one : time = 1
        · subst time; rw [Function.iterate_one, first, event_labels]; simp; omega
        · rw [phase time (by omega) (by omega), event_labels]
          simp only [decide_eq_false_iff_not, not_or]; constructor <;> omega)
    (by rw [event_labels]; simp)
  simpa [observe, Program.indexInt, source] using actual

/-- The actual probe-event section has a composable expanding three-edge return cycle. -/
theorem expanding_event_cycle (value : ℕ) :
    nextEvent program (((1, (value : ℤ) + 1), 0) : State 4) =
        some (2, (((1, (value : ℤ) + 2), 1) : State 4)) ∧
      nextEvent program (((1, (value : ℤ) + 2), 1) : State 4) =
        some (value + 1, ((((value : ℤ) + 2, 1), 1) : State 4)) ∧
      nextEvent program ((((value : ℤ) + 2, 1), 1) : State 4) =
        some (value + 3, (((1, 2 * ((value : ℤ) + 1)), 0) : State 4)) :=
  ⟨event_first value, event_second value, event_third value⟩

/-- Each existing memory coordinate can change the halting outcome at the same control root. -/
theorem both_memories_matter :
    (program.eval (Labels.prepare (((1, -1), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((2, -1), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((1, 0), 0) : Labels))).Dom := by
  simp only [← halts_correct]
  decide

end Monodromy.Research.ExpansionCounterexample


/-! A native expanding cycle with arbitrarily long finite realizations but no infinite lap.
The valuation mechanism is classical; the point is its exact original path-word realization. -/
namespace Monodromy.Research.GuardedCycle
open CoupledContinuation Returns

def program : Program 2 where
  table := fun root => if root = 0 then
    [(.zeroLeft, false), (.left, true), (.right, false), (.right, false)]
    else [(.zeroRight, false), (.left, false), (.left, false),
      (.right, true), (.right, true), (.right, true)]
  stop := fun _ => false

/-- Both axes are exactly the original words' net probe section. -/
theorem event_axes : leftEvents program = {0} ∧ rightEvents program = {0} := by decide

private theorem vertical_start (free : ℤ) :
    next program ((0, free), 0) = ((-1, free + 2), 1) := by
  simp [next, observe, program, Word.evalInt, Gate.evalInt, Program.indexInt]
  omega

private theorem horizontal_start (free : ℤ) :
    next program ((free, 0), 1) = ((free + 2, -3), 0) := by
  simp [next, observe, program, Word.evalInt, Gate.evalInt, Program.indexInt]
  omega

private theorem far_zero (x y : ℤ) : farNext program ((x, y), 0) = ((x - 1, y + 2), 0) := by
  have jump : displacement program (0 : Fin 2) = (-1, 2) := by decide
  have turn : farTurn program (0 : Fin 2) = 0 := by decide
  simp [farNext, jump, turn, sub_eq_add_neg]

private theorem far_one (x y : ℤ) : farNext program ((x, y), 1) = ((x + 2, y - 3), 1) := by
  have jump : displacement program (1 : Fin 2) = (2, -3) := by decide
  have turn : farTurn program (1 : Fin 2) = 1 := by decide
  simp [farNext, jump, turn, sub_eq_add_neg]

private theorem far_orbit_zero (x y : ℤ) (count : ℕ) :
    ((farNext program)^[count]) ((x, y), 0) =
      ((x - count, y + 2 * count), 0) := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [Function.iterate_succ_apply', previous, far_zero]
    push_cast
    congr 2 <;> ring

private theorem far_orbit_one (x y : ℤ) (count : ℕ) :
    ((farNext program)^[count]) ((x, y), 1) =
      ((x + 2 * count, y - 3 * count), 1) := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [Function.iterate_succ_apply', previous, far_one]
    push_cast
    congr 2 <;> ring

private theorem event_of_far_first (source : State 2) (count : ℕ) (target : State 2)
    (endpoint : ((farNext program)^[count]) (next program source) = target)
    (hit : event program target = true)
    (clear : ∀ earlier < count,
      event program (((farNext program)^[earlier]) (next program source)) = false) :
    nextEvent program source = some (count + 1, target) := by
  have chosen : firstFar program (next program source) = some count := by
    apply (firstCandidate?_some_iff
      (fun rounds => ((farNext program)^[rounds]) (next program source)) program.stop
      (leftEvents program) (rightEvents program)
      (lasso program (next program source)).1 (lasso program (next program source)).2
      (lasso_spec program (next program source)).2.1
      (cycleDrift program (next program source)) (far_decomposition program (next program source)) count).mpr
    constructor
    · rw [endpoint]
      exact Or.inr (of_decide_eq_true hit)
    · intro earlier visited
      by_contra after
      have absent := (event_false_iff program _).mp (clear earlier (by omega))
      rcases visited with halted | left | right
      · simp [program] at halted
      · exact absent.1 left
      · exact absent.2 right
  have running : stop program source = false := rfl
  simp only [nextEvent, running, Bool.false_eq_true, ite_false, chosen, Option.map_some, endpoint]

def V (n : ℕ) : State 2 := ((0, 3 * (n : ℤ) - 2), 0)
def H (n : ℕ) : State 2 := ((2 * (n : ℤ) - 1, 0), 1)

/-- The first edge has gain 2/3 and an infinite integer divisibility domain. -/
theorem vertical_return (n : ℕ) : nextEvent program (V n) = some (n + 1, H n) := by
  apply event_of_far_first
  · rw [V, vertical_start, far_orbit_one]
    simp [H, sub_eq_add_neg, add_comm]
  · simp [H, event, event_axes.2]
  · intro earlier before
    rw [V, vertical_start, far_orbit_one]
    have x : (-1 : ℤ) + 2 * earlier ≠ 0 := by omega
    have y : 3 * (n : ℤ) - 3 * earlier ≠ 0 := by omega
    simp [event, event_axes.1, event_axes.2, x, y]

/-- The second edge has gain 2; its returned root is the first edge's source root. -/
theorem horizontal_return (n : ℕ) :
    nextEvent program (H n) = some (2 * n + 2, (((0, 4 * (n : ℤ) - 1), 0) : State 2)) := by
  have result := event_of_far_first (H n) (2 * n + 1) ((0, 4 * (n : ℤ) - 1), 0)
  have endpoint : ((farNext program)^[2 * n + 1]) (next program (H n)) =
      ((0, 4 * (n : ℤ) - 1), 0) := by
    rw [H, horizontal_start, far_orbit_zero]
    push_cast
    congr 2 <;> ring
  have hit : event program (((0, 4 * (n : ℤ) - 1), 0) : State 2) = true := by
    simp [event, event_axes.1]
  have clear (earlier : ℕ) (before : earlier < 2 * n + 1) :
      event program (((farNext program)^[earlier]) (next program (H n))) = false := by
    rw [H, horizontal_start, far_orbit_zero]
    have x : 2 * (n : ℤ) - 1 + 2 - earlier ≠ 0 := by omega
    have y : (-3 : ℤ) + 2 * earlier ≠ 0 := by omega
    simp [event, event_axes.1, event_axes.2, x, y]
  simpa [Nat.add_assoc] using result endpoint hit clear

/-- Both opposite-family edge domains are infinite in this one native program. -/
theorem both_edges_infinite :
    (Carrier.crossInputs program true 0 0).Infinite ∧
      (Carrier.crossInputs program false 0 1).Infinite := by
  constructor <;> apply Carrier.activeCrossing_infinite <;> decide

/-- Each zero probe actually changes subsequent native path selection. -/
theorem both_probes_select :
    (next program (((0, 1), 0) : State 2)).2 ≠ (next program (((1, 1), 0) : State 2)).2 ∧
      (next program (((1, 0), 1) : State 2)).2 ≠ (next program (((1, 1), 1) : State 2)).2 := by decide

/-- One lap consists of these two actual next-event returns in the same program. -/
def Lap (n m : ℕ) : Prop := ∃ first second,
  nextEvent program (V n) = some (first, H n) ∧
  nextEvent program (H n) = some (second, V m)

/-- The integer domain is part of the composed operation, alongside its gain 4/3. -/
theorem lap_iff (n m : ℕ) : Lap n m ↔ 3 * m = 4 * n + 1 := by
  constructor
  · rintro ⟨first, second, _, found⟩
    rw [horizontal_return] at found
    have same := congrArg (fun pair : ℕ × State 2 => pair.2.1.2) (Option.some.inj found)
    dsimp only [V] at same
    omega
  · intro equation
    have endpoint : (((0, 4 * (n : ℤ) - 1), 0) : State 2) = V m := by
      have integerEquation : 3 * (m : ℤ) = 4 * n + 1 := by exact_mod_cast equation
      simp only [V, Prod.mk.injEq, true_and, and_true]
      omega
    exact ⟨n + 1, 2 * n + 2, vertical_return n, by rw [horizontal_return, endpoint]⟩

/-- Infinitely many inputs execute the full expanding lap. -/
theorem laps_infinite : {n : ℕ | ∃ m, Lap n m}.Infinite := by
  have injective : Function.Injective (fun n : ℕ => 3 * n + 2) := by
    intro first second same
    change 3 * first + 2 = 3 * second + 2 at same
    omega
  apply (Set.infinite_range_of_injective injective).mono
  rintro n ⟨k, rfl⟩
  exact ⟨4 * k + 3, (lap_iff _ _).mpr (by dsimp only; omega)⟩

/-- Every prescribed finite number of laps is achievable, despite the absence of an infinite chain. -/
theorem arbitrarily_long_laps (count : ℕ) :
    ∃ trajectory : ℕ → ℕ, ∀ time < count, Lap (trajectory time) (trajectory (time + 1)) := by
  refine ⟨fun time => 4 ^ time * 3 ^ (count - time) - 1, ?_⟩
  intro time before
  apply (lap_iff _ _).mpr
  have positive : 0 < 4 ^ time * 3 ^ (count - time) := by positivity
  have nextPositive : 0 < 4 ^ (time + 1) * 3 ^ (count - (time + 1)) := by positivity
  have exponent : count - time = (count - (time + 1)) + 1 := by omega
  have identity : 3 * (4 ^ (time + 1) * 3 ^ (count - (time + 1))) =
      4 * (4 ^ time * 3 ^ (count - time)) := by
    rw [exponent, Nat.pow_succ, Nat.pow_succ]
    ring
  dsimp only
  omega

/-- Every lap consumes exactly one factor of 3 in the translated integer input. -/
theorem lap_fuel (n m : ℕ) (step : Lap n m) :
    padicValNat 3 (m + 1) + 1 = padicValNat 3 (n + 1) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have equation := (lap_iff n m).mp step
  have translated : 3 * (m + 1) = 4 * (n + 1) := by omega
  have fuel := congrArg (padicValNat 3) translated
  rw [padicValNat.mul (by omega) (by omega), padicValNat.mul (by omega) (by omega)] at fuel
  have three : padicValNat 3 3 = 1 := padicValNat.self (by decide)
  have four : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  omega

/-- Every finite chain has an explicit input-dependent lap budget. -/
theorem lap_prefix_bound (trajectory : ℕ → ℕ) (count : ℕ)
    (steps : ∀ time < count, Lap (trajectory time) (trajectory (time + 1))) :
    count ≤ padicValNat 3 (trajectory 0 + 1) := by
  have budget (time : ℕ) (within : time ≤ count) :
      padicValNat 3 (trajectory time + 1) + time = padicValNat 3 (trajectory 0 + 1) := by
    induction time with
    | zero => rfl
    | succ time previous =>
      have old := previous (by omega)
      have decrease := lap_fuel _ _ (steps time (by omega))
      omega
  have total := budget count le_rfl
  omega

/-- No input can repeat this expanding native cycle indefinitely. -/
theorem no_infinite_laps (trajectory : ℕ → ℕ)
    (steps : ∀ time, Lap (trajectory time) (trajectory (time + 1))) : False := by
  have impossible := lap_prefix_bound trajectory (padicValNat 3 (trajectory 0 + 1) + 1)
    (fun time _ => steps time)
  omega

end Monodromy.Research.GuardedCycle


namespace Monodromy.Research.ExpandingHolonomy
open CoupledContinuation Returns

/-- The same coupled covering and gates, with static right-word lengths in both rows. -/
def windingFamily (windings backwindings : ℕ) : Program 4 where
  table := fun root => match root.val with
    | 0 => [(.left, true)] ++ List.replicate windings (.right, false) ++ [(.zeroLeft, false)]
    | 1 => List.replicate backwindings (.right, true) ++ [(.left, false), (.zeroRight, false)]
    | _ => IndependentCycles.program.table root
  stop := IndependentCycles.program.stop

/-- Three inverse windings retain the previously verified family. -/
def family (windings : ℕ) : Program 4 := windingFamily windings 3

/-- The original family is the three-inverse-winding specialization. -/
theorem windingFamily_three (windings : ℕ) : windingFamily windings 3 = family windings := rfl

/-- The generalized factory preserves every word of the original one-parameter family. -/
theorem family_table (windings : ℕ) (root : Fin 4) :
    (family windings).table root =
      if root = 0 then
        [(.left, true)] ++ List.replicate windings (.right, false) ++ [(.zeroLeft, false)]
      else IndependentCycles.program.table root := by
  fin_cases root <;> rfl

/-- Four right windings in the original first word. -/
def program : Program 4 := family 4

private theorem right_windings (count : ℕ) (backward : Bool) (tail : Word) (labels : Labels) :
    Word.evalInt (List.replicate count (.right, backward) ++ tail) labels =
      Word.evalInt tail ((labels.1.1, labels.1.2 + (if backward then -1 else 1) * (count : ℤ)), labels.2) := by
  induction count generalizing labels with
  | zero => simp
  | succ count previous =>
    rw [List.replicate_succ, List.cons_append, Word.evalInt, previous]
    congr 1
    rcases labels with ⟨⟨x, y⟩, upper⟩
    cases backward <;> simp [Gate.evalInt] <;> ring

/-- Three enabled original words end at the complete stopped branch, without resetting its upper label. -/
theorem halting_result :
    program.eval (Labels.prepare (((1, -1), 0) : Labels)) =
      Part.some (Labels.prepare (((0, 0), 3) : Labels)) := by
  have safe : ∀ earlier < 3,
      stop program (((next program)^[earlier]) (observe (((1, -1), 0) : Labels))) = false := by
    intro earlier before
    interval_cases earlier <;> decide
  have endpoint : ((program.nextInt)^[3]) (((1, -1), 0) : Labels) = ((0, 0), 3) := by decide
  have reaches := native_reaches_of_safe program (((1, -1), 0) : Labels) 3 safe
  rw [endpoint] at reaches
  apply Part.eq_some_iff.mpr
  apply StateTransition.mem_eval.mpr
  refine ⟨reaches, ?_⟩
  rw [Program.step_prepareInt]
  have terminal : program.stepInt (((0, 0), 3) : Labels) = none := by decide
  rw [terminal]
  rfl

private theorem diverges_after_prefix (initial final : Labels) (length : ℕ)
    (safe : ∀ earlier < length,
      stop program (((next program)^[earlier]) (observe initial)) = false)
    (endpoint : ((program.nextInt)^[length]) initial = final)
    (absent : nextEvent program (observe final) = none) :
    ¬ (program.eval (Labels.prepare initial)).Dom := by
  have reaches := native_reaches_of_safe program initial length safe
  rw [endpoint] at reaches
  have same : program.eval (Labels.prepare initial) = program.eval (Labels.prepare final) :=
    StateTransition.reaches_eval reaches
  rw [same]
  exact nextEvent_none_diverges program final absent

/-- Changing the right memory reaches an event-free divergent tail after two real words. -/
theorem right_escape : ¬ (program.eval (Labels.prepare (((1, 0), 0) : Labels))).Dom := by
  apply diverges_after_prefix (((1, 0), 0) : Labels) (((1, 1), 1) : Labels) 2
  · intro earlier before
    interval_cases earlier <;> decide
  · decide
  · decide

/-- Changing the left memory reaches a different divergent tail after one real word. -/
theorem left_escape : ¬ (program.eval (Labels.prepare (((0, -1), 0) : Labels))).Dom := by
  apply diverges_after_prefix (((0, -1), 0) : Labels) (((-1, 3), 0) : Labels) 1
  · intro earlier before
    interval_cases earlier
    decide
  · decide
  · decide

/-- Both lower branches affect the original native computation's actual halting behavior. -/
theorem both_memories_affect_halting :
    (program.eval (Labels.prepare (((1, -1), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((1, 0), 0) : Labels))).Dom ∧
      ¬ (program.eval (Labels.prepare (((0, -1), 0) : Labels))).Dom := by
  refine ⟨?_, right_escape, left_escape⟩
  rw [halting_result]
  trivial

/-- An affine deck character on each existing root chart; it is not a machine coordinate. -/
def character (state : State 4) : ℤ :=
  match state.2.val with
  | 0 => 12 * state.1.1 + 3 * state.1.2 - 36
  | 1 => 12 * state.1.1 + 4 * state.1.2 - 48
  | 2 => 12 * state.1.1 + 3 * state.1.2 - 48
  | _ => 0

/-- The original first-row conditional winding changes the character's scale. -/
def scales (state : State 4) : Prop := state.2 = 0 ∧ state.1.1 = 1

instance (state : State 4) : Decidable (scales state) :=
  inferInstanceAs (Decidable (state.2 = 0 ∧ state.1.1 = 1))

/-- Affine characters on the existing root charts; these are proof observables. -/
def familyCharacter (windings : ℕ) (state : State 4) : ℤ :=
  match state.2.val with
  | 0 => 3 * (windings : ℤ) * state.1.1 + 3 * state.1.2
  | 1 => 3 * (windings : ℤ) * state.1.1 + windings * state.1.2 - 3 * windings
  | 2 => 3 * (windings : ℤ) * state.1.1 + 3 * state.1.2 - 3 * windings
  | _ => 0

/-- Original word transport induces one affine law, including its translation case. -/
theorem family_character_step (windings : ℕ) (state : State 4)
    (runningTarget : stop (family windings) (next (family windings) state) = false) :
    if scales state then
      3 * familyCharacter windings (next (family windings) state) =
        (windings : ℤ) * familyCharacter windings state - 9 * windings
    else familyCharacter windings (next (family windings) state) = familyCharacter windings state := by
  rcases state with ⟨⟨x, y⟩, root⟩
  fin_cases root
  · by_cases zero : x = 1
    all_goals simp [scales, familyCharacter, next, observe, family, windingFamily, IndependentCycles.program,
      Word.evalInt, right_windings, Gate.evalInt, Program.indexInt, zero,
      show x + -1 = 0 ↔ x = 1 by omega]; ring
  · by_cases zero : y = 3
    all_goals simp [scales, familyCharacter, next, observe, family, windingFamily, IndependentCycles.program,
      Word.evalInt, Gate.evalInt, Program.indexInt, zero,
      show y + -1 + -1 + -1 = 0 ↔ y = 3 by omega]; ring
  · by_cases zero : x = 1
    · simp [stop, next, observe, family, windingFamily, IndependentCycles.program, Word.evalInt,
        Gate.evalInt, Program.indexInt, zero] at runningTarget
    · simp [scales, familyCharacter, next, observe, family, windingFamily, IndependentCycles.program,
        Word.evalInt, Gate.evalInt, Program.indexInt, zero,
        show x + -1 = 0 ↔ x = 1 by omega]
      ring
  · simp [stop, next, observe, family, windingFamily, IndependentCycles.program,
      Word.evalInt, Program.indexInt] at runningTarget

/-- The fixed center of the induced affine map away from three windings. -/
def commonCenter (windings : ℕ) : ℚ := 9 * (windings : ℚ) / ((windings : ℚ) - 3)

/-- Conditional transport is a centered multiplication or, at three windings, a translation. -/
theorem family_normal_form (windings : ℕ) (state : State 4)
    (runningTarget : stop (family windings) (next (family windings) state) = false)
    (branch : scales state) :
    if windings = 3 then
      (familyCharacter windings (next (family windings) state) : ℚ) =
        (familyCharacter windings state : ℚ) - 9
    else
      (familyCharacter windings (next (family windings) state) : ℚ) - commonCenter windings =
        ((windings : ℚ) / 3) * ((familyCharacter windings state : ℚ) - commonCenter windings) := by
  have transfer := family_character_step windings state runningTarget
  rw [ite_eq_left branch] at transfer
  have rational :
      3 * (familyCharacter windings (next (family windings) state) : ℚ) =
        (windings : ℚ) * (familyCharacter windings state : ℚ) - 9 * windings := by
    exact_mod_cast transfer
  by_cases resonance : windings = 3
  · simp only [ite_eq_left resonance]
    subst windings
    norm_num at rational ⊢
    linarith
  · simp only [ite_eq_right resonance]
    have denominator : (windings : ℚ) - 3 ≠ 0 := by
      intro zero
      have same : (windings : ℚ) = 3 := sub_eq_zero.mp zero
      exact resonance (by exact_mod_cast same)
    dsimp only [commonCenter]
    field_simp [denominator]
    linear_combination ((windings : ℚ) - 3) * rational

/-- Actual path-word transport either preserves this character or scales it by 4/3.
The stopping endpoint is excluded, rather than continued through an added rule. -/
theorem character_step (state : State 4) (runningTarget : stop program (next program state) = false) :
    if scales state then 3 * character (next program state) = 4 * character state
    else character (next program state) = character state := by
  rcases state with ⟨⟨x, y⟩, root⟩
  fin_cases root
  · by_cases zero : x = 1
    all_goals simp [scales, character, next, observe, program, family, windingFamily, IndependentCycles.program,
      Word.evalInt, Gate.evalInt, Program.indexInt, zero,
      show x + -1 = 0 ↔ x = 1 by omega]; ring
  · by_cases zero : y = 3
    all_goals simp [scales, character, next, observe, program, family, windingFamily, IndependentCycles.program,
      Word.evalInt, Gate.evalInt, Program.indexInt, zero,
      show y + -1 + -1 + -1 = 0 ↔ y = 3 by omega]; ring
  · by_cases zero : x = 1
    · simp [stop, next, observe, program, family, windingFamily, IndependentCycles.program, Word.evalInt,
        Gate.evalInt, Program.indexInt, zero] at runningTarget
    · simp [scales, character, next, observe, program, family, windingFamily, IndependentCycles.program,
        Word.evalInt, Gate.evalInt, Program.indexInt, zero,
        show x + -1 = 0 ↔ x = 1 by omega]
      ring
  · simp [stop, next, observe, program, family, windingFamily, IndependentCycles.program,
      Word.evalInt, Program.indexInt] at runningTarget


private theorem character_probe_lines : leftEvents program = {1} ∧ rightEvents program = {3} := by decide

/-- An event-free stretch of the actual word dynamics cannot change this character.
The last root is required to remain live, as in the one-word transport theorem. -/
private theorem character_far_excursion (state : State 4) (rounds : ℕ)
    (quiet : ∀ earlier < rounds,
      stop program (((farNext program)^[earlier]) state) = false ∧
        event program (((farNext program)^[earlier]) state) = false)
    (runningEnd : stop program (((farNext program)^[rounds]) state) = false) :
    character (((farNext program)^[rounds]) state) = character state := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
    have clear := quiet rounds (Nat.lt_succ_self _)
    have actual := next_eq_far program (((farNext program)^[rounds]) state) clear.1 clear.2
    have live : stop program (next program (((farNext program)^[rounds]) state)) = false := by
      rw [actual]
      simpa only [Function.iterate_succ_apply'] using runningEnd
    have noScale : ¬ scales (((farNext program)^[rounds]) state) := by
      rintro ⟨_, onAxis⟩
      have absent := ((event_false_iff program _).mp clear.2).1
      exact absent (by rw [character_probe_lines.1, onAxis]; simp)
    have one := character_step (((farNext program)^[rounds]) state) live
    rw [ite_eq_right noScale, actual] at one
    have earlierCharacter := previous (fun earlier before => quiet earlier (by omega)) clear.1
    simpa only [Function.iterate_succ_apply'] using one.trans earlierCharacter

/-- Actual first-event transport has a single multiplicative character change.
Only the initial selected word can perform the scale-changing zero test. -/
theorem character_first_return (source target : State 4) (time : ℕ)
    (found : nextEvent program source = some (time, target))
    (runningTarget : stop program target = false) :
    if scales source then 3 * character target = 4 * character source
    else character target = character source := by
  by_cases stopped : stop program source = true
  · have immediate : nextEvent program source = some (0, source) := by simp [nextEvent, stopped]
    rw [immediate] at found
    have same : source = target := congrArg Prod.snd (Option.some.inj found)
    have halted : stop program target = true := same ▸ stopped
    exact False.elim (Bool.noConfusion (runningTarget.symm.trans halted))
  · have running : stop program source = false := Bool.eq_false_iff.mpr stopped
    have mapped : (firstFar program (next program source)).map
        (fun rounds => (rounds + 1, ((farNext program)^[rounds]) (next program source))) =
          some (time, target) := by
      simpa only [nextEvent, running, Bool.false_eq_true, ite_false] using found
    obtain ⟨rounds, chosen, pair⟩ := Option.map_eq_some_iff.mp mapped
    have endpoint : target = ((farNext program)^[rounds]) (next program source) :=
      (congrArg Prod.snd pair).symm
    have quiet := (firstFar_first program (next program source) chosen).2
    have runningEnd : stop program (((farNext program)^[rounds]) (next program source)) = false := by
      rw [← endpoint]
      exact runningTarget
    have firstLive : stop program (next program source) = false := by
      by_cases zero : rounds = 0
      · subst rounds
        exact runningEnd
      · exact (quiet 0 (Nat.pos_of_ne_zero zero)).1
    have preserved := character_far_excursion (next program source) rounds quiet runningEnd
    have transport : character target = character (next program source) := by
      rw [endpoint]
      exact preserved
    have initial := character_step source firstLive
    rw [← transport] at initial
    exact initial



/-- Six computable candidates cover each nonstopping character fiber on the two probe lines.
Integer division may produce extra points; no exactness assumption is hidden in the list. -/
def fiberCandidates (windings : ℕ) (value : ℤ) : Finset (State 4) :=
  {((1, (value - 3 * windings) / 3), 0),
    ((1, value / windings), 1),
    ((1, value / 3), 2),
    (((value - 9) / (3 * (windings : ℤ)), 3), 0),
    ((value / (3 * (windings : ℤ)), 3), 1),
    (((value + 3 * windings - 9) / (3 * (windings : ℤ)), 3), 2)}

/-- Every genuine fiber point belongs to the explicit candidate set. -/
theorem family_fiber_mem (windings : ℕ) (positive : 0 < windings) (value : ℤ)
    (state : State 4) (running : stop (family windings) state = false)
    (onProbe : state.1.1 = 1 ∨ state.1.2 = 3)
    (characterValue : familyCharacter windings state = value) :
    state ∈ fiberCandidates windings value := by
  have nonzero : (windings : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt positive)
  have triple : 3 * (windings : ℤ) ≠ 0 := mul_ne_zero (by decide) nonzero
  rcases state with ⟨⟨x, y⟩, root⟩
  change x = 1 ∨ y = 3 at onProbe
  fin_cases root
  · rcases onProbe with vertical | horizontal
    · subst x
      simp only [familyCharacter] at characterValue
      have solved : (value - 3 * windings) / 3 = y :=
        Int.ediv_eq_of_eq_mul_left (by decide) (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
    · subst y
      simp only [familyCharacter] at characterValue
      have solved : (value - 9) / (3 * (windings : ℤ)) = x :=
        Int.ediv_eq_of_eq_mul_left triple (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
  · rcases onProbe with vertical | horizontal
    · subst x
      simp only [familyCharacter] at characterValue
      have solved : value / (windings : ℤ) = y :=
        Int.ediv_eq_of_eq_mul_left nonzero (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
    · subst y
      simp only [familyCharacter] at characterValue
      have solved : value / (3 * (windings : ℤ)) = x :=
        Int.ediv_eq_of_eq_mul_left triple (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
  · rcases onProbe with vertical | horizontal
    · subst x
      simp only [familyCharacter] at characterValue
      have solved : value / 3 = y :=
        Int.ediv_eq_of_eq_mul_left (by decide) (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
    · subst y
      simp only [familyCharacter] at characterValue
      have solved : (value + 3 * windings - 9) / (3 * (windings : ℤ)) = x :=
        Int.ediv_eq_of_eq_mul_left triple (by linear_combination -characterValue)
      simp [fiberCandidates, solved]
  · simp [stop, family, windingFamily, IndependentCycles.program] at running

/-- Finiteness follows from the executable cover, without adding a finite-state assumption. -/
theorem family_fiber_finite (windings : ℕ) (positive : 0 < windings) (value : ℤ) :
    {state : State 4 | stop (family windings) state = false ∧
      (state.1.1 = 1 ∨ state.1.2 = 3) ∧ familyCharacter windings state = value}.Finite := by
  apply (fiberCandidates windings value).finite_toSet.subset
  rintro state ⟨running, onProbe, characterValue⟩
  exact family_fiber_mem windings positive value state running onProbe characterValue

/-- On a running root, the centered character is the four-winding character minus 36. -/
theorem character_eq_family_live (state : State 4) (running : stop program state = false) :
    character state = familyCharacter 4 state - 36 := by
  rcases state with ⟨⟨x, y⟩, root⟩
  fin_cases root
  all_goals simp [stop, program, family, windingFamily, IndependentCycles.program, character, familyCharacter] at running ⊢
  all_goals ring

/-- The original event predicate and centered character have an executable finite fiber cover. -/
theorem character_fiber_mem (value : ℤ) (state : State 4)
    (running : stop program state = false) (onEvent : event program state = true)
    (characterValue : character state = value) :
    state ∈ fiberCandidates 4 (value + 36) := by
  apply family_fiber_mem 4 (by decide) (value + 36) state running
  · have probed := of_decide_eq_true onEvent
    simpa only [character_probe_lines.1, character_probe_lines.2, Finset.mem_singleton] using probed
  · have centered := character_eq_family_live state running
    omega


private theorem nextZero (windings backwindings : ℕ) (x y : ℤ) :
    (windingFamily windings backwindings).nextInt ((x, y), 0) =
      ((x - 1, y + windings), if x = 1 then 1 else 0) := by
  by_cases zero : x = 1
  all_goals simp [Program.nextInt, Program.indexInt, windingFamily, Word.evalInt, right_windings,
    Gate.evalInt, zero, show x + -1 = 0 ↔ x = 1 by omega]
  all_goals omega

private theorem nextOne (windings backwindings : ℕ) (x y : ℤ) :
    (windingFamily windings backwindings).nextInt ((x, y), 1) =
      ((x + 1, y - backwindings), if y = backwindings then 2 else 1) := by
  by_cases zero : y = backwindings
  all_goals simp [Program.nextInt, Program.indexInt, windingFamily, Word.evalInt, right_windings,
    Gate.evalInt, zero]
  all_goals omega

private theorem nextTwo (windings backwindings : ℕ) (x y : ℤ) :
    (windingFamily windings backwindings).nextInt ((x, y), 2) =
      ((x - 1, y), if x = 1 then 3 else 0) := by
  by_cases zero : x = 1
  all_goals simp [Program.nextInt, Program.indexInt, windingFamily, IndependentCycles.program,
    Word.evalInt, Gate.evalInt, zero, show x + -1 = 0 ↔ x = 1 by omega]
  all_goals omega

private def windingTrace (windings backwindings n time : ℕ) : Labels :=
  if time = 0 then ((1, (backwindings : ℤ) * n - windings + backwindings), 0)
  else if time ≤ n + 1 then (((time : ℤ) - 1, (backwindings : ℤ) * ((n : ℤ) + 2 - time)), 1)
  else if time = n + 2 then (((n : ℤ) + 1, 0), 2)
  else ((2 * (n : ℤ) + 3 - time, (windings : ℤ) * ((time : ℤ) - n - 3)), 0)

private theorem trace_step (windings backwindings n time : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n)
    (within : time < 2 * n + 2) :
    (windingFamily windings backwindings).nextInt (windingTrace windings backwindings n time) = windingTrace windings backwindings n (time + 1) := by
  by_cases initial : time = 0
  · subst time
    simp [windingTrace, nextZero]
    ring
  · by_cases middle : time ≤ n
    · have low : time ≤ n + 1 := by omega
      have high : time + 1 ≤ n + 1 := by omega
      have nonzero : (backwindings : ℤ) * ((n : ℤ) + 2 - time) ≠ backwindings := by
        intro equal
        have back_ne : (backwindings : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt backPositive)
        have same : (backwindings : ℤ) * ((n : ℤ) + 2 - time) = (backwindings : ℤ) * 1 := by simpa using equal
        have cancelled := mul_left_cancel₀ back_ne same
        omega
      simp [windingTrace, initial, low, high, nextOne, nonzero]
      ring
    · by_cases turn : time = n + 1
      · subst time
        simp [windingTrace, nextOne]
      · by_cases upper : time = n + 2
        · subst time
          have nonzero : (n : ℤ) + 1 ≠ 1 := by omega
          simp [windingTrace, nextTwo, nonzero]
          constructor
          · ring
          · right; ring
        · have past : ¬ time ≤ n + 1 := by omega
          have pastNext : ¬ time + 1 ≤ n + 1 := by omega
          have notTurn : time + 1 ≠ n + 2 := by omega
          have nonzero : 2 * (n : ℤ) + 3 - time ≠ 1 := by omega
          have current : windingTrace windings backwindings n time =
              ((2 * (n : ℤ) + 3 - time, (windings : ℤ) * ((time : ℤ) - n - 3)), 0) := by
            rw [windingTrace, ite_eq_right initial, ite_eq_right past, ite_eq_right upper]
          have following : windingTrace windings backwindings n (time + 1) =
              ((2 * (n : ℤ) + 3 - (time + 1 : ℕ),
                (windings : ℤ) * ((time + 1 : ℕ) - (n : ℤ) - 3)), 0) := by
            rw [windingTrace, ite_eq_right (by omega : time + 1 ≠ 0), ite_eq_right pastNext, ite_eq_right notTurn]
          rw [current, following, nextZero, ite_eq_right nonzero]
          ext <;> push_cast <;> ring


/-- A branch preparation on the existing section q=0, x=1. -/
def windingInput (windings backwindings : ℕ) (parameter : ℤ) : Labels :=
  ((1, (backwindings : ℤ) * parameter - windings + backwindings), 0)

private theorem trace_orbit (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n) (time : ℕ) :
    time ≤ 2 * n + 2 →
      (((windingFamily windings backwindings).nextInt)^[time]) (windingInput windings backwindings n) = windingTrace windings backwindings n time := by
  induction time with
  | zero => intro _; rfl
  | succ time previous =>
    intro within
    rw [Function.iterate_succ_apply', previous (by omega)]
    exact trace_step windings backwindings n time backPositive positive (by omega)

private theorem trace_running (windings backwindings n time : ℕ) :
    (windingFamily windings backwindings).haltInt (windingTrace windings backwindings n time) = false := by
  unfold windingTrace
  split_ifs <;> simp [Program.haltInt, Program.indexInt, windingFamily, IndependentCycles.program]

/-- The exact label endpoint of one state-driven native dispatch return. -/
theorem winding_dispatch_return_labels (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n) :
    (((windingFamily windings backwindings).nextInt)^[2 * n + 2]) (windingInput windings backwindings n) =
      ((1, (windings : ℤ) * n - windings), 0) := by
  rw [trace_orbit windings backwindings n backPositive positive (2 * n + 2) le_rfl]
  have initial : 2 * n + 2 ≠ 0 := by omega
  have past : ¬ 2 * n + 2 ≤ n + 1 := by omega
  have upper : 2 * n + 2 ≠ n + 2 := by omega
  rw [windingTrace, ite_eq_right initial, ite_eq_right past, ite_eq_right upper]
  ext <;> push_cast <;> ring

private theorem dispatch_safe (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n) :
    ∀ time < 2 * n + 2,
      stop (windingFamily windings backwindings) (((next (windingFamily windings backwindings))^[time]) (observe (windingInput windings backwindings n))) = false := by
  intro time before
  have roots : Function.Semiconj observe (windingFamily windings backwindings).nextInt (next (windingFamily windings backwindings)) :=
    observe_next (windingFamily windings backwindings)
  rw [← roots.iterate_right time, trace_orbit windings backwindings n backPositive positive time (by omega)]
  exact trace_running windings backwindings n time

/-- The dispatch boundary is first revisited by the original dynamics itself.
The computed word count is a proof consequence, not a supplied controller. -/
theorem winding_dispatch_first_return (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n)
    (time : ℕ) (afterStart : 0 < time) (beforeEnd : time < 2 * n + 2) :
    ¬ scales (observe ((((windingFamily windings backwindings).nextInt)^[time]) (windingInput windings backwindings n))) := by
  rw [trace_orbit windings backwindings n backPositive positive time (by omega)]
  unfold windingTrace
  split_ifs with initial middle upper
  · omega
  · simp [scales, observe, Program.indexInt]
  · simp [scales, observe, Program.indexInt]
  · simp [scales, observe, Program.indexInt]
    omega

/-- Actual covering transport reaches the complete endpoint before any stopping root.
The upper logarithmic branch returns to zero, rather than being reset. -/
theorem native_winding_dispatch_return (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n) :
    (((windingFamily windings backwindings).advance)^[2 * n + 2]) (Labels.prepare (windingInput windings backwindings n)) =
        Labels.prepare (((1, (windings : ℤ) * n - windings), 0) : Labels) ∧
      StateTransition.Reaches (windingFamily windings backwindings).step (Labels.prepare (windingInput windings backwindings n))
        (Labels.prepare (((1, (windings : ℤ) * n - windings), 0) : Labels)) := by
  have endpoint := winding_dispatch_return_labels windings backwindings n backPositive positive
  have lifts : Function.Semiconj Labels.prepare (windingFamily windings backwindings).nextInt (windingFamily windings backwindings).advance :=
    fun labels => (Program.advance_prepareInt (windingFamily windings backwindings) labels).symm
  constructor
  · rw [← lifts.iterate_right, endpoint]
  · have reached := native_reaches_of_safe (windingFamily windings backwindings) (windingInput windings backwindings n)
      (2 * n + 2) (dispatch_safe windings backwindings n backPositive positive)
    rw [endpoint] at reached
    exact reached

/-- The induced section map is n ↦ (N/B)n−1 when its target parameter is integral.
A further positive return additionally requires that target parameter to be positive. -/
theorem winding_dispatch_return_parameter (windings backwindings n : ℕ) (backPositive : 0 < backwindings) (positive : 0 < n) (target : ℤ)
    (integral : (backwindings : ℤ) * (target + 1) = (windings : ℤ) * n) :
    (((windingFamily windings backwindings).nextInt)^[2 * n + 2]) (windingInput windings backwindings n) =
      windingInput windings backwindings target := by
  rw [winding_dispatch_return_labels windings backwindings n backPositive positive]
  dsimp only [windingInput]
  have same : (windings : ℤ) * n - windings = (backwindings : ℤ) * target - windings + backwindings := by
    linarith [integral]
  rw [same]


/-- The original section preparation, retained as a specialization. -/
def dispatchInput (windings : ℕ) (parameter : ℤ) : Labels := windingInput windings 3 parameter

/-- The original one-parameter endpoint theorem. -/
theorem dispatch_return_labels (windings n : ℕ) (positive : 0 < n) :
    (((family windings).nextInt)^[2 * n + 2]) (dispatchInput windings n) =
      ((1, (windings : ℤ) * n - windings), 0) := by
  simpa only [family, dispatchInput] using winding_dispatch_return_labels windings 3 n (by decide) positive

/-- The original section is still first revisited by the unchanged dynamics. -/
theorem dispatch_first_return (windings n : ℕ) (positive : 0 < n)
    (time : ℕ) (afterStart : 0 < time) (beforeEnd : time < 2 * n + 2) :
    ¬ scales (observe ((((family windings).nextInt)^[time]) (dispatchInput windings n))) := by
  simpa only [family, dispatchInput] using
    winding_dispatch_first_return windings 3 n (by decide) positive time afterStart beforeEnd

/-- Preserve the original full-branch lifting and stopped-execution theorem. -/
theorem native_dispatch_return (windings n : ℕ) (positive : 0 < n) :
    (((family windings).advance)^[2 * n + 2]) (Labels.prepare (dispatchInput windings n)) =
        Labels.prepare (((1, (windings : ℤ) * n - windings), 0) : Labels) ∧
      StateTransition.Reaches (family windings).step (Labels.prepare (dispatchInput windings n))
        (Labels.prepare (((1, (windings : ℤ) * n - windings), 0) : Labels)) := by
  simpa only [family, dispatchInput] using native_winding_dispatch_return windings 3 n (by decide) positive

/-- Preserve the original guarded section-parameter equation. -/
theorem dispatch_return_parameter (windings n : ℕ) (positive : 0 < n) (target : ℤ)
    (integral : 3 * (target + 1) = (windings : ℤ) * n) :
    (((family windings).nextInt)^[2 * n + 2]) (dispatchInput windings n) =
      dispatchInput windings target := by
  simpa only [family, dispatchInput] using
    winding_dispatch_return_parameter windings 3 n (by decide) positive target integral

end Monodromy.Research.ExpandingHolonomy

