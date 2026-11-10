module

public import Monodromy.Observation
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring

/-!
# One-sided pumping of integer-counter orbits

These are analysis lemmas for an existing transition map. A translation of
the counter is not an additional machine instruction. Outside a finite band,
the control successor is independent of the counter value. A finite orbit
segment lying entirely on the right can therefore be translated outwards.

A repeated control state with nonnegative net displacement pumps only when
the whole segment stays on that side. A cycle crossing the band does not
satisfy the hypotheses. The eventual height bound for first-halting runs is
a separate theorem; no such bound is presumed here.
-/

@[expose] public section

namespace Monodromy.Research.CounterOrbit

variable {Q : Type*}

/-- Translate a proof configuration, retaining its finite control. -/
def shift (amount : ℤ) (state : ℤ × Q) : ℤ × Q := (state.1 + amount, state.2)

@[simp] theorem shift_zero (state : ℤ × Q) : shift 0 state = state := by
  simp [shift]

@[simp] theorem shift_shift (first second : ℤ) (state : ℤ × Q) :
    shift first (shift second state) = shift (first + second) state := by
  simp [shift, add_comm, add_left_comm]

/-- A right-side step commutes with any nonnegative outward translation. -/
theorem step_shift_right (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (amount : ℤ) (outward : 0 ≤ amount) (right : radius < state.1) :
    step (shift amount state) = shift amount (step state) := by
  apply Prod.ext
  · simp only [horizontal, shift]
    omega
  · have shifted : radius < (shift amount state).1 := by
      simp only [shift]
      omega
    change (step (shift amount state)).2 = (step state).2
    rw [outside _ shifted, outside _ right]
    rfl

/-- Every finite segment wholly to the right transports under an outward shift. -/
theorem iterate_shift_right (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (rounds : ℕ) (amount : ℤ) (outward : 0 ≤ amount)
    (right : ∀ index < rounds, radius < ((step^[index]) state).1) :
    (step^[rounds]) (shift amount state) = shift amount ((step^[rounds]) state) := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
      rw [Function.iterate_succ_apply', previous (fun index bounded => right index (by omega))]
      simpa only [Function.iterate_succ_apply'] using
        step_shift_right step jump turn radius horizontal outside _ amount outward
          (right rounds (by omega))

/-- Every complete repetition of a right-side cycle translates its start by
the corresponding multiple of the nonnegative cycle displacement. -/
theorem right_cycle_blocks (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (period : ℕ) (amount : ℤ) (outward : 0 ≤ amount)
    (cycle : (step^[period]) state = shift amount state)
    (right : ∀ index < period, radius < ((step^[index]) state).1) (blocks : ℕ) :
    (step^[period * blocks]) state = shift ((blocks : ℤ) * amount) state := by
  induction blocks with
  | zero => simp
  | succ blocks previous =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, previous,
        iterate_shift_right step jump turn radius horizontal outside state period
          ((blocks : ℤ) * amount) (mul_nonneg (Int.natCast_nonneg blocks) outward) right,
        cycle, shift_shift]
      congr 1
      push_cast
      ring

/-- A nonstopping right-side cycle with outward displacement never stops.
The stopping bit is read only from the finite control component. -/
theorem right_pump_never_stops (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (stop : Q → Bool) (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (period : ℕ) (positive : 0 < period)
    (amount : ℤ) (outward : 0 ≤ amount)
    (cycle : (step^[period]) state = shift amount state)
    (right : ∀ index < period, radius < ((step^[index]) state).1)
    (safe : ∀ index < period, stop ((step^[index]) state).2 = false) (rounds : ℕ) :
    stop ((step^[rounds]) state).2 = false := by
  have remainder : rounds % period < period := Nat.mod_lt rounds positive
  rw [← Nat.mod_add_div rounds period, Function.iterate_add_apply,
    right_cycle_blocks step jump turn radius horizontal outside state period amount outward cycle right,
    iterate_shift_right step jump turn radius horizontal outside state (rounds % period)
      (((rounds / period : ℕ) : ℤ) * amount)
      (mul_nonneg (Int.natCast_nonneg _) outward)
      (fun index bounded => right index (lt_trans bounded remainder))]
  exact safe _ remainder

/-- The same certificate excludes complete stopped execution. -/
theorem right_pump_diverges (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (stop : Q → Bool) (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (period : ℕ) (positive : 0 < period)
    (amount : ℤ) (outward : 0 ≤ amount)
    (cycle : (step^[period]) state = shift amount state)
    (right : ∀ index < period, radius < ((step^[index]) state).1)
    (safe : ∀ index < period, stop ((step^[index]) state).2 = false) :
    ¬ (StateTransition.eval (Observation.stopped step (fun s => stop s.2)) state).Dom := by
  rw [Observation.stopped_dom_iff]
  rintro ⟨rounds, finished⟩
  have never := right_pump_never_stops step jump turn stop radius horizontal outside state
    period positive amount outward cycle right safe rounds
  rw [never] at finished
  contradiction

/-- Before a first stopping time, a repeated control on a wholly right-side
segment must have moved towards the band. -/
theorem first_stop_drop_right (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (stop : Q → Bool) (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, radius < state.1 → (step state).2 = turn state.2)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false)
    (first second : ℕ) (ordered : first < second) (before : second ≤ haltTime)
    (right : ∀ index, first ≤ index → index < second → radius < ((step^[index]) state).1)
    (same : ((step^[first]) state).2 = ((step^[second]) state).2) :
    ((step^[second]) state).1 < ((step^[first]) state).1 := by
  by_contra no_drop
  have outward : 0 ≤ ((step^[second]) state).1 - ((step^[first]) state).1 := by omega
  have suffix (rounds : ℕ) : (step^[rounds]) ((step^[first]) state) =
      (step^[first + rounds]) state := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have cycle : (step^[second - first]) ((step^[first]) state) =
      shift (((step^[second]) state).1 - ((step^[first]) state).1)
        ((step^[first]) state) := by
    rw [suffix, Nat.add_sub_of_le (Nat.le_of_lt ordered)]
    apply Prod.ext
    · simp only [shift]
      omega
    · exact same.symm
  have local_right : ∀ index < second - first,
      radius < ((step^[index]) ((step^[first]) state)).1 := by
    intro index bounded
    rw [suffix]
    exact right _ (by omega) (by omega)
  have local_safe : ∀ index < second - first,
      stop ((step^[index]) ((step^[first]) state)).2 = false := by
    intro index bounded
    rw [suffix]
    exact safe _ (by omega)
  have never := right_pump_never_stops step jump turn stop radius horizontal outside
    ((step^[first]) state) (second - first) (by omega)
    (((step^[second]) state).1 - ((step^[first]) state).1) outward cycle local_right local_safe
    (haltTime - first)
  rw [suffix, Nat.add_sub_of_le (by omega : first ≤ haltTime), finished] at never
  contradiction

private def reflect (state : ℤ × Q) : ℤ × Q := (-state.1, state.2)

private theorem reflect_reflect (state : ℤ × Q) : reflect (reflect state) = state := by
  simp [reflect]

private def reflected (step : ℤ × Q → ℤ × Q) (state : ℤ × Q) : ℤ × Q :=
  reflect (step (reflect state))

private theorem reflected_iterate (step : ℤ × Q → ℤ × Q) (state : ℤ × Q) (rounds : ℕ) :
    ((reflected step)^[rounds]) (reflect state) = reflect ((step^[rounds]) state) := by
  have intertwines : Function.Semiconj reflect step (reflected step) := by
    intro current
    simp only [reflected, reflect_reflect]
  exact ((intertwines.iterate_right rounds) state).symm

private theorem reflected_horizontal (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2) (state : ℤ × Q) :
    (reflected step state).1 = state.1 + (-jump state.2) := by
  simp only [reflected, reflect, horizontal]
  ring

private theorem reflected_outside (step : ℤ × Q → ℤ × Q) (turn : Q → Q) (radius : ℤ)
    (outside : ∀ state, state.1 < -radius → (step state).2 = turn state.2)
    (state : ℤ × Q) (right : radius < state.1) :
    (reflected step state).2 = turn state.2 := by
  change (step (reflect state)).2 = turn state.2
  have left : (reflect state).1 < -radius := by
    simp only [reflect]
    omega
  exact outside _ left

/-- The reflected first-stopping lemma gives the corresponding left-side
restriction: a repeated control must move back towards the band. -/
theorem first_stop_rise_left (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q)
    (stop : Q → Bool) (radius : ℤ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (outside : ∀ state, state.1 < -radius → (step state).2 = turn state.2)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false)
    (first second : ℕ) (ordered : first < second) (before : second ≤ haltTime)
    (left : ∀ index, first ≤ index → index < second → ((step^[index]) state).1 < -radius)
    (same : ((step^[first]) state).2 = ((step^[second]) state).2) :
    ((step^[first]) state).1 < ((step^[second]) state).1 := by
  have reflected_finished : stop (((reflected step)^[haltTime]) (reflect state)).2 = true := by
    rw [reflected_iterate]
    exact finished
  have reflected_safe : ∀ index < haltTime,
      stop (((reflected step)^[index]) (reflect state)).2 = false := by
    intro index bounded
    rw [reflected_iterate]
    exact safe index bounded
  have reflected_right : ∀ index, first ≤ index → index < second →
      radius < (((reflected step)^[index]) (reflect state)).1 := by
    intro index lower upper
    rw [reflected_iterate]
    have original := left index lower upper
    simp only [reflect]
    omega
  have reflected_same : (((reflected step)^[first]) (reflect state)).2 =
      (((reflected step)^[second]) (reflect state)).2 := by
    rw [reflected_iterate, reflected_iterate]
    exact same
  have drop := first_stop_drop_right (reflected step) (fun control => -jump control) turn stop
    radius (reflected_horizontal step jump horizontal) (reflected_outside step turn radius outside)
    (reflect state) haltTime reflected_finished reflected_safe first second ordered before
    reflected_right reflected_same
  rw [reflected_iterate, reflected_iterate] at drop
  simp only [reflect] at drop
  omega

end Monodromy.Research.CounterOrbit
