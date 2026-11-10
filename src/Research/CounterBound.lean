module

public import Research.CounterOrbit
public import Research.Boundary
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith

/-!
# Heights of first-stopping prefixes

The counting argument below concerns a finite prefix of an integer path.
It assumes that repeated finite controls inside one positive excursion must
decrease height. A one-sided pumping theorem supplies that assumption for
a first-stopping execution. No boundedness of infinite runs is assumed.
-/

@[expose] public section

namespace Monodromy.Research.CounterBound

/-- Last crossings of equally spaced levels turn excessive height into an
outward repeated-control segment. -/
theorem right_height_bound {Q : Type*} [Fintype Q]
    (position : ℕ → ℤ) (control : ℕ → Q) (last radius base : ℕ)
    (initial : position 0 ≤ base) (covers : radius ≤ base)
    (jump : ∀ time, time < last → position (time + 1) ≤ position time + radius)
    (decreasing : ∀ first second, first < second → second ≤ last →
      (∀ time, first ≤ time → time < second → (radius : ℤ) < position time) →
      control first = control second → position second < position first) :
    ∀ time ≤ last, position time ≤ (base + (Fintype.card Q + 1) * radius : ℕ) := by
  intro time within
  by_cases stationary : radius = 0
  · subst radius
    have bounded : ∀ index ≤ last, position index ≤ base := by
      intro index
      induction index with
      | zero => intro _; exact initial
      | succ index previous =>
          intro before
          have step := jump index (by omega)
          have old := previous (by omega)
          omega
    simpa using bounded time within
  · have positive : 0 < radius := Nat.pos_of_ne_zero stationary
    by_contra exceeds
    have high : ((base + (Fintype.card Q + 1) * radius : ℕ) : ℤ) < position time := by omega
    let level (index : Fin (Fintype.card Q + 1)) : ℤ :=
      ((base + (index.val + 1) * radius : ℕ) : ℤ)
    let crossing (index : Fin (Fintype.card Q + 1)) : ℕ :=
      Nat.findGreatest (fun instant => position instant < level index) time
    let visit (index : Fin (Fintype.card Q + 1)) : ℕ := crossing index + 1
    have starts_below (index : Fin (Fintype.card Q + 1)) : position 0 < level index := by
      have product : 0 < (index.val + 1) * radius := Nat.mul_pos (by omega) positive
      have natural : base < base + (index.val + 1) * radius := by omega
      have cast : (base : ℤ) < level index := by
        dsimp [level]
        exact_mod_cast natural
      exact initial.trans_lt cast
    have ends_above (index : Fin (Fintype.card Q + 1)) : level index < position time := by
      have coefficient : index.val + 1 ≤ Fintype.card Q + 1 := by omega
      have product := Nat.mul_le_mul_right radius coefficient
      have natural := Nat.add_le_add_left product base
      have cast : level index ≤ ((base + (Fintype.card Q + 1) * radius : ℕ) : ℤ) := by
        dsimp [level]
        exact_mod_cast natural
      exact cast.trans_lt high
    have below (index : Fin (Fintype.card Q + 1)) : position (crossing index) < level index :=
      Nat.findGreatest_spec (P := fun instant => position instant < level index)
        (Nat.zero_le time) (starts_below index)
    have visit_within (index : Fin (Fintype.card Q + 1)) : visit index ≤ time := by
      have upper : crossing index ≤ time := Nat.findGreatest_le time
      have earlier : crossing index < time := by
        have low := below index
        have finish := ends_above index
        by_contra not_earlier
        have same : crossing index = time := by omega
        rw [same] at low
        omega
      dsimp [visit]
      omega
    have after (index : Fin (Fintype.card Q + 1)) (instant : ℕ)
        (later : visit index ≤ instant) (before : instant ≤ time) : level index ≤ position instant := by
      have past : crossing index < instant := by dsimp [visit] at later; omega
      exact le_of_not_gt (Nat.findGreatest_is_greatest past before)
    have window (index : Fin (Fintype.card Q + 1)) :
        level index ≤ position (visit index) ∧ position (visit index) < level index + radius := by
      refine ⟨after index (visit index) le_rfl (visit_within index), ?_⟩
      have bounded := visit_within index
      have step := jump (crossing index) (by dsimp [visit] at bounded; omega)
      have low := below index
      dsimp [visit]
      omega
    have spaced {first second : Fin (Fintype.card Q + 1)} (ordered : first.val < second.val) :
        level first + radius ≤ level second := by
      have product := Nat.mul_le_mul_right radius (show first.val + 2 ≤ second.val + 1 by omega)
      dsimp [level]
      nlinarith
    have ordered_visits {first second : Fin (Fintype.card Q + 1)}
        (ordered : first.val < second.val) : visit first < visit second := by
      have heights : position (visit first) < position (visit second) :=
        lt_of_lt_of_le (window first).2 ((spaced ordered).trans (window second).1)
      have last_order : crossing first ≤ crossing second :=
        Nat.findGreatest_mono_left
          (fun instant low => lt_of_lt_of_le low (by have separated := spaced ordered; omega)) time
      have visits_order : visit first ≤ visit second := by dsimp [visit]; omega
      by_contra not_before
      have same : visit first = visit second := by omega
      rw [same] at heights
      omega
    have above_band (index : Fin (Fintype.card Q + 1)) : (radius : ℤ) < level index := by
      have product : radius ≤ (index.val + 1) * radius := by
        simpa using Nat.mul_le_mul_right radius (show 1 ≤ index.val + 1 by omega)
      have natural : radius < base + (index.val + 1) * radius := by omega
      dsimp [level]
      exact_mod_cast natural
    have injective : Function.Injective (fun index : Fin (Fintype.card Q + 1) => control (visit index)) := by
      intro first second same
      apply Fin.ext
      by_contra different
      rcases lt_or_gt_of_ne different with forward | backward
      · have ordered := ordered_visits forward
        have drop := decreasing (visit first) (visit second) ordered
          ((visit_within second).trans within)
          (fun instant later before => (above_band first).trans_le
            (after first instant later (by have bound := visit_within second; omega))) same
        have rise := lt_of_lt_of_le (window first).2 ((spaced forward).trans (window second).1)
        omega
      · have ordered := ordered_visits backward
        have drop := decreasing (visit second) (visit first) ordered
          ((visit_within first).trans within)
          (fun instant later before => (above_band second).trans_le
            (after second instant later (by have bound := visit_within first; omega))) same.symm
        have rise := lt_of_lt_of_le (window second).2 ((spaced backward).trans (window first).1)
        omega
    have impossible := Fintype.card_le_of_injective _ injective
    simp only [Fintype.card_fin] at impossible
    omega

/-- A computable height allowance for the initial point and one finite
control excursion. It bounds first-stopping prefixes, not arbitrary runs. -/
def height {Q : Type*} [Fintype Q] (state : ℤ × Q) (radius : ℕ) : ℕ :=
  max state.1.natAbs radius + (Fintype.card Q + 1) * radius

/-- Every state up to the first stopping time lies in the explicit integer
band. The proof combines one-sided pumping with last-crossing milestones. -/
theorem first_stop_height {Q : Type*} [Fintype Q]
    (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q) (stop : Q → Bool)
    (radius : ℕ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (right : ∀ state, (radius : ℤ) < state.1 → (step state).2 = turn state.2)
    (left : ∀ state, state.1 < -(radius : ℤ) → (step state).2 = turn state.2)
    (jumps : ∀ control, (jump control).natAbs ≤ radius)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false) :
    ∀ time ≤ haltTime,
      -(height state radius : ℤ) ≤ ((step^[time]) state).1 ∧
        ((step^[time]) state).1 ≤ (height state radius : ℤ) := by
  let base := max state.1.natAbs radius
  have covers : radius ≤ base := le_max_right _ _
  have initial_cast : (state.1.natAbs : ℤ) ≤ (base : ℤ) := by
    exact_mod_cast (le_max_left state.1.natAbs radius)
  have jump_upper (control : Q) : jump control ≤ (radius : ℤ) := by
    have cast : ((jump control).natAbs : ℤ) ≤ radius := by exact_mod_cast jumps control
    exact Int.le_natAbs.trans cast
  have jump_lower (control : Q) : -jump control ≤ (radius : ℤ) := by
    have cast : ((jump control).natAbs : ℤ) ≤ radius := by exact_mod_cast jumps control
    have negative : -jump control ≤ ((jump control).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -jump control))
    exact negative.trans cast
  have upper := right_height_bound (fun time => ((step^[time]) state).1)
    (fun time => ((step^[time]) state).2) haltTime radius base
    (by simpa using (Int.le_natAbs (a := state.1)).trans initial_cast) covers
    (fun time _ => by
      rw [Function.iterate_succ_apply', horizontal]
      have bound := jump_upper ((step^[time]) state).2
      omega)
    (fun first second ordered before outside same =>
      CounterOrbit.first_stop_drop_right step jump turn stop radius horizontal right state haltTime
        finished safe first second ordered before outside same)
  have lower := right_height_bound (fun time => -((step^[time]) state).1)
    (fun time => ((step^[time]) state).2) haltTime radius base
    (by
      have negative : -state.1 ≤ (state.1.natAbs : ℤ) := by
        simpa using (Int.le_natAbs (a := -state.1))
      simpa using negative.trans initial_cast) covers
    (fun time _ => by
      rw [Function.iterate_succ_apply', horizontal]
      have bound := jump_lower ((step^[time]) state).2
      omega)
    (fun first second ordered before outside same => by
      have rises := CounterOrbit.first_stop_rise_left step jump turn stop radius horizontal left
        state haltTime finished safe first second ordered before
        (fun instant later earlier => by have side := outside instant later earlier; omega) same
      omega)
  intro time within
  have above := upper time within
  have below := lower time within
  change -(height state radius : ℤ) ≤ _ ∧ _ ≤ (height state radius : ℤ)
  dsimp [height, base] at *
  omega

/-- Finite control and the first-stopping height bound give a complete finite
search. Divergent executions need not stay inside this interval. -/
theorem halting_bound {Q : Type*} [Fintype Q]
    (step : ℤ × Q → ℤ × Q) (jump : Q → ℤ) (turn : Q → Q) (stop : Q → Bool)
    (radius : ℕ)
    (horizontal : ∀ state, (step state).1 = state.1 + jump state.2)
    (right : ∀ state, (radius : ℤ) < state.1 → (step state).2 = turn state.2)
    (left : ∀ state, state.1 < -(radius : ℤ) → (step state).2 = turn state.2)
    (jumps : ∀ control, (jump control).natAbs ≤ radius) (state : ℤ × Q) :
    (StateTransition.eval (Observation.stopped step (fun s => stop s.2)) state).Dom ↔
      ∃ rounds < Fintype.card Q * (2 * height state radius + 1),
        stop ((step^[rounds]) state).2 = true := by
  apply counter_first_visit_bound step stop state (height state radius)
  intro last finished safe rounds before
  have band := first_stop_height step jump turn stop radius horizontal right left jumps
    state last finished safe rounds before
  have magnitude : ((((step^[rounds]) state).1).natAbs : ℤ) ≤ height state radius := by
    by_cases nonnegative : 0 ≤ ((step^[rounds]) state).1
    · rw [Int.natAbs_of_nonneg nonnegative]
      exact band.2
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      omega
  exact_mod_cast magnitude

end Monodromy.Research.CounterBound

namespace Monodromy.Research.PeriodicCounter

open CounterOrbit

variable {Q : Type*}

/-- Periodicity is required only on one tail at a time and only outwards. -/
def TailPeriodic (step : ℤ × Q → ℤ × Q) (period radius : ℕ) : Prop :=
  ∀ state amount, (period : ℤ) ∣ amount →
    (((radius : ℤ) < state.1 ∧ 0 ≤ amount) ∨
      (state.1 < -(radius : ℤ) ∧ amount ≤ 0)) →
    step (shift amount state) = shift amount (step state)

private theorem iterate_shift_right (step : ℤ × Q → ℤ × Q) (modulus radius : ℕ)
    (periodic : TailPeriodic step modulus radius) (state : ℤ × Q)
    (rounds : ℕ) (amount : ℤ) (multiple : (modulus : ℤ) ∣ amount)
    (outward : 0 ≤ amount)
    (right : ∀ index < rounds, (radius : ℤ) < ((step^[index]) state).1) :
    (step^[rounds]) (shift amount state) = shift amount ((step^[rounds]) state) := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
      rw [Function.iterate_succ_apply', previous (fun index bounded => right index (by omega))]
      simpa only [Function.iterate_succ_apply'] using
        periodic _ amount multiple (Or.inl ⟨right rounds (by omega), outward⟩)

private theorem cycle_blocks (step : ℤ × Q → ℤ × Q) (modulus radius : ℕ)
    (periodic : TailPeriodic step modulus radius) (state : ℤ × Q)
    (period : ℕ) (amount : ℤ) (multiple : (modulus : ℤ) ∣ amount)
    (outward : 0 ≤ amount) (cycle : (step^[period]) state = shift amount state)
    (right : ∀ index < period, (radius : ℤ) < ((step^[index]) state).1)
    (blocks : ℕ) :
    (step^[period * blocks]) state = shift ((blocks : ℤ) * amount) state := by
  induction blocks with
  | zero => simp
  | succ blocks previous =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, previous,
        iterate_shift_right step modulus radius periodic state period
          ((blocks : ℤ) * amount) (dvd_mul_of_dvd_right multiple _)
          (mul_nonneg (Int.natCast_nonneg blocks) outward) right,
        cycle, shift_shift]
      congr 1
      push_cast
      ring

private theorem right_pump (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (periodic : TailPeriodic step modulus radius)
    (state : ℤ × Q) (period : ℕ) (positive : 0 < period)
    (amount : ℤ) (multiple : (modulus : ℤ) ∣ amount) (outward : 0 ≤ amount)
    (cycle : (step^[period]) state = shift amount state)
    (right : ∀ index < period, (radius : ℤ) < ((step^[index]) state).1)
    (safe : ∀ index < period, stop ((step^[index]) state).2 = false) (rounds : ℕ) :
    stop ((step^[rounds]) state).2 = false := by
  have remainder : rounds % period < period := Nat.mod_lt rounds positive
  rw [← Nat.mod_add_div rounds period, Function.iterate_add_apply,
    cycle_blocks step modulus radius periodic state period amount multiple outward cycle right,
    iterate_shift_right step modulus radius periodic state (rounds % period)
      (((rounds / period : ℕ) : ℤ) * amount) (dvd_mul_of_dvd_right multiple _)
      (mul_nonneg (Int.natCast_nonneg _) outward)
      (fun index bounded => right index (lt_trans bounded remainder))]
  exact safe _ remainder

private theorem first_stop_drop_right (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (periodic : TailPeriodic step modulus radius)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false)
    (first second : ℕ) (ordered : first < second) (before : second ≤ haltTime)
    (right : ∀ index, first ≤ index → index < second →
      (radius : ℤ) < ((step^[index]) state).1)
    (same : ((step^[first]) state).2 = ((step^[second]) state).2)
    (multiple : (modulus : ℤ) ∣ ((step^[second]) state).1 - ((step^[first]) state).1) :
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
      (radius : ℤ) < ((step^[index]) ((step^[first]) state)).1 := by
    intro index bounded
    rw [suffix]
    exact right _ (by omega) (by omega)
  have local_safe : ∀ index < second - first,
      stop ((step^[index]) ((step^[first]) state)).2 = false := by
    intro index bounded
    rw [suffix]
    exact safe _ (by omega)
  have never := right_pump step stop modulus radius periodic ((step^[first]) state)
    (second - first) (by omega) _ multiple outward cycle local_right local_safe (haltTime - first)
  rw [suffix, Nat.add_sub_of_le (by omega : first ≤ haltTime), finished] at never
  contradiction

private def reflect (state : ℤ × Q) : ℤ × Q := (-state.1, state.2)

private theorem reflect_reflect (state : ℤ × Q) : reflect (reflect state) = state := by
  simp [reflect]

private theorem reflect_shift (amount : ℤ) (state : ℤ × Q) :
    reflect (shift amount state) = shift (-amount) (reflect state) := by
  simp [reflect, shift, add_comm]

private def reflected (step : ℤ × Q → ℤ × Q) (state : ℤ × Q) : ℤ × Q :=
  reflect (step (reflect state))

private theorem reflected_iterate (step : ℤ × Q → ℤ × Q) (state : ℤ × Q) (rounds : ℕ) :
    ((reflected step)^[rounds]) (reflect state) = reflect ((step^[rounds]) state) := by
  have commutes : Function.Semiconj reflect step (reflected step) := by
    intro current
    simp only [reflected, reflect_reflect]
  exact ((commutes.iterate_right rounds) state).symm

private theorem reflected_periodic (step : ℤ × Q → ℤ × Q) (modulus radius : ℕ)
    (periodic : TailPeriodic step modulus radius) :
    TailPeriodic (reflected step) modulus radius := by
  intro state amount multiple side
  have original_side :
      ((radius : ℤ) < (reflect state).1 ∧ 0 ≤ -amount) ∨
        ((reflect state).1 < -(radius : ℤ) ∧ -amount ≤ 0) := by
    rcases side with ⟨right, outward⟩ | ⟨left, outward⟩
    · right
      dsimp only [reflect]
      constructor <;> omega
    · left
      dsimp only [reflect]
      constructor <;> omega
  change reflect (step (reflect (shift amount state))) =
    shift amount (reflect (step (reflect state)))
  rw [reflect_shift, periodic (reflect state) (-amount) (Int.dvd_neg.mpr multiple) original_side,
    reflect_shift, neg_neg]

private theorem first_stop_rise_left (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (periodic : TailPeriodic step modulus radius)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false)
    (first second : ℕ) (ordered : first < second) (before : second ≤ haltTime)
    (left : ∀ index, first ≤ index → index < second →
      ((step^[index]) state).1 < -(radius : ℤ))
    (same : ((step^[first]) state).2 = ((step^[second]) state).2)
    (multiple : (modulus : ℤ) ∣ ((step^[second]) state).1 - ((step^[first]) state).1) :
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
      (radius : ℤ) < (((reflected step)^[index]) (reflect state)).1 := by
    intro index lower upper
    rw [reflected_iterate]
    have original := left index lower upper
    dsimp only [reflect]
    omega
  have reflected_same : (((reflected step)^[first]) (reflect state)).2 =
      (((reflected step)^[second]) (reflect state)).2 := by
    rw [reflected_iterate, reflected_iterate]
    exact same
  have reflected_multiple : (modulus : ℤ) ∣
      (((reflected step)^[second]) (reflect state)).1 -
        (((reflected step)^[first]) (reflect state)).1 := by
    rw [reflected_iterate, reflected_iterate]
    change (modulus : ℤ) ∣ -((step^[second]) state).1 - -((step^[first]) state).1
    rw [show -((step^[second]) state).1 - -((step^[first]) state).1 =
      -(((step^[second]) state).1 - ((step^[first]) state).1) by ring]
    exact Int.dvd_neg.mpr multiple
  have drop := first_stop_drop_right (reflected step) stop modulus radius
    (reflected_periodic step modulus radius periodic) (reflect state) haltTime
    reflected_finished reflected_safe first second ordered before reflected_right
    reflected_same reflected_multiple
  rw [reflected_iterate, reflected_iterate] at drop
  dsimp only [reflect] at drop
  omega

private def residue (modulus : ℕ) (positive : 0 < modulus) (value : ℤ) : Fin modulus :=
  ⟨(value % (modulus : ℤ)).toNat, by
    apply (Int.toNat_lt_of_ne_zero (ne_of_gt positive)).mpr
    exact Int.emod_lt_of_pos _ (by exact_mod_cast positive)⟩

private theorem residue_cast (modulus : ℕ) (positive : 0 < modulus) (value : ℤ) :
    ((residue modulus positive value).val : ℤ) = value % (modulus : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast ne_of_gt positive))

private theorem residue_dvd (modulus : ℕ) (positive : 0 < modulus) (first second : ℤ)
    (same : residue modulus positive first = residue modulus positive second) :
    (modulus : ℤ) ∣ second - first := by
  apply Int.ModEq.dvd
  change first % (modulus : ℤ) = second % (modulus : ℤ)
  rw [← residue_cast modulus positive first, ← residue_cast modulus positive second, same]

/-- Only first-stopping prefixes are confined by this radius. -/
def height [Fintype Q] (modulus radius : ℕ) (state : ℤ × Q) : ℕ :=
  max state.1.natAbs radius + (Fintype.card Q * modulus + 1) * radius

theorem first_stop_height [Fintype Q] (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (positive : 0 < modulus)
    (periodic : TailPeriodic step modulus radius)
    (bounded : ∀ state, ((step state).1 - state.1).natAbs ≤ radius)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : stop ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, stop ((step^[index]) state).2 = false) :
    ∀ time ≤ haltTime, ((step^[time]) state).1.natAbs ≤ height modulus radius state := by
  let base := max state.1.natAbs radius
  let control (time : ℕ) : Q × Fin modulus :=
    (((step^[time]) state).2, residue modulus positive (((step^[time]) state).1))
  have covers : radius ≤ base := le_max_right _ _
  have initial_cast : (state.1.natAbs : ℤ) ≤ (base : ℤ) := by
    exact_mod_cast (le_max_left state.1.natAbs radius)
  have upper_step (current : ℤ × Q) : (step current).1 ≤ current.1 + radius := by
    have cast : (((step current).1 - current.1).natAbs : ℤ) ≤ radius := by
      exact_mod_cast bounded current
    have below := Int.le_natAbs (a := (step current).1 - current.1)
    omega
  have lower_step (current : ℤ × Q) : -(step current).1 ≤ -current.1 + radius := by
    have cast : (((step current).1 - current.1).natAbs : ℤ) ≤ radius := by
      exact_mod_cast bounded current
    have below := Int.le_natAbs (a := -((step current).1 - current.1))
    simp only [Int.natAbs_neg] at below
    omega
  have upper := CounterBound.right_height_bound (fun time => ((step^[time]) state).1)
    control haltTime radius base
    (by simpa using (Int.le_natAbs (a := state.1)).trans initial_cast) covers
    (fun time _ => by rw [Function.iterate_succ_apply']; exact upper_step _)
    (fun first second ordered before outside same =>
      first_stop_drop_right step stop modulus radius periodic state haltTime finished safe
        first second ordered before outside (congrArg Prod.fst same)
        (residue_dvd modulus positive _ _ (congrArg Prod.snd same)))
  have lower := CounterBound.right_height_bound (fun time => -((step^[time]) state).1)
    control haltTime radius base
    (by
      have negative : -state.1 ≤ (state.1.natAbs : ℤ) := by
        simpa using (Int.le_natAbs (a := -state.1))
      simpa using negative.trans initial_cast) covers
    (fun time _ => by rw [Function.iterate_succ_apply']; exact lower_step _)
    (fun first second ordered before outside same => by
      have rises := first_stop_rise_left step stop modulus radius periodic state haltTime
        finished safe first second ordered before
        (fun index later earlier => by have side := outside index later earlier; omega)
        (congrArg Prod.fst same)
        (residue_dvd modulus positive _ _ (congrArg Prod.snd same))
      omega)
  intro time within
  have above := upper time within
  have below := lower time within
  simp only [Fintype.card_prod, Fintype.card_fin] at above below
  have signed_upper : ((step^[time]) state).1 ≤ (height modulus radius state : ℤ) := by
    simpa only [height, base] using above
  have signed_lower : -(height modulus radius state : ℤ) ≤ ((step^[time]) state).1 := by
    dsimp only [height, base]
    dsimp only [base] at below
    omega
  have absolute : (((step^[time]) state).1.natAbs : ℤ) ≤ height modulus radius state := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨signed_lower, signed_upper⟩
  exact_mod_cast absolute

theorem halting_bound [Fintype Q] (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (positive : 0 < modulus)
    (periodic : TailPeriodic step modulus radius)
    (bounded : ∀ state, ((step state).1 - state.1).natAbs ≤ radius)
    (state : ℤ × Q) :
    (StateTransition.eval (Observation.stopped step (fun current => stop current.2)) state).Dom ↔
      ∃ time < Fintype.card Q * (2 * height modulus radius state + 1),
        stop ((step^[time]) state).2 = true :=
  counter_first_visit_bound step stop state (height modulus radius state)
    (fun haltTime finished safe =>
      first_stop_height step stop modulus radius positive periodic bounded state haltTime finished safe)

/-- A finite search of the original transition map, with no oracle step. -/
def halts [Fintype Q] (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (state : ℤ × Q) : Bool :=
  (List.range (Fintype.card Q * (2 * height modulus radius state + 1))).any
    (fun time => stop ((step^[time]) state).2)

theorem halts_correct [Fintype Q] (step : ℤ × Q → ℤ × Q) (stop : Q → Bool)
    (modulus radius : ℕ) (positive : 0 < modulus)
    (periodic : TailPeriodic step modulus radius)
    (bounded : ∀ state, ((step state).1 - state.1).natAbs ≤ radius) (state : ℤ × Q) :
    halts step stop modulus radius state = true ↔
      (StateTransition.eval (Observation.stopped step (fun current => stop current.2)) state).Dom := by
  rw [halting_bound step stop modulus radius positive periodic bounded]
  simp [halts]

end Monodromy.Research.PeriodicCounter


namespace Monodromy.Research.Nonexpanding

open CounterOrbit

variable {Q : Type*}

/-- The complete selector, including exits from unit execution, is periodic on each tail. -/
def UnitPeriodic (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (modulus radius : ℕ) : Prop :=
  ∀ state amount, (modulus : ℤ) ∣ amount →
    (((radius : ℤ) < state.1 ∧ 0 ≤ amount) ∨
      (state.1 < -(radius : ℤ) ∧ amount ≤ 0)) →
    unit (shift amount state) = unit state ∧
      (unit state = true → step (shift amount state) = shift amount (step state))

/-- This extra bit is an observation used only to analyse a unit segment. -/
private def lift (unit : ℤ × Q → Bool) (state : ℤ × Q) : ℤ × (Q × Bool) :=
  (state.1, (state.2, unit state))

private def unitStep (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (state : ℤ × (Q × Bool)) : ℤ × (Q × Bool) :=
  if state.2.2 && unit (state.1, state.2.1) then
    lift unit (step (state.1, state.2.1)) else state

private def unitStop (halt : Q → Bool) (control : Q × Bool) : Bool :=
  halt control.1 || !control.2

private theorem unitStep_lift (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (state : ℤ × Q) (enabled : unit state = true) :
    unitStep step unit (lift unit state) = lift unit (step state) := by
  simp [unitStep, lift, enabled]

private theorem unitStep_bounded (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (bound : ℕ) (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound)
    (state : ℤ × (Q × Bool)) :
    ((unitStep step unit state).1 - state.1).natAbs ≤ bound := by
  unfold unitStep
  split_ifs with enabled
  · have selected : state.2.2 = true ∧ unit (state.1, state.2.1) = true := by
      simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using enabled
    exact bounded (state.1, state.2.1) selected.2
  · simp

private theorem unitStep_periodic (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (modulus radius bound : ℕ) (periodic : UnitPeriodic step unit modulus radius)
    (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound) :
    PeriodicCounter.TailPeriodic (unitStep step unit) modulus (radius + bound) := by
  rintro ⟨position, control, flag⟩ amount multiple outside
  let state : ℤ × Q := (position, control)
  have outside_old : ((radius : ℤ) < position ∧ 0 ≤ amount) ∨
      (position < -(radius : ℤ) ∧ amount ≤ 0) := by
    rcases outside with right | left
    · exact Or.inl ⟨by omega, right.2⟩
    · exact Or.inr ⟨by omega, left.2⟩
  have observes := (periodic state amount multiple outside_old).1
  change unit (position + amount, control) = unit (position, control) at observes
  cases flag with
  | false => simp [unitStep, shift]
  | true =>
    by_cases enabled : unit state = true
    · have transported := (periodic state amount multiple outside_old).2 enabled
      have magnitude : (((step state).1 - position).natAbs : ℤ) ≤ bound := by
        exact_mod_cast bounded state enabled
      have upper := Int.le_natAbs (a := (step state).1 - position)
      have lower := Int.le_natAbs (a := -((step state).1 - position))
      simp only [Int.natAbs_neg] at lower
      have outside_next : ((radius : ℤ) < (step state).1 ∧ 0 ≤ amount) ∨
          ((step state).1 < -(radius : ℤ) ∧ amount ≤ 0) := by
        rcases outside with right | left
        · exact Or.inl ⟨by omega, right.2⟩
        · exact Or.inr ⟨by omega, left.2⟩
      have next_observes := (periodic (step state) amount multiple outside_next).1
      have shifted_enabled : unit (position + amount, control) = true := observes.trans enabled
      have old_enabled : unit (position, control) = true := enabled
      change unitStep step unit (position + amount, (control, true)) =
        shift amount (unitStep step unit (position, (control, true)))
      simp only [unitStep, Bool.true_and, shifted_enabled, old_enabled, ↓reduceIte]
      change lift unit (step (shift amount state)) = shift amount (lift unit (step state))
      rw [transported]
      exact Prod.ext rfl (Prod.ext rfl next_observes)
    · have disabled : unit state = false := Bool.eq_false_iff.mpr enabled
      have shifted_disabled : unit (position + amount, control) = false := observes.trans disabled
      simp [unitStep, shift, shifted_disabled, show unit (position, control) = false from disabled]

private theorem unit_iterate (step : ℤ × Q → ℤ × Q) (unit : ℤ × Q → Bool)
    (state : ℤ × Q) (last : ℕ)
    (enabled : ∀ index < last, unit (((step)^[index]) state) = true) :
    ∀ index ≤ last, ((unitStep step unit)^[index]) (lift unit state) =
      lift unit ((step^[index]) state) := by
  intro index
  induction index with
  | zero => intro _; rfl
  | succ index previous =>
    intro before
    rw [Function.iterate_succ_apply', previous (by omega),
      unitStep_lift step unit _ (enabled index (by omega)), Function.iterate_succ_apply']

/-- The additive allowance for any unit segment of a first-halting trajectory. -/
def allowance [Fintype Q] (modulus radius bound : ℕ) : ℕ :=
  (Fintype.card (Q × Bool) * modulus + 1) * (radius + bound)

/-- A unit segment is bounded even when its endpoint precedes the next contraction.
The observed exit bit is not a register of the original execution. -/
theorem unit_segment_height [Fintype Q] (step : ℤ × Q → ℤ × Q)
    (halt : Q → Bool) (unit : ℤ × Q → Bool) (modulus radius bound : ℕ)
    (positive : 0 < modulus) (periodic : UnitPeriodic step unit modulus radius)
    (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : halt ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, halt ((step^[index]) state).2 = false)
    (start time : ℕ) (ordered : start ≤ time) (before : time ≤ haltTime)
    (units : ∀ index, start ≤ index → index < time → unit ((step^[index]) state) = true) :
    (((step^[time]) state).1).natAbs ≤
      max (((step^[start]) state).1).natAbs (radius + bound) + allowance (Q := Q) modulus radius bound := by
  classical
  let initial := (step^[start]) state
  have suffix (index : ℕ) : (step^[index]) initial = (step^[start + index]) state := by
    dsimp only [initial]
    rw [← Function.iterate_add_apply, Nat.add_comm]
  let terminal : ℕ → Prop := fun index => halt ((step^[index]) initial).2 = true ∨
    unit ((step^[index]) initial) = false
  have exists_terminal : ∃ index, terminal index := by
    refine ⟨haltTime - start, Or.inl ?_⟩
    rw [suffix, Nat.add_sub_of_le (by omega : start ≤ haltTime)]
    exact finished
  let last := Nat.find exists_terminal
  have terminal_last : terminal last := Nat.find_spec exists_terminal
  have unit_before : ∀ index < last, unit ((step^[index]) initial) = true := by
    intro index bounded_index
    have absent := Nat.find_min exists_terminal bounded_index
    exact Bool.eq_true_of_not_eq_false (fun disabled => absent (Or.inr disabled))
  have stop_before : ∀ index < last, halt ((step^[index]) initial).2 = false := by
    intro index bounded_index
    have absent := Nat.find_min exists_terminal bounded_index
    exact Bool.eq_false_iff.mpr (fun stopped => absent (Or.inl stopped))
  have within : time - start ≤ last := by
    by_contra exceeds
    have earlier : last < time - start := by omega
    rcases terminal_last with stopped | disabled
    · rw [suffix] at stopped
      have clear := safe (start + last) (by omega)
      rw [stopped] at clear
      contradiction
    · rw [suffix] at disabled
      have enabled := units (start + last) (by omega) (by omega)
      rw [enabled] at disabled
      contradiction
  have agreement := unit_iterate step unit initial last unit_before
  have observed_finished : unitStop halt
      (((unitStep step unit)^[last]) (lift unit initial)).2 = true := by
    rw [agreement last le_rfl]
    rcases terminal_last with stopped | disabled
    · simp [unitStop, lift, stopped]
    · simp [unitStop, lift, disabled]
  have observed_safe : ∀ index < last, unitStop halt
      (((unitStep step unit)^[index]) (lift unit initial)).2 = false := by
    intro index bounded_index
    rw [agreement index (Nat.le_of_lt bounded_index)]
    simp [unitStop, lift, unit_before index bounded_index, stop_before index bounded_index]
  have band := PeriodicCounter.first_stop_height (unitStep step unit) (unitStop halt)
    modulus (radius + bound) positive (unitStep_periodic step unit modulus radius bound periodic bounded)
    (fun current => (unitStep_bounded step unit bound bounded current).trans (by omega))
    (lift unit initial) last observed_finished observed_safe (time - start) within
  rw [agreement (time - start) within] at band
  change (((step^[time - start]) initial).1).natAbs ≤
    max initial.1.natAbs (radius + bound) + allowance (Q := Q) modulus radius bound at band
  rw [suffix, Nat.add_sub_of_le ordered] at band
  exact band

def base [Fintype Q] (modulus radius bound numerator denominator : ℕ) (state : ℤ × Q) : ℕ :=
  max (max state.1.natAbs (radius + bound))
    (numerator * allowance (Q := Q) modulus radius bound + denominator * bound)

def height [Fintype Q] (modulus radius bound numerator denominator : ℕ) (state : ℤ × Q) : ℕ :=
  base modulus radius bound numerator denominator state + allowance (Q := Q) modulus radius bound

/-- Genuine contractions reset the next unit segment below the common base. -/
private theorem contraction_reset (numerator denominator bound allowance base current future : ℕ)
    (contractive : numerator < denominator) (covers : numerator * allowance + denominator * bound ≤ base)
    (within : current ≤ base + allowance)
    (contracts : denominator * future ≤ numerator * current + denominator * bound) :
    future ≤ base := by
  have threshold : numerator * (base + allowance) + denominator * bound ≤ denominator * base := by
    nlinarith
  have compared : denominator * future ≤ denominator * base :=
    contracts.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left numerator within) _).trans threshold)
  exact Nat.le_of_mul_le_mul_left compared (by omega)

/-- A first-halting execution has a finite height bound despite alternating unit and contraction steps. -/
theorem first_stop_height [Fintype Q] (step : ℤ × Q → ℤ × Q)
    (halt : Q → Bool) (unit : ℤ × Q → Bool) (modulus radius bound numerator denominator : ℕ)
    (positive : 0 < modulus) (contractive : numerator < denominator)
    (periodic : UnitPeriodic step unit modulus radius)
    (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound)
    (contracts : ∀ state, unit state = false → denominator * (step state).1.natAbs ≤
      numerator * state.1.natAbs + denominator * bound)
    (state : ℤ × Q) (haltTime : ℕ)
    (finished : halt ((step^[haltTime]) state).2 = true)
    (safe : ∀ index < haltTime, halt ((step^[index]) state).2 = false) :
    ∀ time ≤ haltTime, ((step^[time]) state).1.natAbs ≤
      height modulus radius bound numerator denominator state := by
  classical
  let floor := base modulus radius bound numerator denominator state
  let extra := allowance (Q := Q) modulus radius bound
  have initial : state.1.natAbs ≤ floor := by
    exact (le_max_left _ _).trans (le_max_left _ _)
  have tail : radius + bound ≤ floor := by
    exact (le_max_right _ _).trans (le_max_left _ _)
  have threshold : numerator * extra + denominator * bound ≤ floor := le_max_right _ _
  intro time
  induction time using Nat.strong_induction_on with
  | h time previous =>
    intro before
    change ((step^[time]) state).1.natAbs ≤ floor + extra
    by_cases all_units : ∀ index < time, unit ((step^[index]) state) = true
    · have segment := unit_segment_height step halt unit modulus radius bound positive periodic bounded
        state haltTime finished safe 0 time (Nat.zero_le _) before
        (fun index _ earlier => all_units index earlier)
      simp only [Function.iterate_zero_apply] at segment
      exact segment.trans (Nat.add_le_add_right (max_le initial tail) _)
    · have exists_nonunit : ∃ index, index < time ∧ unit ((step^[index]) state) = false := by
        push Not at all_units
        obtain ⟨index, earlier, disabled⟩ := all_units
        exact ⟨index, earlier, Bool.eq_false_iff.mpr disabled⟩
      let last := Nat.findGreatest
        (fun index => index < time ∧ unit ((step^[index]) state) = false) time
      obtain ⟨witness, witness_before, witness_disabled⟩ := exists_nonunit
      have last_spec : last < time ∧ unit ((step^[last]) state) = false :=
        Nat.findGreatest_spec (P := fun index => index < time ∧ unit ((step^[index]) state) = false)
          (Nat.le_of_lt witness_before) ⟨witness_before, witness_disabled⟩
      have last_height : ((step^[last]) state).1.natAbs ≤ floor + extra :=
        previous last last_spec.1 (by omega)
      have reset : ((step^[last + 1]) state).1.natAbs ≤ floor := by
        rw [Function.iterate_succ_apply']
        exact contraction_reset numerator denominator bound extra floor _ _ contractive threshold
          last_height (contracts _ last_spec.2)
      have units : ∀ index, last + 1 ≤ index → index < time → unit ((step^[index]) state) = true := by
        intro index later earlier
        have absent := Nat.findGreatest_is_greatest (P := fun index => index < time ∧
          unit ((step^[index]) state) = false) (show last < index by omega) (Nat.le_of_lt earlier)
        exact Bool.eq_true_of_not_eq_false (fun disabled => absent ⟨earlier, disabled⟩)
      have segment := unit_segment_height step halt unit modulus radius bound positive periodic bounded
        state haltTime finished safe (last + 1) time (by omega) before units
      exact segment.trans (Nat.add_le_add_right (max_le reset tail) _)

/-- The height theorem gives a finite search bound for the original transition map. -/
theorem halting_bound [Fintype Q] (step : ℤ × Q → ℤ × Q)
    (halt : Q → Bool) (unit : ℤ × Q → Bool) (modulus radius bound numerator denominator : ℕ)
    (positive : 0 < modulus) (contractive : numerator < denominator)
    (periodic : UnitPeriodic step unit modulus radius)
    (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound)
    (contracts : ∀ state, unit state = false → denominator * (step state).1.natAbs ≤
      numerator * state.1.natAbs + denominator * bound) (state : ℤ × Q) :
    (StateTransition.eval (Observation.stopped step (fun current => halt current.2)) state).Dom ↔
      ∃ time < Fintype.card Q * (2 * height modulus radius bound numerator denominator state + 1),
        halt ((step^[time]) state).2 = true :=
  counter_first_visit_bound step halt state (height modulus radius bound numerator denominator state)
    (fun haltTime finished safe => first_stop_height step halt unit modulus radius bound numerator
      denominator positive contractive periodic bounded contracts state haltTime finished safe)

/-- The algorithm searches the unchanged execution, using the explicit height bound. -/
def halts [Fintype Q] (step : ℤ × Q → ℤ × Q) (halt : Q → Bool)
    (modulus radius bound numerator denominator : ℕ) (state : ℤ × Q) : Bool :=
  (List.range (Fintype.card Q * (2 * height modulus radius bound numerator denominator state + 1))).any
    (fun time => halt ((step^[time]) state).2)

theorem halts_correct [Fintype Q] (step : ℤ × Q → ℤ × Q)
    (halt : Q → Bool) (unit : ℤ × Q → Bool) (modulus radius bound numerator denominator : ℕ)
    (positive : 0 < modulus) (contractive : numerator < denominator)
    (periodic : UnitPeriodic step unit modulus radius)
    (bounded : ∀ state, unit state = true → ((step state).1 - state.1).natAbs ≤ bound)
    (contracts : ∀ state, unit state = false → denominator * (step state).1.natAbs ≤
      numerator * state.1.natAbs + denominator * bound) (state : ℤ × Q) :
    halts step halt modulus radius bound numerator denominator state = true ↔
      (StateTransition.eval (Observation.stopped step (fun current => halt current.2)) state).Dom := by
  rw [halting_bound step halt unit modulus radius bound numerator denominator positive contractive
    periodic bounded contracts state]
  simp [halts]

end Monodromy.Research.Nonexpanding

