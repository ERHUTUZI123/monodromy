module

public import Monodromy.Observation
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Int.Interval

/-!
# Finite stopping observations

This module characterizes the existing finite-observation proof method, rather
than decidable halting in general. Two states have the same stopping profile
when every iterate of the total return map has the same stopping bit.

A finite autonomous stopping observation exists exactly when only finitely
many such profiles occur. This is the deterministic observation-quotient
construction familiar from automata theory; it is a structural tool here,
not a claim of a new computability theorem.

Background: J. J. M. M. Rutten, *Universal coalgebra: a theory of systems*,
Theoretical Computer Science 249 (2000), 3–80, especially final systems and
behavioural equivalence: https://ir.cwi.nl/pub/48/ .

The observation concerns the total return map, including its hypothetical
continuation after stopping. Changing `next` on stopped states can change
the profile criterion while leaving partial execution unchanged. The
existential finite quotient is a classical structural certificate, not a
uniform algorithm for extracting a quotient from a program. No observation
or quotient is added to execution.
-/

@[expose] public section

namespace Monodromy.Research

universe u v

/-- All future stopping bits, before imposing the partial stopping semantics. -/
def stoppingProfile {S : Type u} (next : S → S) (halt : S → Bool) (state : S) : ℕ → Bool :=
  fun rounds => halt ((next^[rounds]) state)

theorem stoppingProfile_next {S : Type u} (next : S → S) (halt : S → Bool) (state : S) :
    stoppingProfile next halt (next state) = fun rounds =>
      stoppingProfile next halt state (rounds + 1) := by
  funext rounds
  simp only [stoppingProfile, Function.iterate_succ_apply]

/-- An autonomous observation determines every future stopping bit. -/
theorem stoppingProfile_factor {S : Type u} {F : Type v}
    (next : S → S) (halt : S → Bool) (observe : S → F)
    (advance : F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = advance (observe state))
    (reads : ∀ state, stop (observe state) = halt state) (state : S) :
    stoppingProfile next halt state = stoppingProfile advance stop (observe state) := by
  funext rounds
  have evolves : Function.Semiconj observe next advance := closed
  exact (reads _).symm.trans (congrArg stop ((evolves.iterate_right rounds) state))

/-- Equal observations must identify equal stopping profiles. -/
theorem stoppingProfile_eq_of_observe_eq {S : Type u} {F : Type v}
    (next : S → S) (halt : S → Bool) (observe : S → F)
    (advance : F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = advance (observe state))
    (reads : ∀ state, stop (observe state) = halt state) {first second : S}
    (same : observe first = observe second) :
    stoppingProfile next halt first = stoppingProfile next halt second := by
  rw [stoppingProfile_factor next halt observe advance stop closed reads first,
    stoppingProfile_factor next halt observe advance stop closed reads second, same]

/-- A finite closed observation gives a uniform bound on first stopping times. -/
theorem finite_observation_halting_bound {S : Type u} {F : Type v} [Fintype F]
    (next : S → S) (halt : S → Bool) (observe : S → F)
    (advance : F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = advance (observe state))
    (reads : ∀ state, stop (observe state) = halt state) (state : S) :
    (StateTransition.eval (Observation.stopped next halt) state).Dom ↔
      ∃ rounds < Fintype.card F, halt ((next^[rounds]) state) = true := by
  rw [Observation.stopped_dom_iff]
  have bits (rounds : ℕ) : halt ((next^[rounds]) state) =
      stop ((advance^[rounds]) (observe state)) :=
    congrFun (stoppingProfile_factor next halt observe advance stop closed reads state) rounds
  constructor
  · rintro ⟨rounds, finished⟩
    obtain ⟨bounded, within, stops⟩ := Observation.exists_bounded_visit advance stop
      (observe state) ⟨rounds, (bits rounds).symm.trans finished⟩
    exact ⟨bounded, within, (bits bounded).trans stops⟩
  · rintro ⟨rounds, _, finished⟩
    exact ⟨rounds, finished⟩

/-- A finite presentation of the return map's stopping observation. -/
def HasFiniteStoppingObservation {S : Type u} (next : S → S) (halt : S → Bool) : Prop :=
  ∃ size : ℕ, ∃ observe : S → Fin size, ∃ advance : Fin size → Fin size,
    ∃ stop : Fin size → Bool,
      (∀ state, observe (next state) = advance (observe state)) ∧
      (∀ state, stop (observe state) = halt state)

/-- Finite observation is equivalent to finitely many future stopping profiles. -/
theorem finite_stopping_observation_iff {S : Type u} (next : S → S) (halt : S → Bool) :
    HasFiniteStoppingObservation next halt ↔ (Set.range (stoppingProfile next halt)).Finite := by
  constructor
  · rintro ⟨size, observe, advance, stop, closed, reads⟩
    apply (Set.finite_range (stoppingProfile advance stop)).subset
    rintro profile ⟨state, rfl⟩
    exact ⟨observe state, (stoppingProfile_factor next halt observe advance stop closed reads state).symm⟩
  · intro finite
    classical
    let profiles := Set.range (stoppingProfile next halt)
    let : Fintype profiles := finite.fintype
    let encode := Fintype.equivFin profiles
    let observe (state : S) : profiles := ⟨stoppingProfile next halt state, ⟨state, rfl⟩⟩
    have tail_mem : ∀ profile ∈ profiles, (fun rounds => profile (rounds + 1)) ∈ profiles := by
      rintro profile ⟨state, rfl⟩
      exact ⟨next state, stoppingProfile_next next halt state⟩
    let advance (profile : profiles) : profiles :=
      ⟨fun rounds => profile.val (rounds + 1), tail_mem profile.val profile.property⟩
    refine ⟨Fintype.card profiles, fun state => encode (observe state),
      fun index => encode (advance (encode.symm index)),
      fun index => (encode.symm index).val 0, ?_, ?_⟩
    · intro state
      simp only [Equiv.symm_apply_apply]
      apply congrArg encode
      apply Subtype.ext
      exact stoppingProfile_next next halt state
    · intro state
      simp only [Equiv.symm_apply_apply]
      rfl

/-- An invariant read parameter may determine a different finite control table
for each initial state; each run still follows its one fixed table. -/
theorem invariant_control_iterate {S : Type u} {F : Type v}
    (next : S → S) (observe : S → F) (control : S → F → F)
    (closed : ∀ state, observe (next state) = control state (observe state))
    (stable : ∀ state, control (next state) = control state) (state : S) (rounds : ℕ) :
    observe ((next^[rounds]) state) = ((control state)^[rounds]) (observe state) := by
  induction rounds generalizing state with
  | zero => rfl
  | succ rounds previous =>
      rw [Function.iterate_succ_apply, previous, stable, closed,
        Function.iterate_succ_apply]

/-- Invariant read parameters and finite internal control give a uniform bound.
The parameter and quotient tables are proof observations, not execution rules. -/
theorem invariant_control_halting_bound {S : Type u} {F : Type v} [Fintype F]
    (next : S → S) (observe : S → F) (control : S → F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = control state (observe state))
    (stable : ∀ state, control (next state) = control state) (state : S) :
    (StateTransition.eval (Observation.stopped next (fun s => stop (observe s))) state).Dom ↔
      ∃ rounds < Fintype.card F, stop (((control state)^[rounds]) (observe state)) = true := by
  rw [Observation.stopped_dom_iff]
  simp only [invariant_control_iterate next observe control closed stable]
  exact ⟨Observation.exists_bounded_visit (control state) stop (observe state),
    fun ⟨rounds, _, stops⟩ => ⟨rounds, stops⟩⟩

/-- Record the invariant finite table together with the current observation.
This finite proof quotient works simultaneously for all initial states. -/
theorem finite_observation_of_invariant_control {S : Type u} {F : Type v} [Fintype F]
    (next : S → S) (observe : S → F) (control : S → F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = control state (observe state))
    (stable : ∀ state, control (next state) = control state) :
    HasFiniteStoppingObservation next (fun state => stop (observe state)) := by
  classical
  apply (finite_stopping_observation_iff next _).mpr
  let profile (pair : (F → F) × F) := stoppingProfile pair.1 stop pair.2
  apply (Set.finite_range profile).subset
  rintro bits ⟨state, rfl⟩
  refine ⟨(control state, observe state), ?_⟩
  funext rounds
  exact congrArg stop (invariant_control_iterate next observe control closed stable state rounds).symm

/-- After a specified transient, the observed orbit follows its fixed finite
tail table. The hypothesis is about the existing orbit, not a new executor. -/
theorem eventual_control_iterate {S : Type u} {F : Type v}
    (next : S → S) (observe : S → F) (control : S → F → F)
    (closed : ∀ state, observe (next state) = control state (observe state))
    (state : S) (transient : ℕ) (tail : F → F)
    (frozen : ∀ rounds, transient ≤ rounds → control ((next^[rounds]) state) = tail)
    (rounds : ℕ) :
    observe ((next^[transient + rounds]) state) =
      (tail^[rounds]) (observe ((next^[transient]) state)) := by
  induction rounds with
  | zero => simp
  | succ rounds previous =>
      rw [Nat.add_succ, Function.iterate_succ_apply', closed,
        frozen (transient + rounds) (by omega), previous, Function.iterate_succ_apply']

/-- A finite transient followed by autonomous finite control gives a complete
input-dependent stopping bound, even when no global finite quotient exists. -/
theorem eventual_control_halting_bound {S : Type u} {F : Type v} [Fintype F]
    (next : S → S) (observe : S → F) (control : S → F → F) (stop : F → Bool)
    (closed : ∀ state, observe (next state) = control state (observe state))
    (state : S) (transient : ℕ) (tail : F → F)
    (frozen : ∀ rounds, transient ≤ rounds → control ((next^[rounds]) state) = tail) :
    (StateTransition.eval (Observation.stopped next (fun s => stop (observe s))) state).Dom ↔
      ∃ rounds < transient + Fintype.card F,
        stop (observe ((next^[rounds]) state)) = true := by
  rw [Observation.stopped_dom_iff]
  constructor
  · rintro ⟨rounds, stops⟩
    by_cases early : rounds < transient
    · exact ⟨rounds, by omega, stops⟩
    · have later : transient ≤ rounds := by omega
      have reached : ∃ offset, stop ((tail^[offset])
          (observe ((next^[transient]) state))) = true := by
        refine ⟨rounds - transient, ?_⟩
        rw [← eventual_control_iterate next observe control closed state transient tail frozen,
          Nat.add_sub_of_le later]
        exact stops
      obtain ⟨offset, bounded, finished⟩ := Observation.exists_bounded_visit tail stop
        (observe ((next^[transient]) state)) reached
      refine ⟨transient + offset, by omega, ?_⟩
      rw [eventual_control_iterate next observe control closed state transient tail frozen]
      exact finished
  · rintro ⟨rounds, _, stops⟩
    exact ⟨rounds, stops⟩

/-- An explicit primitive-recursive bound makes bounded return simulation a
primitive-recursive halting test. The bound must be proved independently. -/
theorem halting_primrec_of_bound {S : Type*} [Primcodable S]
    (next : S → S) (halt : S → Bool) (bound : S → ℕ)
    (next_effective : Primrec next) (halt_effective : Primrec halt)
    (bound_effective : Primrec bound)
    (complete : ∀ state,
      (StateTransition.eval (Observation.stopped next halt) state).Dom ↔
        ∃ rounds < bound state, halt ((next^[rounds]) state) = true) :
    PrimrecPred (fun state => (StateTransition.eval (Observation.stopped next halt) state).Dom) := by
  have iterations : Primrec (fun pair : ℕ × S => (next^[pair.1]) pair.2) :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (next_effective.comp₂ Primrec₂.right)
  have visit : PrimrecRel (fun rounds state => halt ((next^[rounds]) state) = true) :=
    Primrec.eq.comp (halt_effective.comp iterations) (Primrec.const true)
  have bounded : PrimrecPred (fun state => ∃ rounds ∈ List.range (bound state),
      halt ((next^[rounds]) state) = true) :=
    visit.exists_mem_list.comp (Primrec.list_range.comp bound_effective) Primrec.id
  exact bounded.of_eq (fun state => by
    simpa only [List.mem_range] using (complete state).symm)

/-- A finite set containing every first-stopping prefix bounds the first
visit, without requiring that set to be closed under further execution. -/
theorem first_visit_finite_bound {S : Type*} (next : S → S) (halt : S → Bool)
    (state : S) (allowed : Finset S)
    (within : ∀ last : ℕ, halt ((next^[last]) state) = true →
      (∀ earlier < last, halt ((next^[earlier]) state) = false) →
      ∀ rounds ≤ last, (next^[rounds]) state ∈ allowed) :
    (StateTransition.eval (Observation.stopped next halt) state).Dom ↔
      ∃ rounds < allowed.card, halt ((next^[rounds]) state) = true := by
  classical
  rw [Observation.stopped_dom_iff]
  constructor
  · intro eventually
    let first := Nat.find eventually
    have stops : halt ((next^[first]) state) = true := Nat.find_spec eventually
    have earlier : ∀ rounds < first, halt ((next^[rounds]) state) = false := by
      intro rounds before
      exact Bool.eq_false_iff.mpr (Nat.find_min eventually before)
    have no_repeat (left right : Fin (first + 1)) (ordered : left.val < right.val)
        (same : (next^[left.val]) state = (next^[right.val]) state) : False := by
      have repeated := congrArg (next^[first - right.val]) same
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at repeated
      have ends : first - right.val + right.val = first := by omega
      rw [ends] at repeated
      have before : first - right.val + left.val < first := by omega
      exact Nat.find_min eventually before (by rw [repeated]; exact stops)
    let visit (index : Fin (first + 1)) : {value // value ∈ allowed} :=
      ⟨(next^[index.val]) state, within first stops earlier index.val (by omega)⟩
    have distinct : Function.Injective visit := by
      intro left right same
      have equal := congrArg Subtype.val same
      apply Fin.ext
      by_contra different
      rcases lt_or_gt_of_ne different with ordered | ordered
      · exact no_repeat left right ordered equal
      · exact no_repeat right left ordered equal.symm
    have size : first + 1 ≤ allowed.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_le_of_injective visit distinct
    exact ⟨first, by omega, stops⟩
  · rintro ⟨rounds, _, stops⟩
    exact ⟨rounds, stops⟩

/-- An independently proved height bound on first-stopping prefixes yields
a finite search for an integer counter with finite internal control. -/
theorem counter_first_visit_bound {Q : Type*} [Fintype Q]
    (next : ℤ × Q → ℤ × Q) (halt : Q → Bool) (state : ℤ × Q) (ceiling : ℕ)
    (within : ∀ last : ℕ, halt ((next^[last]) state).2 = true →
      (∀ earlier < last, halt ((next^[earlier]) state).2 = false) →
      ∀ rounds ≤ last, ((next^[rounds]) state).1.natAbs ≤ ceiling) :
    (StateTransition.eval (Observation.stopped next (fun s => halt s.2)) state).Dom ↔
      ∃ rounds < Fintype.card Q * (2 * ceiling + 1),
        halt ((next^[rounds]) state).2 = true := by
  classical
  let allowed := Finset.Icc (-(ceiling : ℤ)) (ceiling : ℤ) ×ˢ (Finset.univ : Finset Q)
  have size : allowed.card = Fintype.card Q * (2 * ceiling + 1) := by
    have span : (ceiling : ℤ) + 1 - -(ceiling : ℤ) = ((2 * ceiling + 1 : ℕ) : ℤ) := by omega
    simp only [allowed, Finset.card_product, Int.card_Icc, span, Int.toNat_natCast,
      Finset.card_univ, Nat.mul_comm]
  rw [← size]
  apply first_visit_finite_bound next (fun s => halt s.2) state allowed
  intro last stops earlier rounds before
  have height : (((next^[rounds]) state).1.natAbs : ℤ) ≤ ceiling := by
    exact_mod_cast within last stops earlier rounds before
  have upper := Int.le_natAbs (a := ((next^[rounds]) state).1)
  have lower : -((next^[rounds]) state).1 ≤ (((next^[rounds]) state).1.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -((next^[rounds]) state).1)
  simp only [allowed, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  constructor <;> omega

end Monodromy.Research
