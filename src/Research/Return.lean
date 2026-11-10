module

public import Research.Word
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Excursions between conditional winding events

The observation below retains both lower branches and the existing finite
control root. It forgets only the upper quotient that routing never reads.
All transitions are interpretations of the original finite path words.

Outside the finite union of conditional winding supports, execution agrees
with a translation driven by finite control. A bounded search finds its
preperiod and period. Integer divisibility supplies finitely many candidate
times for every support line and stopping phase; their minimum is the first
event. Empty candidates certify an event-free divergent tail.

`nextEvent` is an analysis algorithm on integer branch labels. Its endpoint
is reached by the original stopped covering execution, which retains the
full upper branch. No return oracle or native instruction is introduced.
The finite symbolic compiler is in `Research.Atlas`; the halting-faithful
event iteration is in `Research.Iteration`. A decision procedure for
repeated events remains a separate question.
-/

@[expose] public section

namespace Monodromy.Research.Returns

/-- First nonnegative integer time at which a linear phase reaches a target. -/
def linearHit (initial drift target : ℤ) : Option ℕ :=
  if drift = 0 then
    if initial = target then some 0 else none
  else if drift ∣ target - initial ∧ 0 ≤ (target - initial) / drift then
    some ((target - initial) / drift).toNat
  else none

theorem progression_eq_iff (initial drift target : ℤ) (moving : drift ≠ 0) (time : ℕ) :
    initial + (time : ℤ) * drift = target ↔
      drift ∣ target - initial ∧ (target - initial) / drift = time := by
  constructor
  · intro reaches
    have difference : target - initial = (time : ℤ) * drift := by omega
    rw [difference]
    exact ⟨Int.dvd_mul_left (time : ℤ) drift, Int.mul_ediv_cancel _ moving⟩
  · rintro ⟨divides, quotient⟩
    have reconstruct := Int.ediv_mul_cancel divides
    rw [quotient] at reconstruct
    omega

theorem progression_unique (initial drift target : ℤ) (moving : drift ≠ 0)
    {first second : ℕ}
    (one : initial + (first : ℤ) * drift = target)
    (two : initial + (second : ℤ) * drift = target) : first = second := by
  have same : (first : ℤ) * drift = (second : ℤ) * drift := by omega
  have sameTime : (first : ℤ) = second := Int.eq_of_mul_eq_mul_right moving same
  omega

/-- A successful candidate is exactly the first hit, including a stationary phase. -/
theorem linearHit_some_iff (initial drift target : ℤ) (time : ℕ) :
    linearHit initial drift target = some time ↔
      initial + (time : ℤ) * drift = target ∧
        ∀ earlier < time, initial + (earlier : ℤ) * drift ≠ target := by
  by_cases moving : drift = 0
  · by_cases same : initial = target
    · subst drift
      subst target
      rw [show linearHit initial 0 initial = some 0 by simp [linearHit]]
      constructor
      · intro same
        have zero : time = 0 := (Option.some.inj same).symm
        subst time
        exact ⟨by simp, fun earlier before => by omega⟩
      · rintro ⟨_, noEarlier⟩
        have zero : time = 0 := by
          by_contra positive
          have before : 0 < time := by omega
          exact noEarlier 0 before (by simp)
        subst time
        rfl
    · simp [linearHit, moving, same]
  · have nonzero := moving
    change drift ≠ 0 at nonzero
    by_cases qualifies : drift ∣ target - initial ∧ 0 ≤ (target - initial) / drift
    · have reaches : initial + (((target - initial) / drift).toNat : ℤ) * drift = target := by
        rw [Int.toNat_of_nonneg qualifies.2]
        have product := Int.ediv_mul_cancel qualifies.1
        omega
      simp only [linearHit, ite_eq_right moving, ite_eq_left qualifies, Option.some.injEq]
      constructor
      · intro same
        subst time
        refine ⟨reaches, fun earlier before alleged => ?_⟩
        have equal := progression_unique initial drift target nonzero alleged reaches
        omega
      · rintro ⟨hits, _⟩
        exact progression_unique initial drift target nonzero reaches hits
    · rw [show linearHit initial drift target = none by simp [linearHit, moving, qualifies]]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨hits, _⟩
        have quotient := (progression_eq_iff initial drift target nonzero time).mp hits
        have admissible : drift ∣ target - initial ∧ 0 ≤ (target - initial) / drift := by
          refine ⟨quotient.1, ?_⟩
          rw [quotient.2]
          exact Int.natCast_nonneg time
        exact (qualifies admissible).elim

/-- Failure is a verified nonreturn certificate for this phase and target. -/
theorem linearHit_none_iff (initial drift target : ℤ) :
    linearHit initial drift target = none ↔
      ∀ time : ℕ, initial + (time : ℤ) * drift ≠ target := by
  constructor
  · intro absent time reaches
    by_cases moving : drift = 0
    · have same : initial = target := by simpa [moving] using reaches
      simp [linearHit, moving, same] at absent
    · have quotient := (progression_eq_iff initial drift target moving time).mp reaches
      have qualifies : drift ∣ target - initial ∧ 0 ≤ (target - initial) / drift := by
        refine ⟨quotient.1, ?_⟩
        rw [quotient.2]
        exact Int.natCast_nonneg time
      simp [linearHit, moving, qualifies] at absent
  · intro never
    cases candidate : linearHit initial drift target with
    | none => rfl
    | some time => exact (never time ((linearHit_some_iff _ _ _ _).mp candidate).1).elim

theorem linearHit_before (initial drift target : ℤ) (time : ℕ)
    (reaches : initial + (time : ℤ) * drift = target) :
    ∃ first, linearHit initial drift target = some first ∧ first ≤ time := by
  cases chosen : linearHit initial drift target with
  | none => exact ((linearHit_none_iff _ _ _).mp chosen time reaches).elim
  | some first =>
    refine ⟨first, rfl, ?_⟩
    have least := ((linearHit_some_iff _ _ _ _).mp chosen).2
    by_contra beyond
    exact least time (by omega) reaches

/-- One earliest candidate for each axis line, and time zero for a stopped phase. -/
def localCandidates (point drift : ℤ × ℤ) (stopped : Bool) (A B : Finset ℤ) : Finset ℕ :=
  ((A.biUnion fun target => (linearHit point.1 drift.1 target).toFinset) ∪
    (B.biUnion fun target => (linearHit point.2 drift.2 target).toFinset)) ∪
      if stopped = true then {0} else ∅

theorem localCandidates_sound (point drift : ℤ × ℤ) (stopped : Bool) (A B : Finset ℤ)
    (time : ℕ) (chosen : time ∈ localCandidates point drift stopped A B) :
    stopped = true ∨ point.1 + (time : ℤ) * drift.1 ∈ A ∨
      point.2 + (time : ℤ) * drift.2 ∈ B := by
  rcases Finset.mem_union.mp chosen with axis | stopping
  · rcases Finset.mem_union.mp axis with horizontal | vertical
    · obtain ⟨target, belongs, reaches⟩ := Finset.mem_biUnion.mp horizontal
      have solution : linearHit point.1 drift.1 target = some time :=
        Option.mem_toFinset.mp reaches
      exact Or.inr (Or.inl (((linearHit_some_iff _ _ _ _).mp solution).1 ▸ belongs))
    · obtain ⟨target, belongs, reaches⟩ := Finset.mem_biUnion.mp vertical
      have solution : linearHit point.2 drift.2 target = some time :=
        Option.mem_toFinset.mp reaches
      exact Or.inr (Or.inr (((linearHit_some_iff _ _ _ _).mp solution).1 ▸ belongs))
  · by_cases done : stopped = true
    · exact Or.inl done
    · simp [done] at stopping

theorem localCandidates_before (point drift : ℤ × ℤ) (stopped : Bool) (A B : Finset ℤ)
    (time : ℕ)
    (event : stopped = true ∨ point.1 + (time : ℤ) * drift.1 ∈ A ∨
      point.2 + (time : ℤ) * drift.2 ∈ B) :
    ∃ first ∈ localCandidates point drift stopped A B, first ≤ time := by
  rcases event with done | horizontal | vertical
  · exact ⟨0, by simp [localCandidates, done], Nat.zero_le time⟩
  · obtain ⟨first, chosen, before⟩ :=
      linearHit_before point.1 drift.1 (point.1 + (time : ℤ) * drift.1) time rfl
    refine ⟨first, Finset.mem_union_left _ (Finset.mem_union_left _ ?_), before⟩
    exact Finset.mem_biUnion.mpr
      ⟨_, horizontal, Option.mem_toFinset.mpr chosen⟩
  · obtain ⟨first, chosen, before⟩ :=
      linearHit_before point.2 drift.2 (point.2 + (time : ℤ) * drift.2) time rfl
    refine ⟨first, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), before⟩
    exact Finset.mem_biUnion.mpr
      ⟨_, vertical, Option.mem_toFinset.mpr chosen⟩

/-- A finite candidate set for the periodic tail, before any event is encountered. -/
def tailCandidates (entry period : ℕ) (point : Fin period → ℤ × ℤ)
    (stopped : Fin period → Bool) (drift : ℤ × ℤ) (A B : Finset ℤ) : Finset ℕ :=
  Finset.univ.biUnion fun phase =>
    (localCandidates (point phase) drift (stopped phase) A B).image
      (fun count => entry + phase.val + period * count)

theorem tailCandidates_sound (entry period : ℕ) (point : Fin period → ℤ × ℤ)
    (stopped : Fin period → Bool) (drift : ℤ × ℤ) (A B : Finset ℤ)
    (time : ℕ) (chosen : time ∈ tailCandidates entry period point stopped drift A B) :
    ∃ phase : Fin period, ∃ count : ℕ,
      time = entry + phase.val + period * count ∧
        (stopped phase = true ∨ (point phase).1 + (count : ℤ) * drift.1 ∈ A ∨
          (point phase).2 + (count : ℤ) * drift.2 ∈ B) := by
  obtain ⟨phase, _, phaseMembers⟩ := Finset.mem_biUnion.mp chosen
  obtain ⟨count, belongs, same⟩ := Finset.mem_image.mp phaseMembers
  exact ⟨phase, count, same.symm,
    localCandidates_sound _ _ _ _ _ count belongs⟩

theorem tailCandidates_before (entry period : ℕ) (point : Fin period → ℤ × ℤ)
    (stopped : Fin period → Bool) (drift : ℤ × ℤ) (A B : Finset ℤ)
    (phase : Fin period) (count : ℕ)
    (event : stopped phase = true ∨ (point phase).1 + (count : ℤ) * drift.1 ∈ A ∨
      (point phase).2 + (count : ℤ) * drift.2 ∈ B) :
    ∃ first ∈ tailCandidates entry period point stopped drift A B,
      first ≤ entry + phase.val + period * count := by
  obtain ⟨first, chosen, before⟩ := localCandidates_before _ _ _ _ _ count event
  refine ⟨entry + phase.val + period * first,
    Finset.mem_biUnion.mpr ⟨phase, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨first, chosen, rfl⟩⟩, ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left period before) _

variable {Q : Type*}

/-- The next probe line or stopping root; all tests are finite. -/
abbrev visit (halt : Q → Bool) (A B : Finset ℤ) (state : (ℤ × ℤ) × Q) : Prop :=
  halt state.2 = true ∨ state.1.1 ∈ A ∨ state.1.2 ∈ B

/-- Finite transient events together with arithmetic candidates for the periodic tail. -/
def allCandidates (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (drift : ℤ × ℤ) : Finset ℕ :=
  ((Finset.range entry).filter fun time => visit halt A B (orbit time)) ∪
    tailCandidates entry period (fun phase => (orbit (entry + phase.val)).1)
      (fun phase => halt (orbit (entry + phase.val)).2) drift A B

theorem allCandidates_sound (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (drift : ℤ × ℤ)
    (decomposition : ∀ phase : Fin period, ∀ count : ℕ,
      orbit (entry + phase.val + period * count) =
        ((orbit (entry + phase.val)).1 + count • drift,
          (orbit (entry + phase.val)).2))
    (time : ℕ) (chosen : time ∈ allCandidates orbit halt A B entry period drift) :
    visit halt A B (orbit time) := by
  rcases Finset.mem_union.mp chosen with early | tail
  · exact (Finset.mem_filter.mp early).2
  · obtain ⟨phase, count, stamp, event⟩ :=
      tailCandidates_sound _ _ _ _ _ _ _ time tail
    rw [stamp, decomposition phase count]
    simpa [visit, nsmul_eq_mul] using event

/-- Every event is preceded by a member of the explicitly finite candidate set. -/
theorem allCandidates_before (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (positive : 0 < period) (drift : ℤ × ℤ)
    (decomposition : ∀ phase : Fin period, ∀ count : ℕ,
      orbit (entry + phase.val + period * count) =
        ((orbit (entry + phase.val)).1 + count • drift,
          (orbit (entry + phase.val)).2))
    (time : ℕ) (event : visit halt A B (orbit time)) :
    ∃ first ∈ allCandidates orbit halt A B entry period drift, first ≤ time := by
  by_cases early : time < entry
  · exact ⟨time, Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr early, event⟩), le_rfl⟩
  · let phase : Fin period := ⟨(time - entry) % period, Nat.mod_lt _ positive⟩
    let count := (time - entry) / period
    have stamp : entry + phase.val + period * count = time := by
      have divided := Nat.mod_add_div (time - entry) period
      dsimp only [phase, count]
      omega
    have phased : halt (orbit (entry + phase.val)).2 = true ∨
        (orbit (entry + phase.val)).1.1 + (count : ℤ) * drift.1 ∈ A ∨
        (orbit (entry + phase.val)).1.2 + (count : ℤ) * drift.2 ∈ B := by
      rw [← stamp, decomposition phase count] at event
      simpa [visit, nsmul_eq_mul] using event
    obtain ⟨first, chosen, before⟩ :=
      tailCandidates_before entry period (fun phase => (orbit (entry + phase.val)).1)
        (fun phase => halt (orbit (entry + phase.val)).2) drift A B phase count phased
    exact ⟨first, Finset.mem_union_right _ chosen, stamp ▸ before⟩

/-- The minimum of the computed candidates is the first event of the complete orbit. -/
theorem allCandidates_first (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (positive : 0 < period) (drift : ℤ × ℤ)
    (decomposition : ∀ phase : Fin period, ∀ count : ℕ,
      orbit (entry + phase.val + period * count) =
        ((orbit (entry + phase.val)).1 + count • drift,
          (orbit (entry + phase.val)).2))
    (nonempty : (allCandidates orbit halt A B entry period drift).Nonempty) :
    let first := (allCandidates orbit halt A B entry period drift).min' nonempty
    visit halt A B (orbit first) ∧
      ∀ time, visit halt A B (orbit time) → first ≤ time := by
  constructor
  · exact allCandidates_sound _ _ _ _ _ _ _ decomposition _ (Finset.min'_mem _ nonempty)
  · intro time event
    obtain ⟨candidate, chosen, before⟩ :=
      allCandidates_before orbit halt A B entry period positive drift decomposition time event
    exact (Finset.min'_le _ candidate chosen).trans before

/-- Finite integer arithmetic selects the first event or certifies no event. -/
def firstCandidate? (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (drift : ℤ × ℤ) : Option ℕ :=
  if nonempty : (allCandidates orbit halt A B entry period drift).Nonempty then
    some ((allCandidates orbit halt A B entry period drift).min' nonempty)
  else none

theorem firstCandidate?_some_iff (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (positive : 0 < period) (drift : ℤ × ℤ)
    (decomposition : ∀ phase : Fin period, ∀ count : ℕ,
      orbit (entry + phase.val + period * count) =
        ((orbit (entry + phase.val)).1 + count • drift,
          (orbit (entry + phase.val)).2))
    (time : ℕ) :
    firstCandidate? orbit halt A B entry period drift = some time ↔
      visit halt A B (orbit time) ∧
        ∀ earlier, visit halt A B (orbit earlier) → time ≤ earlier := by
  unfold firstCandidate?
  split
  · rename_i nonempty
    rw [Option.some.injEq]
    constructor
    · intro same
      subst time
      exact allCandidates_first orbit halt A B entry period positive drift decomposition nonempty
    · intro first
      have least :=
        allCandidates_first orbit halt A B entry period positive drift decomposition nonempty
      exact Nat.le_antisymm (least.2 time first.1) (first.2 _ least.1)
  · rename_i empty
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨event, _⟩
      obtain ⟨candidate, chosen, _⟩ :=
        allCandidates_before orbit halt A B entry period positive drift decomposition time event
      exact (empty ⟨candidate, chosen⟩).elim

theorem firstCandidate?_none_iff (orbit : ℕ → (ℤ × ℤ) × Q) (halt : Q → Bool)
    (A B : Finset ℤ) (entry period : ℕ) (positive : 0 < period) (drift : ℤ × ℤ)
    (decomposition : ∀ phase : Fin period, ∀ count : ℕ,
      orbit (entry + phase.val + period * count) =
        ((orbit (entry + phase.val)).1 + count • drift,
          (orbit (entry + phase.val)).2)) :
    firstCandidate? orbit halt A B entry period drift = none ↔
      ∀ time, ¬ visit halt A B (orbit time) := by
  unfold firstCandidate?
  split
  · rename_i nonempty
    constructor
    · intro impossible
      cases impossible
    · intro never
      have event :=
        (allCandidates_first orbit halt A B entry period positive drift decomposition nonempty).1
      exact (never _ event).elim
  · rename_i empty
    constructor
    · intro _ time event
      obtain ⟨candidate, chosen, _⟩ :=
        allCandidates_before orbit halt A B entry period positive drift decomposition time event
      exact empty ⟨candidate, chosen⟩
    · intro _
      rfl


theorem firstOutside_nonempty (exceptions : Finset ℕ) :
    ((Finset.range (exceptions.card + 1)).filter fun time => time ∉ exceptions).Nonempty := by
  have larger : exceptions.card < (Finset.range (exceptions.card + 1)).card := by simp
  obtain ⟨time, within, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
  exact ⟨time, Finset.mem_filter.mpr ⟨within, outside⟩⟩

/-- The least excluded time is found inside an explicit finite range. -/
def firstOutside (exceptions : Finset ℕ) : ℕ :=
  ((Finset.range (exceptions.card + 1)).filter fun time => time ∉ exceptions).min'
    (firstOutside_nonempty exceptions)

theorem firstOutside_spec (exceptions : Finset ℕ) :
    firstOutside exceptions ∉ exceptions ∧
      ∀ time, time ∉ exceptions → firstOutside exceptions ≤ time := by
  have chosen := Finset.min'_mem _ (firstOutside_nonempty exceptions)
  have within : firstOutside exceptions < exceptions.card + 1 :=
    Finset.mem_range.mp (Finset.mem_filter.mp chosen).1
  refine ⟨(Finset.mem_filter.mp chosen).2, ?_⟩
  intro time outside
  by_cases bounded : time < exceptions.card + 1
  · exact Finset.min'_le _ time (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bounded, outside⟩)
  · omega

def exceptionalCandidates (hit : ℕ → Prop) [DecidablePred hit] (exceptions : Finset ℕ) : Finset ℕ :=
  (insert (firstOutside exceptions) exceptions).filter hit

theorem exceptionalCandidates_sound (hit : ℕ → Prop) [DecidablePred hit]
    (exceptions : Finset ℕ) (time : ℕ) (chosen : time ∈ exceptionalCandidates hit exceptions) :
    hit time := (Finset.mem_filter.mp chosen).2

theorem exceptionalCandidates_before (hit : ℕ → Prop) [DecidablePred hit]
    (exceptions : Finset ℕ)
    (constantOff : ∀ first ∉ exceptions, ∀ second ∉ exceptions, hit first ↔ hit second)
    (time : ℕ) (event : hit time) :
    ∃ candidate ∈ exceptionalCandidates hit exceptions, candidate ≤ time := by
  by_cases exceptional : time ∈ exceptions
  · exact ⟨time, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem exceptional, event⟩, le_rfl⟩
  · have first := firstOutside_spec exceptions
    refine ⟨firstOutside exceptions, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩,
      first.2 time exceptional⟩
    exact (constantOff _ first.1 time exceptional).mpr event

private theorem exceptionalCandidates_first (hit : ℕ → Prop) [DecidablePred hit]
    (exceptions : Finset ℕ)
    (constantOff : ∀ first ∉ exceptions, ∀ second ∉ exceptions, hit first ↔ hit second)
    (nonempty : (exceptionalCandidates hit exceptions).Nonempty) :
    let first := (exceptionalCandidates hit exceptions).min' nonempty
    hit first ∧ ∀ time, hit time → first ≤ time := by
  constructor
  · exact exceptionalCandidates_sound hit exceptions _ (Finset.min'_mem _ nonempty)
  · intro time event
    obtain ⟨candidate, chosen, before⟩ := exceptionalCandidates_before hit exceptions constantOff time event
    exact (Finset.min'_le _ candidate chosen).trans before

/-- The algorithm takes finite exception data and the actual observable, without a proof oracle. -/
def exceptionalFirst? (hit : ℕ → Prop) [DecidablePred hit] (exceptions : Finset ℕ) : Option ℕ :=
  if nonempty : (exceptionalCandidates hit exceptions).Nonempty then
    some ((exceptionalCandidates hit exceptions).min' nonempty)
  else none

theorem exceptionalFirst?_some_iff (hit : ℕ → Prop) [DecidablePred hit]
    (exceptions : Finset ℕ)
    (constantOff : ∀ first ∉ exceptions, ∀ second ∉ exceptions, hit first ↔ hit second)
    (time : ℕ) :
    exceptionalFirst? hit exceptions = some time ↔ hit time ∧ ∀ earlier, hit earlier → time ≤ earlier := by
  unfold exceptionalFirst?
  split
  · rename_i nonempty
    rw [Option.some.injEq]
    constructor
    · intro same
      subst time
      exact exceptionalCandidates_first hit exceptions constantOff nonempty
    · intro first
      have least := exceptionalCandidates_first hit exceptions constantOff nonempty
      exact Nat.le_antisymm (least.2 time first.1) (first.2 _ least.1)
  · rename_i empty
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨event, _⟩
      obtain ⟨candidate, chosen, _⟩ := exceptionalCandidates_before hit exceptions constantOff time event
      exact (empty ⟨candidate, chosen⟩).elim

theorem exceptionalFirst?_none_iff (hit : ℕ → Prop) [DecidablePred hit]
    (exceptions : Finset ℕ)
    (constantOff : ∀ first ∉ exceptions, ∀ second ∉ exceptions, hit first ↔ hit second) :
    exceptionalFirst? hit exceptions = none ↔ ∀ time, ¬ hit time := by
  unfold exceptionalFirst?
  split
  · rename_i nonempty
    constructor
    · intro impossible
      cases impossible
    · intro never
      exact (never _ (exceptionalCandidates_first hit exceptions constantOff nonempty).1).elim
  · rename_i empty
    constructor
    · intro _ time event
      obtain ⟨candidate, chosen, _⟩ := exceptionalCandidates_before hit exceptions constantOff time event
      exact empty ⟨candidate, chosen⟩
    · intro _
      rfl

end Monodromy.Research.Returns

namespace Monodromy.Research.FiniteDrift

variable {Q : Type*}

abbrev Memory := ℤ × ℤ

def step (turn : Q → Q) (jump : Q → Memory) (state : Memory × Q) : Memory × Q :=
  (state.1 + jump state.2, turn state.2)

theorem iterate_control (turn : Q → Q) (jump : Q → Memory)
    (rounds : ℕ) (state : Memory × Q) :
    ((step turn jump)^[rounds] state).2 = (turn^[rounds]) state.2 :=
  (show Function.Semiconj (Prod.snd : Memory × Q → Q) (step turn jump) turn
    from fun _ => rfl).iterate_right rounds state

theorem iterate_add_memory (turn : Q → Q) (jump : Q → Memory)
    (rounds : ℕ) (state : Memory × Q) (amount : Memory) :
    ((step turn jump)^[rounds]) (state.1 + amount, state.2) =
      (((step turn jump)^[rounds] state).1 + amount,
        ((step turn jump)^[rounds] state).2) := by
  have commutes : Function.Commute (step turn jump)
      (fun state : Memory × Q => (state.1 + amount, state.2)) := by
    intro state
    simp [step, add_left_comm, add_comm]
  exact commutes.iterate_left rounds state

/-- A repeated finite control gives a common vector displacement at every phase. -/
theorem iterate_lasso (turn : Q → Q) (jump : Q → Memory)
    (state : Memory × Q) (start period : ℕ)
    (repeated : (turn^[start + period]) state.2 = (turn^[start]) state.2)
    (phase blocks : ℕ) :
    ((step turn jump)^[start + phase + period * blocks]) state =
      (((step turn jump)^[start + phase] state).1 + blocks •
          (((step turn jump)^[start + period] state).1 -
            ((step turn jump)^[start] state).1),
        (turn^[start + phase]) state.2) := by
  let base := ((step turn jump)^[start]) state
  let displacement := ((step turn jump)^[start + period] state).1 - base.1
  have cycle : ((step turn jump)^[period]) base =
      (base.1 + displacement, base.2) := by
    have joined : ((step turn jump)^[period]) base =
        ((step turn jump)^[start + period]) state := by
      dsimp only [base]
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [joined]
    apply Prod.ext
    · dsimp only [displacement]
      abel
    · simpa only [base, iterate_control] using repeated
  have cycles (count : ℕ) : ((step turn jump)^[period * count]) base =
      (base.1 + count • displacement, base.2) := by
    induction count with
    | zero => simp
    | succ count previous =>
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, previous,
          iterate_add_memory, cycle]
        simp only [succ_nsmul]
        congr 1
        abel
  have shifted_phase : ((step turn jump)^[phase]) base =
      ((step turn jump)^[start + phase]) state := by
    dsimp only [base]
    rw [← Function.iterate_add_apply, Nat.add_comm]
  rw [show start + phase + period * blocks = phase + (period * blocks + start) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, cycles,
    iterate_add_memory, shifted_phase, iterate_control]

/-- The first card(Q)+1 observations contain an effectively searchable lasso. -/
theorem exists_bounded_lasso [Fintype Q] (turn : Q → Q) (root : Q) :
    ∃ start period : ℕ, start < Fintype.card Q ∧ 0 < period ∧
      start + period ≤ Fintype.card Q ∧
      (turn^[start + period]) root = (turn^[start]) root := by
  obtain ⟨first, second, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun index : Fin (Fintype.card Q + 1) => (turn^[index.val]) root) (by simp)
  have ordered_pair (first second : Fin (Fintype.card Q + 1))
      (ordered : first.val < second.val)
      (same : (turn^[first.val]) root = (turn^[second.val]) root) :
      ∃ start period : ℕ, start < Fintype.card Q ∧ 0 < period ∧
        start + period ≤ Fintype.card Q ∧
        (turn^[start + period]) root = (turn^[start]) root := by
    refine ⟨first.val, second.val - first.val, by omega, by omega, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt ordered)] using same.symm
  have different : first.val ≠ second.val := fun equal => distinct (Fin.ext equal)
  rcases lt_or_gt_of_ne different with before | after
  · exact ordered_pair first second before same
  · exact ordered_pair second first after same.symm

/-- Bounded search returns the preperiod and the positive period. -/
def lasso? [Fintype Q] [DecidableEq Q] (turn : Q → Q) (root : Q) : Option (ℕ × ℕ) :=
  (((List.range (Fintype.card Q + 1)) ×ˢ (List.range (Fintype.card Q + 1))).find?
    (fun pair => decide (pair.1 < pair.2 ∧ (turn^[pair.1]) root = (turn^[pair.2]) root))).map
      (fun pair => (pair.1, pair.2 - pair.1))

theorem lasso?_spec [Fintype Q] [DecidableEq Q] (turn : Q → Q) (root : Q)
    {result : ℕ × ℕ} (found : lasso? turn root = some result) :
    result.1 < Fintype.card Q ∧ 0 < result.2 ∧ result.1 + result.2 ≤ Fintype.card Q ∧
      (turn^[result.1 + result.2]) root = (turn^[result.1]) root := by
  unfold lasso? at found
  rcases Option.map_eq_some_iff.mp found with ⟨⟨first, second⟩, chosen, rfl⟩
  have member := List.mem_of_find?_eq_some chosen
  have tested := List.find?_some chosen
  simp only [List.mem_product, List.mem_range] at member
  simp only [decide_eq_true_eq] at tested
  refine ⟨by omega, by omega, by omega, ?_⟩
  simpa only [Nat.add_sub_of_le (Nat.le_of_lt tested.1)] using tested.2.symm

theorem lasso?_isSome [Fintype Q] [DecidableEq Q] (turn : Q → Q) (root : Q) :
    (lasso? turn root).isSome := by
  obtain ⟨start, period, bounded, positive, within, repeated⟩ := exists_bounded_lasso turn root
  simp only [lasso?, Option.isSome_map, List.find?_isSome]
  refine ⟨(start, start + period), ?_, ?_⟩
  · simp only [List.mem_product, List.mem_range]
    omega
  · simp only [decide_eq_true_eq]
    exact ⟨by omega, repeated.symm⟩

end Monodromy.Research.FiniteDrift

namespace Monodromy.Research.Returns

open CoupledContinuation NativeWords

variable {degree : ℕ} [NeZero degree]

abbrev State (degree : ℕ) := (ℤ × ℤ) × Fin degree

def observe (labels : Labels) : State degree :=
  (labels.1, CoupledContinuation.Program.indexInt degree labels)

/-- The original selected word, evaluated on a representative of the root. -/
def next (program : CoupledContinuation.Program degree) (state : State degree) : State degree :=
  observe (Word.evalInt (program.table state.2) (state.1, state.2.val))

def stop (program : CoupledContinuation.Program degree) (state : State degree) : Bool :=
  program.stop state.2

theorem observe_next (program : CoupledContinuation.Program degree) (labels : Labels) :
    observe (program.nextInt labels) = next program (observe labels) := by
  apply Prod.ext
  · simp only [observe, next, CoupledContinuation.Program.nextInt, evalInt_memories]
  · exact NativeWords.Program.quotientAt_closed program labels

/-- The exact observation retains the complete lower result and stopping. -/
theorem eval_projection (program : CoupledContinuation.Program degree) (labels : Labels) :
    StateTransition.eval (Observation.stopped (next program) (stop program)) (observe labels) =
      observe <$> program.evalInt labels :=
  Observation.observed_eval observe program.nextInt (next program) (stop program)
    (observe_next program) labels

theorem native_dom (program : CoupledContinuation.Program degree) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program))
        (observe labels)).Dom := by
  rw [CoupledContinuation.Program.eval_dom_prepareInt, eval_projection program labels]
  rfl

/-- Net probe lines of nonstopping rows, computed from the original words. -/
def leftEvents (program : CoupledContinuation.Program degree) : Finset ℤ :=
  Finset.univ.biUnion fun index =>
    if program.stop index then ∅ else leftSupport (program.table index)

def rightEvents (program : CoupledContinuation.Program degree) : Finset ℤ :=
  Finset.univ.biUnion fun index =>
    if program.stop index then ∅ else rightSupport (program.table index)

def event (program : CoupledContinuation.Program degree) (state : State degree) : Bool :=
  decide (state.1.1 ∈ leftEvents program ∨ state.1.2 ∈ rightEvents program)

omit [NeZero degree] in
theorem event_false_iff (program : CoupledContinuation.Program degree) (state : State degree) :
    event program state = false ↔
      state.1.1 ∉ leftEvents program ∧ state.1.2 ∉ rightEvents program := by
  simp [event]

omit [NeZero degree] in
/-- The selected path has no conditional upper contribution off these lines. -/
theorem outside_profiles (program : CoupledContinuation.Program degree) (state : State degree)
    (running : stop program state = false) (outside : event program state = false) :
    (normalForm (program.table state.2)).leftProfile state.1.1 = 0 ∧
      (normalForm (program.table state.2)).rightProfile state.1.2 = 0 := by
  have absent := (event_false_iff program state).mp outside
  constructor
  · by_contra probed
    apply absent.1
    apply Finset.mem_biUnion.mpr
    refine ⟨state.2, Finset.mem_univ _, ?_⟩
    simpa [leftSupport_eq, Finsupp.mem_support_iff, show program.stop state.2 = false from running]
      using probed
  · by_contra probed
    apply absent.2
    apply Finset.mem_biUnion.mpr
    refine ⟨state.2, Finset.mem_univ _, ?_⟩
    simpa [rightSupport_eq, Finsupp.mem_support_iff, show program.stop state.2 = false from running]
      using probed

def displacement (program : CoupledContinuation.Program degree) (index : Fin degree) : ℤ × ℤ :=
  (Word.evalInt (program.table index) 0).1

def farTurn (program : CoupledContinuation.Program degree) (index : Fin degree) : Fin degree :=
  CoupledContinuation.Program.indexInt degree
    ((0, 0), (index.val : ℤ) + controlOffset (program.table index))

/-- An analysis map valid until the next probe line or stopping root. -/
def farNext (program : CoupledContinuation.Program degree) (state : State degree) : State degree :=
  ((state.1.1 + (displacement program state.2).1,
    state.1.2 + (displacement program state.2).2), farTurn program state.2)

/-- An explicit bounded search in the far finite-control table. -/
def lasso (program : CoupledContinuation.Program degree) (state : State degree) : ℕ × ℕ :=
  (FiniteDrift.lasso? (farTurn program) state.2).get
    (FiniteDrift.lasso?_isSome (farTurn program) state.2)

theorem lasso_spec (program : CoupledContinuation.Program degree) (state : State degree) :
    (lasso program state).1 < degree ∧ 0 < (lasso program state).2 ∧
      (lasso program state).1 + (lasso program state).2 ≤ degree ∧
      ((farTurn program)^[(lasso program state).1 + (lasso program state).2]) state.2 =
        ((farTurn program)^[(lasso program state).1]) state.2 := by
  have found : FiniteDrift.lasso? (farTurn program) state.2 = some (lasso program state) :=
    (Option.some_get (FiniteDrift.lasso?_isSome (farTurn program) state.2)).symm
  simpa only [Fintype.card_fin] using FiniteDrift.lasso?_spec (farTurn program) state.2 found

def cycleDrift (program : CoupledContinuation.Program degree) (state : State degree) : ℤ × ℤ :=
  (((farNext program)^[(lasso program state).1 + (lasso program state).2]) state).1 -
    (((farNext program)^[(lasso program state).1]) state).1

/-- Every periodic phase is an integer arithmetic progression in the deck lattice. -/
theorem far_decomposition (program : CoupledContinuation.Program degree) (state : State degree)
    (phase : Fin (lasso program state).2) (count : ℕ) :
    ((farNext program)^[(lasso program state).1 + phase.val +
      (lasso program state).2 * count]) state =
      ((((farNext program)^[(lasso program state).1 + phase.val]) state).1 +
          count • cycleDrift program state,
        (((farNext program)^[(lasso program state).1 + phase.val]) state).2) := by
  have formula := FiniteDrift.iterate_lasso (farTurn program) (displacement program) state
    (lasso program state).1 (lasso program state).2
    (lasso_spec program state).2.2.2 phase.val count
  have control := FiniteDrift.iterate_control (farTurn program) (displacement program)
    ((lasso program state).1 + phase.val) state
  change (((farNext program)^[(lasso program state).1 + phase.val]) state).2 = _ at control
  have same : FiniteDrift.step (farTurn program) (displacement program) = farNext program := by
    funext state
    rfl
  simpa only [same, cycleDrift, ← control] using formula

theorem far_orbit_line (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (parameter : ℤ) (rounds : ℕ) :
    ((farNext program)^[rounds]) (point + parameter • direction, root) =
      ((((farNext program)^[rounds]) (point, root)).1 + parameter • direction,
        (((farNext program)^[rounds]) (point, root)).2) :=
  FiniteDrift.iterate_add_memory (farTurn program) (displacement program)
    rounds (point, root) (parameter • direction)

theorem lasso_line (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (parameter : ℤ) :
    lasso program (point + parameter • direction, root) = lasso program (point, root) := rfl

theorem cycleDrift_line (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (parameter : ℤ) :
    cycleDrift program (point + parameter • direction, root) =
      cycleDrift program (point, root) := by
  simp only [cycleDrift, lasso_line, far_orbit_line]
  abel

/-- Each root fiber of this explicit observation has the same affine memory update. -/
theorem next_on_line (program : CoupledContinuation.Program degree)
    (point direction : ℤ × ℤ) (root : Fin degree) (parameter : ℤ) :
    next program (point + parameter • direction, root) =
      (point + displacement program root + parameter • direction,
        CoupledContinuation.Program.indexInt degree
          ((0, 0), (root.val : ℤ) + controlOffset (program.table root) +
            leftRead (program.table root) (point + parameter • direction).1 +
            rightRead (program.table root) (point + parameter • direction).2)) := by
  apply Prod.ext
  · apply Prod.ext <;> simp [next, observe, displacement, evalInt_memories] <;> ring
  · apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
    change ((Word.evalInt (program.table root)
      (point + parameter • direction, root.val)).2) % (degree : ℤ) =
        ((root.val : ℤ) + controlOffset (program.table root) +
          leftRead (program.table root) (point + parameter • direction).1 +
          rightRead (program.table root) (point + parameter • direction).2) % (degree : ℤ)
    rw [← normalForm_eval, controlOffset_eq, leftRead_eq, rightRead_eq]
    rfl


theorem next_eq_far (program : CoupledContinuation.Program degree) (state : State degree)
    (running : stop program state = false) (outside : event program state = false) :
    next program state = farNext program state := by
  have profiles := outside_profiles program state running outside
  apply Prod.ext
  · simp [next, observe, farNext, displacement, evalInt_memories]
  · change CoupledContinuation.Program.indexInt degree
      (Word.evalInt (program.table state.2) (state.1, state.2.val)) =
        CoupledContinuation.Program.indexInt degree
          ((0, 0), (state.2.val : ℤ) + controlOffset (program.table state.2))
    apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
    rw [← normalForm_eval, controlOffset_eq]
    simp [Form.eval, profiles.1, profiles.2]

/-- Until the first event, the finite-control translation is the actual orbit. -/
theorem iterate_eq_far (program : CoupledContinuation.Program degree) (state : State degree)
    (rounds : ℕ)
    (clear : ∀ index < rounds,
      stop program ((farNext program)^[index] state) = false ∧
        event program ((farNext program)^[index] state) = false) :
    (next program)^[rounds] state = (farNext program)^[rounds] state := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
    have before := previous (fun index bounded => clear index (by omega))
    rw [Function.iterate_succ_apply', before, Function.iterate_succ_apply']
    exact next_eq_far program _ (clear rounds (by omega)).1 (clear rounds (by omega)).2

/-- Finite arithmetic decides the first event of the far analysis orbit. -/
def firstFar (program : CoupledContinuation.Program degree) (state : State degree) : Option ℕ :=
  firstCandidate? (fun time => ((farNext program)^[time]) state) program.stop
    (leftEvents program) (rightEvents program) (lasso program state).1 (lasso program state).2
    (cycleDrift program state)

omit [NeZero degree] in
private theorem visit_iff (program : CoupledContinuation.Program degree) (state : State degree) :
    visit program.stop (leftEvents program) (rightEvents program) state ↔
      stop program state = true ∨ event program state = true := by
  simp [visit, stop, event]

omit [NeZero degree] in
private theorem clear_of_no_visit (program : CoupledContinuation.Program degree)
    (state : State degree)
    (absent : ¬ visit program.stop (leftEvents program) (rightEvents program) state) :
    stop program state = false ∧ event program state = false := by
  have clear := not_or.mp ((visit_iff program state).not.mp absent)
  exact ⟨Bool.eq_false_iff.mpr clear.1, Bool.eq_false_iff.mpr clear.2⟩

theorem firstFar_first (program : CoupledContinuation.Program degree) (state : State degree)
    {time : ℕ} (found : firstFar program state = some time) :
    (stop program (((farNext program)^[time]) state) = true ∨
      event program (((farNext program)^[time]) state) = true) ∧
    ∀ earlier < time,
      stop program (((farNext program)^[earlier]) state) = false ∧
        event program (((farNext program)^[earlier]) state) = false := by
  obtain ⟨hits, least⟩ := (firstCandidate?_some_iff
    (fun rounds => ((farNext program)^[rounds]) state) program.stop
    (leftEvents program) (rightEvents program) (lasso program state).1 (lasso program state).2
    (lasso_spec program state).2.1 (cycleDrift program state) (far_decomposition program state)
    time).mp found
  refine ⟨(visit_iff program _).mp hits, ?_⟩
  intro earlier before
  apply clear_of_no_visit program
  intro alleged
  exact Nat.not_le_of_lt before (least earlier alleged)

theorem firstFar_none_clear (program : CoupledContinuation.Program degree)
    (state : State degree) (absent : firstFar program state = none) :
    ∀ time, stop program (((farNext program)^[time]) state) = false ∧
      event program (((farNext program)^[time]) state) = false := by
  have never := (firstCandidate?_none_iff
    (fun rounds => ((farNext program)^[rounds]) state) program.stop
    (leftEvents program) (rightEvents program) (lasso program state).1 (lasso program state).2
    (lasso_spec program state).2.1 (cycleDrift program state)
    (far_decomposition program state)).mp absent
  exact fun time => clear_of_no_visit program _ (never time)

/-- An analysis algorithm for the existing execution. `none` certifies an
event-free divergent tail; it never denotes a halting machine instruction.
A stopped input returns time zero; every other successful result advances
at least one actual word. This function is not used by path generation. -/
def nextEvent (program : CoupledContinuation.Program degree) (state : State degree) :
    Option (ℕ × State degree) :=
  if stop program state then some (0, state)
  else (firstFar program (next program state)).map fun time =>
    (time + 1, ((farNext program)^[time]) (next program state))

/-- Every computed event is the first positive event of the actual word orbit,
with the original time-zero stopping convention. -/
theorem nextEvent_sound (program : CoupledContinuation.Program degree) (state : State degree)
    {time : ℕ} {target : State degree} (found : nextEvent program state = some (time, target)) :
    target = ((next program)^[time]) state ∧
      (stop program target = true ∨ event program target = true) ∧
      ∀ earlier, 0 < earlier → earlier < time →
        stop program (((next program)^[earlier]) state) = false ∧
          event program (((next program)^[earlier]) state) = false := by
  unfold nextEvent at found
  split_ifs at found with done
  · cases Option.some.inj found
    exact ⟨rfl, Or.inl done, fun earlier positive before => by omega⟩
  · obtain ⟨rounds, chosen, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have first := firstFar_first program (next program state) chosen
    have agrees := iterate_eq_far program (next program state) rounds first.2
    refine ⟨?_, first.1, ?_⟩
    · rw [Function.iterate_succ_apply, agrees]
    · intro earlier positive before
      have preceding : earlier - 1 < rounds := by omega
      have safe := first.2 (earlier - 1) preceding
      have atEarlier := iterate_eq_far program (next program state) (earlier - 1)
        (fun index bounded => first.2 index (lt_trans bounded preceding))
      have stamp : earlier - 1 + 1 = earlier := by omega
      have sameOrbit : ((next program)^[earlier]) state =
          ((farNext program)^[earlier - 1]) (next program state) := by
        conv_lhs => rw [← stamp, Function.iterate_succ_apply]
        exact atEarlier
      rw [sameOrbit]
      exact safe

/-- Failure excludes every later probe and every later stopping root. -/
theorem nextEvent_none_clear (program : CoupledContinuation.Program degree) (state : State degree)
    (absent : nextEvent program state = none) :
    stop program state = false ∧ ∀ time, 0 < time →
      stop program (((next program)^[time]) state) = false ∧
        event program (((next program)^[time]) state) = false := by
  by_cases done : stop program state = true
  · simp [nextEvent, done] at absent
  · have failed : firstFar program (next program state) = none := by
      simpa [nextEvent, done] using absent
    have clear := firstFar_none_clear program (next program state) failed
    refine ⟨Bool.eq_false_iff.mpr done, ?_⟩
    intro time positive
    have agrees := iterate_eq_far program (next program state) (time - 1)
      (fun index _ => clear index)
    have stamp : time - 1 + 1 = time := by omega
    have sameOrbit : ((next program)^[time]) state =
        ((farNext program)^[time - 1]) (next program state) := by
      conv_lhs => rw [← stamp, Function.iterate_succ_apply]
      exact agrees
    rw [sameOrbit]
    exact clear (time - 1)

theorem nextEvent_none_iff (program : CoupledContinuation.Program degree) (state : State degree) :
    nextEvent program state = none ↔ stop program state = false ∧ ∀ time, 0 < time →
      stop program (((next program)^[time]) state) = false ∧
        event program (((next program)^[time]) state) = false := by
  constructor
  · exact nextEvent_none_clear program state
  · rintro ⟨running, quiet⟩
    cases result : nextEvent program state with
    | none => rfl
    | some pair =>
      have positive : 0 < pair.1 := by
        have mapped : (firstFar program (next program state)).map
            (fun time => (time + 1, ((farNext program)^[time]) (next program state))) = some pair := by
          simpa [nextEvent, running] using result
        obtain ⟨time, _, stamp⟩ := Option.map_eq_some_iff.mp mapped
        have same := congrArg Prod.fst stamp
        change time + 1 = pair.1 at same
        omega
      have sound := nextEvent_sound program state result
      have clear : stop program pair.2 = false ∧ event program pair.2 = false := by
        rw [sound.1]
        exact quiet pair.1 positive
      rcases sound.2.1 with halted | probed
      · exact False.elim (Bool.noConfusion (clear.1.symm.trans halted))
      · exact False.elim (Bool.noConfusion (clear.2.symm.trans probed))

/-- Every word counted before the returned event is enabled by the original
stopping rule, including the initial word. -/
theorem nextEvent_before (program : CoupledContinuation.Program degree) (state : State degree)
    {time : ℕ} {target : State degree} (found : nextEvent program state = some (time, target)) :
    ∀ earlier < time, stop program (((next program)^[earlier]) state) = false := by
  intro earlier before
  by_cases initial : earlier = 0
  · subst earlier
    apply Bool.eq_false_iff.mpr
    intro done
    change stop program state = true at done
    have immediate := found
    rw [nextEvent, ite_eq_left done] at immediate
    have forced := Option.some.inj immediate
    have zero := congrArg Prod.fst forced
    change 0 = time at zero
    omega
  · exact ((nextEvent_sound program state found).2.2 earlier (by omega) before).1

theorem nextEvent_none_diverges (program : CoupledContinuation.Program degree) (labels : Labels)
    (absent : nextEvent program (observe labels) = none) :
    ¬ (program.eval (Labels.prepare labels)).Dom := by
  have clear := nextEvent_none_clear program (observe labels) absent
  rw [native_dom, Observation.stopped_dom_iff]
  rintro ⟨time, finished⟩
  cases time with
  | zero => exact Bool.noConfusion (clear.1.symm.trans finished)
  | succ time => exact Bool.noConfusion ((clear.2 (time + 1) (by omega)).1.symm.trans finished)

/-- The computed shadow endpoint is observed at the actual covering transport
endpoint. The full upper branch is retained by that original execution. -/
theorem nextEvent_native (program : CoupledContinuation.Program degree) (labels : Labels)
    {time : ℕ} {target : State degree}
    (found : nextEvent program (observe labels) = some (time, target)) :
    ((program.advance^[time]) (Labels.prepare labels) =
      Labels.prepare ((program.nextInt^[time]) labels)) ∧
      observe ((program.nextInt^[time]) labels) = target := by
  have lifts : Function.Semiconj Labels.prepare program.nextInt program.advance :=
    fun labels => (CoupledContinuation.Program.advance_prepareInt program labels).symm
  have roots : Function.Semiconj observe program.nextInt (next program) := observe_next program
  exact ⟨(lifts.iterate_right time labels).symm,
    (roots.iterate_right time labels).trans (nextEvent_sound program (observe labels) found).1.symm⟩

/-- A safe finite word prefix reaches its complete lifted endpoint under the original stopping rule. -/
theorem native_reaches_of_safe (program : CoupledContinuation.Program degree) (labels : Labels)
    (time : ℕ)
    (safe : ∀ earlier < time, stop program (((next program)^[earlier]) (observe labels)) = false) :
    StateTransition.Reaches program.step (Labels.prepare labels)
      (Labels.prepare ((program.nextInt^[time]) labels)) := by
  have roots : Function.Semiconj observe program.nextInt (next program) := observe_next program
  have reaches : ∀ count ≤ time, StateTransition.Reaches program.step (Labels.prepare labels)
      (Labels.prepare ((program.nextInt^[count]) labels)) := by
    intro count
    induction count with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ count previous =>
      intro within
      have old := previous (by omega)
      have running : program.haltInt ((program.nextInt^[count]) labels) = false := by
        change stop program (observe ((program.nextInt^[count]) labels)) = false
        rw [roots.iterate_right count labels]
        exact safe count (by omega)
      apply old.trans
      apply Relation.ReflTransGen.single
      simp [CoupledContinuation.Program.step_prepareInt, CoupledContinuation.Program.stepInt,
        running, Function.iterate_succ_apply']
  exact reaches time le_rfl


/-- The endpoint is reached by the original stopped execution, with its full
branch state, rather than by a hypothetical continuation past a halt. -/
theorem nextEvent_native_reaches (program : CoupledContinuation.Program degree) (labels : Labels)
    {time : ℕ} {target : State degree}
    (found : nextEvent program (observe labels) = some (time, target)) :
    StateTransition.Reaches program.step (Labels.prepare labels)
      (Labels.prepare ((program.nextInt^[time]) labels)) :=
  native_reaches_of_safe program labels time (nextEvent_before program (observe labels) found)

end Monodromy.Research.Returns

namespace Monodromy.Research.ReturnWitness

open CoupledContinuation Returns

def program : CoupledContinuation.Program 4 where
  table := fun root => match root.val with
    | 0 => [(.left, true), (.right, false), (.right, false), (.zeroLeft, false)]
    | 1 => [(.right, true), (.right, true), (.left, false), (.zeroRight, false)]
    | 2 => [(.left, true), (.zeroLeft, false), (.zeroLeft, false), (.zeroLeft, false),
        (.control, true), (.control, true)]
    | _ => []
  stop := fun root => root.val == 3

def H (root : Fin 4) (value : ℤ) : State 4 := ((value, 2), root)

def V (root : Fin 4) (value : ℤ) : State 4 := ((1, value), root)

example : nextEvent program (H 0 12) = some (11, V 0 24) := by decide

example : nextEvent program (V 0 24) = some (2, V 1 24) := by decide

example : nextEvent program (V 1 24) = some (11, H 1 12) := by decide

example : nextEvent program (H 1 12) = some (3, H 0 11) := by decide

example : nextEvent program (V 1 25) = none := by decide

example : nextEvent program (V 2 24) = some (1, (((0, 24), 3) : State 4)) := by decide

end Monodromy.Research.ReturnWitness

namespace Monodromy.Research.FiniteDrift

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The finite root orbit is searched independently of memory or stopping behavior. -/
def orbitLasso (turn : Q → Q) (root : Q) : ℕ × ℕ :=
  (lasso? turn root).get (lasso?_isSome turn root)

theorem orbitLasso_spec (turn : Q → Q) (root : Q) :
    (orbitLasso turn root).1 < Fintype.card Q ∧ 0 < (orbitLasso turn root).2 ∧
      (orbitLasso turn root).1 + (orbitLasso turn root).2 ≤ Fintype.card Q ∧
        (turn^[(orbitLasso turn root).1 + (orbitLasso turn root).2]) root =
          (turn^[(orbitLasso turn root).1]) root :=
  lasso?_spec turn root (Option.some_get (lasso?_isSome turn root)).symm

/-- A computable common multiple of the eventual periods of all finite roots. -/
def commonPeriod (turn : Q → Q) : ℕ :=
  ∏ root : Q, (orbitLasso turn root).2

theorem commonPeriod_pos (turn : Q → Q) : 0 < commonPeriod turn :=
  Finset.prod_pos fun root _ => (orbitLasso_spec turn root).2.1

/-- After card(Q) steps every root lies on a cycle of this common period. -/
theorem settled_periodic (turn : Q → Q) (root : Q) :
    (turn^[Fintype.card Q + commonPeriod turn]) root = (turn^[Fintype.card Q]) root := by
  let start := (orbitLasso turn root).1
  let period := (orbitLasso turn root).2
  have data := orbitLasso_spec turn root
  have before : start ≤ Fintype.card Q := by dsimp [start]; omega
  have cycle : Function.IsPeriodicPt turn period ((turn^[start]) root) := by
    change (turn^[period]) ((turn^[start]) root) = (turn^[start]) root
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact data.2.2.2
  have at_end : Function.IsPeriodicPt turn period ((turn^[Fintype.card Q]) root) := by
    have later := cycle.apply_iterate (Fintype.card Q - start)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel before] at later
    exact later
  have divides : period ∣ commonPeriod turn :=
    Finset.dvd_prod_of_mem (fun value => (orbitLasso turn value).2) (by simp)
  have repeats := at_end.trans_dvd divides
  change (turn^[commonPeriod turn]) ((turn^[Fintype.card Q]) root) = _ at repeats
  rw [← Function.iterate_add_apply, Nat.add_comm] at repeats
  exact repeats

end Monodromy.Research.FiniteDrift

namespace Monodromy.Research.FiniteDrift

open scoped BigOperators

variable {Q : Type*}

def prefixWeight (turn : Q → Q) (weight : Q → ℤ) (rounds : ℕ) (root : Q) : ℤ :=
  ∑ index ∈ Finset.range rounds, weight ((turn^[index]) root)

theorem prefixWeight_add (turn : Q → Q) (weight : Q → ℤ) (first second : ℕ) (root : Q) :
    prefixWeight turn weight (first + second) root = prefixWeight turn weight first root +
      prefixWeight turn weight second ((turn^[first]) root) := by
  unfold prefixWeight
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  congr 1
  rw [← Function.iterate_add_apply, Nat.add_comm]

theorem prefixWeight_shift (turn : Q → Q) (weight : Q → ℤ) (rounds : ℕ) (root : Q) :
    prefixWeight turn weight rounds (turn root) =
      prefixWeight turn weight (rounds + 1) root - weight root := by
  unfold prefixWeight
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, add_sub_cancel_right]

theorem prefixWeight_window_shift (turn : Q → Q) (weight : Q → ℤ)
    (start period : ℕ) (root : Q)
    (closed : prefixWeight turn weight (start + period) root = prefixWeight turn weight start root) :
    (∑ index ∈ Finset.range period, prefixWeight turn weight (start + index) (turn root)) =
      (∑ index ∈ Finset.range period, prefixWeight turn weight (start + index) root) -
        (period : ℤ) * weight root := by
  have window :
      (∑ index ∈ Finset.range period, prefixWeight turn weight (start + index + 1) root) =
        ∑ index ∈ Finset.range period, prefixWeight turn weight (start + index) root := by
    apply sub_eq_zero.mp
    simpa only [Finset.sum_sub_distrib, Nat.add_assoc, Nat.add_zero, closed, sub_self] using
      Finset.sum_range_sub (fun index => prefixWeight turn weight (start + index) root) period
  calc
    _ = (∑ index ∈ Finset.range period, prefixWeight turn weight (start + index + 1) root) -
        (period : ℤ) * weight root := by
      simp only [prefixWeight_shift, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    _ = _ := by rw [window]

def averagedPotential (turn : Q → Q) (weight : Q → ℤ) (start period : ℕ) (root : Q) : ℤ :=
  (-(∑ index ∈ Finset.range period, prefixWeight turn weight (start + index) root)) / (period : ℤ)

/-- The finite integer average is an exact potential, including negative weights. -/
theorem averagedPotential_coboundary (turn : Q → Q) (weight : Q → ℤ)
    (start period : ℕ) (positive : 0 < period)
    (closed : ∀ root, prefixWeight turn weight (start + period) root = prefixWeight turn weight start root)
    (root : Q) :
    averagedPotential turn weight start period (turn root) -
      averagedPotential turn weight start period root = weight root := by
  let total := ∑ index ∈ Finset.range period, prefixWeight turn weight (start + index) root
  have nonzero : (period : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  unfold averagedPotential
  rw [prefixWeight_window_shift turn weight start period root (closed root)]
  change (-(total - (period : ℤ) * weight root)) / (period : ℤ) - (-total) / (period : ℤ) = weight root
  rw [show -(total - (period : ℤ) * weight root) = -total + weight root * (period : ℤ) by ring,
    Int.add_mul_ediv_right _ _ nonzero]
  omega


/-- All closed finite-root paths have zero weight. -/
def CycleZero (turn : Q → Q) (weight : Q → ℤ) : Prop :=
  ∀ root rounds, (turn^[rounds]) root = root → prefixWeight turn weight rounds root = 0

theorem prefixWeight_coboundary (turn : Q → Q) (weight potential : Q → ℤ)
    (rows : ∀ root, weight root = potential (turn root) - potential root)
    (rounds : ℕ) (root : Q) :
    prefixWeight turn weight rounds root = potential ((turn^[rounds]) root) - potential root := by
  induction rounds with
  | zero => simp [prefixWeight]
  | succ rounds previous =>
    change (∑ index ∈ Finset.range (rounds + 1), weight ((turn^[index]) root)) = _
    rw [Finset.sum_range_succ]
    change prefixWeight turn weight rounds root + weight ((turn^[rounds]) root) = _
    rw [previous, rows, Function.iterate_succ_apply']
    omega

theorem cycleZero_of_coboundary (turn : Q → Q) (weight potential : Q → ℤ)
    (rows : ∀ root, weight root = potential (turn root) - potential root) :
    CycleZero turn weight := by
  intro root rounds closed
  rw [prefixWeight_coboundary turn weight potential rows, closed, sub_self]

variable [Fintype Q] [DecidableEq Q]

theorem zero_window (turn : Q → Q) (weight : Q → ℤ) (cycles : CycleZero turn weight)
    (root : Q) :
    prefixWeight turn weight (Fintype.card Q + commonPeriod turn) root =
      prefixWeight turn weight (Fintype.card Q) root := by
  have closed : (turn^[commonPeriod turn]) ((turn^[Fintype.card Q]) root) =
      (turn^[Fintype.card Q]) root := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact settled_periodic turn root
  have zero := cycles ((turn^[Fintype.card Q]) root) (commonPeriod turn) closed
  rw [prefixWeight_add, zero, add_zero]

/-- A finite arithmetic construction, with no selected component anchor. -/
def cyclePotential (turn : Q → Q) (weight : Q → ℤ) : Q → ℤ :=
  averagedPotential turn weight (Fintype.card Q) (commonPeriod turn)

theorem cyclePotential_spec (turn : Q → Q) (weight : Q → ℤ) (cycles : CycleZero turn weight)
    (root : Q) :
    weight root = cyclePotential turn weight (turn root) - cyclePotential turn weight root :=
  (averagedPotential_coboundary turn weight (Fintype.card Q) (commonPeriod turn)
    (commonPeriod_pos turn) (zero_window turn weight cycles) root).symm

/-- Vanishing closed-path weights are exactly the obstruction to an integer potential. -/
theorem cycleZero_iff_coboundary (turn : Q → Q) (weight : Q → ℤ) :
    CycleZero turn weight ↔ ∃ potential : Q → ℤ,
      ∀ root, weight root = potential (turn root) - potential root := by
  constructor
  · intro cycles
    exact ⟨cyclePotential turn weight, cyclePotential_spec turn weight cycles⟩
  · rintro ⟨potential, rows⟩
    exact cycleZero_of_coboundary turn weight potential rows

/-- Check one common cycle window at each root, rather than infinitely many paths. -/
def cycleCheck (turn : Q → Q) (weight : Q → ℤ) : Bool :=
  decide (∀ root, prefixWeight turn weight (Fintype.card Q + commonPeriod turn) root =
    prefixWeight turn weight (Fintype.card Q) root)

theorem cycleCheck_correct (turn : Q → Q) (weight : Q → ℤ) :
    cycleCheck turn weight = true ↔ CycleZero turn weight := by
  have window_iff : cycleCheck turn weight = true ↔ ∀ root,
      prefixWeight turn weight (Fintype.card Q + commonPeriod turn) root =
        prefixWeight turn weight (Fintype.card Q) root := by
    simp [cycleCheck]
  constructor
  · intro checked
    have rows := averagedPotential_coboundary turn weight (Fintype.card Q) (commonPeriod turn)
      (commonPeriod_pos turn) (window_iff.mp checked)
    exact cycleZero_of_coboundary turn weight _ (fun root => (rows root).symm)
  · intro cycles
    exact window_iff.mpr (zero_window turn weight cycles)

end Monodromy.Research.FiniteDrift

namespace Monodromy.Research.FarRealization
open CoupledContinuation Returns
variable {degree : ℕ} [NeZero degree]

/-- A finite diagonal translation puts the prescribed far prefix beyond every probe line. -/
def radius (program : Program degree) (root : Fin degree) (rounds : ℕ) : ℕ :=
  1 + (leftEvents program).sup Int.natAbs + (rightEvents program).sup Int.natAbs +
    (Finset.range (rounds + 1)).sup (fun i =>
      ((((farNext program)^[i]) ((0, 0), root)).1.1).natAbs) +
    (Finset.range (rounds + 1)).sup (fun i =>
      ((((farNext program)^[i]) ((0, 0), root)).1.2).natAbs)

def labels (program : Program degree) (root : Fin degree) (rounds : ℕ) : Labels :=
  (((radius program root rounds : ℤ), (radius program root rounds : ℤ)), root.val)

theorem labels_observe (program : Program degree) (root : Fin degree) (rounds : ℕ) :
    observe (labels program root rounds) =
      (((radius program root rounds : ℤ), (radius program root rounds : ℤ)), root) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [observe, labels, CoupledContinuation.Program.indexInt, Int.emod_eq_of_lt]

theorem far_root (program : Program degree) (state : State degree) (rounds : ℕ) :
    (((farNext program)^[rounds]) state).2 = ((farTurn program)^[rounds]) state.2 := by
  exact FiniteDrift.iterate_control (farTurn program) (displacement program) rounds state

theorem prefix_clear (program : Program degree) (root : Fin degree) (rounds time : ℕ)
    (within : time ≤ rounds) :
    event program (((farNext program)^[time]) (observe (labels program root rounds))) = false := by
  rw [labels_observe]
  have shifted := far_orbit_line program (0, 0) (1, 1) root
    (radius program root rounds : ℤ) time
  let origin := ((farNext program)^[time]) ((0, 0), root)
  have translated : ((farNext program)^[time])
      (((radius program root rounds : ℤ), (radius program root rounds : ℤ)), root) =
      ((origin.1.1 + radius program root rounds,
        origin.1.2 + radius program root rounds), origin.2) := by
    have same : ((farNext program)^[time])
        (((radius program root rounds : ℤ), (radius program root rounds : ℤ)), root) =
        (origin.1 + ((radius program root rounds : ℤ), (radius program root rounds : ℤ)), origin.2) := by
      simpa [origin] using shifted
    refine same.trans ?_
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · rfl
  rw [translated]
  apply (event_false_iff program _).mpr
  have index_member : time ∈ Finset.range (rounds + 1) := Finset.mem_range.mpr (by omega)
  have left_magnitude := Finset.le_sup
    (f := fun i => ((((farNext program)^[i]) ((0, 0), root)).1.1).natAbs) index_member
  have right_magnitude := Finset.le_sup
    (f := fun i => ((((farNext program)^[i]) ((0, 0), root)).1.2).natAbs) index_member
  have left_negative := Int.le_natAbs (a := -((((farNext program)^[time]) ((0, 0), root)).1.1))
  have right_negative := Int.le_natAbs (a := -((((farNext program)^[time]) ((0, 0), root)).1.2))
  simp only [Int.natAbs_neg] at left_negative right_negative
  constructor
  · intro member
    have support_magnitude := Finset.le_sup (f := Int.natAbs) member
    have support_upper := Int.le_natAbs (a :=
      ((((farNext program)^[time]) ((0, 0), root)).1.1 + radius program root rounds))
    dsimp only [radius, origin] at *
    omega
  · intro member
    have support_magnitude := Finset.le_sup (f := Int.natAbs) member
    have support_upper := Int.le_natAbs (a :=
      ((((farNext program)^[time]) ((0, 0), root)).1.2 + radius program root rounds))
    dsimp only [radius, origin] at *
    omega


theorem radius_positive (program : Program degree) (root : Fin degree) (rounds : ℕ) :
    0 < radius program root rounds := by
  dsimp only [radius]
  omega

/-- Every nonstopping finite far-control prefix is realized by the original native machine
from an explicitly chosen positive diagonal branch state. The complete upper label is retained. -/
theorem native_prefix (program : Program degree) (root : Fin degree) (rounds : ℕ)
    (running : ∀ index < rounds, program.stop (((farTurn program)^[index]) root) = false) :
    StateTransition.Reaches program.step (Labels.prepare (labels program root rounds))
        (Labels.prepare ((program.nextInt^[rounds]) (labels program root rounds))) ∧
      observe ((program.nextInt^[rounds]) (labels program root rounds)) =
        ((farNext program)^[rounds]) (observe (labels program root rounds)) ∧
      ((program.advance^[rounds]) (Labels.prepare (labels program root rounds))) =
        Labels.prepare ((program.nextInt^[rounds]) (labels program root rounds)) := by
  let initial := labels program root rounds
  have clear : ∀ index < rounds,
      stop program (((farNext program)^[index]) (observe initial)) = false ∧
        event program (((farNext program)^[index]) (observe initial)) = false := by
    intro index before
    constructor
    · change program.stop ((((farNext program)^[index]) (observe initial)).2) = false
      rw [far_root]
      simpa [initial, labels_observe] using running index before
    · exact prefix_clear program root rounds index (by omega)
  have agrees (count : ℕ) (within : count ≤ rounds) :
      ((next program)^[count]) (observe initial) = ((farNext program)^[count]) (observe initial) :=
    iterate_eq_far program (observe initial) count (fun index before => clear index (by omega))
  have roots : Function.Semiconj observe program.nextInt (next program) := observe_next program
  have reaches : ∀ count ≤ rounds, StateTransition.Reaches program.step (Labels.prepare initial)
      (Labels.prepare ((program.nextInt^[count]) initial)) := by
    intro count
    induction count with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ count previous =>
      intro within
      have old := previous (by omega)
      have enabled : program.haltInt ((program.nextInt^[count]) initial) = false := by
        change stop program (observe ((program.nextInt^[count]) initial)) = false
        rw [roots.iterate_right count initial, agrees count (by omega)]
        exact (clear count (by omega)).1
      apply old.trans
      apply Relation.ReflTransGen.single
      simp [CoupledContinuation.Program.step_prepareInt, CoupledContinuation.Program.stepInt,
        enabled, Function.iterate_succ_apply']
  have lifts : Function.Semiconj Labels.prepare program.nextInt program.advance :=
    fun state => (CoupledContinuation.Program.advance_prepareInt program state).symm
  exact ⟨reaches rounds le_rfl,
    (roots.iterate_right rounds initial).trans (agrees rounds le_rfl),
    (lifts.iterate_right rounds initial).symm⟩

/-- In particular a closed far-root word is an actual native return with its computed deck drift. -/
theorem closed_root_return (program : Program degree) (root : Fin degree) (rounds : ℕ)
    (running : ∀ index < rounds, program.stop (((farTurn program)^[index]) root) = false)
    (closed : ((farTurn program)^[rounds]) root = root) :
    StateTransition.Reaches program.step (Labels.prepare (labels program root rounds))
        (Labels.prepare ((program.nextInt^[rounds]) (labels program root rounds))) ∧
      observe ((program.nextInt^[rounds]) (labels program root rounds)) =
        ((((farNext program)^[rounds]) ((0, 0), root)).1 +
          ((radius program root rounds : ℤ), (radius program root rounds : ℤ)), root) := by
  have realized := native_prefix program root rounds running
  refine ⟨realized.1, ?_⟩
  rw [realized.2.1, labels_observe]
  have shifted := far_orbit_line program (0, 0) (1, 1) root
    (radius program root rounds : ℤ) rounds
  have finalRoot : (((farNext program)^[rounds]) ((0, 0), root)).2 = root := by
    rw [far_root, closed]
  simpa [finalRoot] using shifted

end Monodromy.Research.FarRealization



namespace Monodromy.Research.ParallelReturn

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

/-- `true` selects a vertical line, and `false` a horizontal line. -/
def fixedCoord (vertical : Bool) (point : ℤ × ℤ) : ℤ :=
  if vertical then point.1 else point.2

def freeCoord (vertical : Bool) (point : ℤ × ℤ) : ℤ :=
  if vertical then point.2 else point.1

def point (vertical : Bool) (fixed free : ℤ) : ℤ × ℤ :=
  if vertical then (fixed, free) else (free, fixed)

def supports (program : Program degree) (vertical : Bool) : Finset ℤ :=
  if vertical then leftEvents program else rightEvents program

def leftSupports (program : Program degree) (vertical : Bool) : Finset ℤ :=
  if vertical then leftEvents program else ∅

def rightSupports (program : Program degree) (vertical : Bool) : Finset ℤ :=
  if vertical then ∅ else rightEvents program

private theorem point_coordinates (vertical : Bool) (memory : ℤ × ℤ) :
    point vertical (fixedCoord vertical memory) (freeCoord vertical memory) = memory := by
  cases vertical <;> rfl

private theorem next_memory (program : Program degree) (state : State degree) :
    (next program state).1 = state.1 + displacement program state.2 := by
  simp [next, observe, displacement, NativeWords.evalInt_memories]
  rfl

theorem far_line (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (root : Fin degree) (time : ℕ) :
    ((farNext program)^[time]) (point vertical fixed free, root) =
      (point vertical
        (fixedCoord vertical (((farNext program)^[time]) (point vertical fixed 0, root)).1)
        (freeCoord vertical (((farNext program)^[time]) (point vertical fixed 0, root)).1 + free),
        (((farNext program)^[time]) (point vertical fixed 0, root)).2) := by
  have shifted := far_orbit_line program (point vertical fixed 0) (point vertical 0 1) root free time
  cases vertical <;> simpa [point, fixedCoord, freeCoord, Prod.add_def] using shifted

omit [NeZero degree] in
private theorem visit_axis (program : Program degree) (vertical : Bool) (state : State degree) :
    visit program.stop (leftSupports program vertical) (rightSupports program vertical) state ↔
      stop program state = true ∨ fixedCoord vertical state.1 ∈ supports program vertical := by
  cases vertical <;> simp [visit, leftSupports, rightSupports, fixedCoord, supports, stop]

/-- Earliest same-direction probe or stopping root on a fixed-coordinate far orbit. -/
def firstParallel? (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (root : Fin degree) : Option ℕ :=
  let base : State degree := (point vertical fixed 0, root)
  firstCandidate? (fun time => ((farNext program)^[time]) base) program.stop
    (leftSupports program vertical) (rightSupports program vertical)
    (lasso program base).1 (lasso program base).2 (cycleDrift program base)

theorem firstParallel_some_iff (program : Program degree) (vertical : Bool)
    (fixed : ℤ) (root : Fin degree) (time : ℕ) :
    firstParallel? program vertical fixed root = some time ↔
      visit program.stop (leftSupports program vertical) (rightSupports program vertical)
        (((farNext program)^[time]) (point vertical fixed 0, root)) ∧
      ∀ earlier, visit program.stop (leftSupports program vertical) (rightSupports program vertical)
        (((farNext program)^[earlier]) (point vertical fixed 0, root)) → time ≤ earlier := by
  exact firstCandidate?_some_iff
    (fun rounds => ((farNext program)^[rounds]) (point vertical fixed 0, root))
    program.stop (leftSupports program vertical) (rightSupports program vertical)
    (lasso program (point vertical fixed 0, root)).1
    (lasso program (point vertical fixed 0, root)).2
    (lasso_spec program (point vertical fixed 0, root)).2.1
    (cycleDrift program (point vertical fixed 0, root))
    (far_decomposition program (point vertical fixed 0, root)) time

theorem firstParallel_none_iff (program : Program degree) (vertical : Bool)
    (fixed : ℤ) (root : Fin degree) :
    firstParallel? program vertical fixed root = none ↔
      ∀ time, ¬ visit program.stop (leftSupports program vertical) (rightSupports program vertical)
        (((farNext program)^[time]) (point vertical fixed 0, root)) := by
  exact firstCandidate?_none_iff
    (fun rounds => ((farNext program)^[rounds]) (point vertical fixed 0, root))
    program.stop (leftSupports program vertical) (rightSupports program vertical)
    (lasso program (point vertical fixed 0, root)).1
    (lasso program (point vertical fixed 0, root)).2
    (lasso_spec program (point vertical fixed 0, root)).2.1
    (cycleDrift program (point vertical fixed 0, root))
    (far_decomposition program (point vertical fixed 0, root))

/-- Each possible root after the first word contributes at most one pair.
The second component is the free-coordinate translation of the whole return. -/
def spectrum (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Finset (ℕ × ℤ) :=
  let jump := displacement program sourceRoot
  let after := fixed + fixedCoord vertical jump
  Finset.univ.biUnion fun root : Fin degree =>
    (firstParallel? program vertical after root).toFinset.image fun time =>
      (time + 1, freeCoord vertical jump +
        freeCoord vertical (((farNext program)^[time]) (point vertical after 0, root)).1)

/-- Every nonstopping parallel first-event return belongs to the computed finite spectrum.
No restriction is imposed on either sign of the free coordinate or on intersections. -/
theorem nextEvent_mem_spectrum (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (sourceRoot : Fin degree) (time : ℕ) (target : State degree)
    (found : nextEvent program (point vertical fixed free, sourceRoot) = some (time, target))
    (runningTarget : stop program target = false)
    (parallel : fixedCoord vertical target.1 ∈ supports program vertical) :
    (time, freeCoord vertical target.1 - free) ∈ spectrum program vertical fixed sourceRoot := by
  let source : State degree := (point vertical fixed free, sourceRoot)
  change nextEvent program source = some (time, target) at found
  have running : stop program source = false := by
    by_contra notRunning
    have stopped : stop program source = true := Bool.eq_true_of_not_eq_false notRunning
    have same : (0, source) = (time, target) := by
      exact Option.some.inj (by simpa only [nextEvent, stopped, ite_true] using found)
    have sourceTarget : source = target := congrArg Prod.snd same
    rw [← sourceTarget, stopped] at runningTarget
    contradiction
  have mapped : (firstFar program (next program source)).map
      (fun count => (count + 1, ((farNext program)^[count]) (next program source))) =
        some (time, target) := by
    simpa only [nextEvent, running, Bool.false_eq_true, ite_false] using found
  obtain ⟨count, chosen, pair⟩ := Option.map_eq_some_iff.mp mapped
  have stamp : count + 1 = time := congrArg Prod.fst pair
  have endpoint : ((farNext program)^[count]) (next program source) = target :=
    congrArg Prod.snd pair
  let after := fixed + fixedCoord vertical (displacement program sourceRoot)
  let shifted := free + freeCoord vertical (displacement program sourceRoot)
  let root := (next program source).2
  have initial : next program source = (point vertical after shifted, root) := by
    apply Prod.ext
    · rw [next_memory]
      cases vertical <;> rfl
    · rfl
  have orbit (rounds : ℕ) := far_line program vertical after shifted root rounds
  have first := firstFar_first program (next program source) chosen
  have projected (rounds : ℕ) :
      stop program (((farNext program)^[rounds]) (point vertical after 0, root)) =
        stop program (((farNext program)^[rounds]) (next program source)) ∧
      fixedCoord vertical (((farNext program)^[rounds]) (point vertical after 0, root)).1 =
        fixedCoord vertical (((farNext program)^[rounds]) (next program source)).1 := by
    rw [initial, orbit rounds]
    cases vertical <;> exact ⟨rfl, rfl⟩
  have candidate : firstParallel? program vertical after root = some count := by
    apply (firstParallel_some_iff program vertical after root count).mpr
    constructor
    · rw [visit_axis]
      exact Or.inr ((projected count).2 ▸ endpoint ▸ parallel)
    · intro earlier event
      by_contra tooEarly
      have before : earlier < count := by omega
      have absent := first.2 earlier before
      rw [visit_axis] at event
      rcases event with done | probe
      · rw [(projected earlier).1, absent.1] at done
        contradiction
      · have same := (projected earlier).2
        rw [same] at probe
        have all := (event_false_iff program _).mp absent.2
        cases vertical
        · exact all.2 (by simpa [fixedCoord, supports] using probe)
        · exact all.1 (by simpa [fixedCoord, supports] using probe)
  apply Finset.mem_biUnion.mpr
  refine ⟨root, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  refine ⟨count, Option.mem_toFinset.mpr candidate, ?_⟩
  apply Prod.ext stamp
  have freeEndpoint : freeCoord vertical target.1 =
      freeCoord vertical (((farNext program)^[count]) (point vertical after 0, root)).1 + shifted := by
    rw [← endpoint, initial, orbit count]
    cases vertical <;> rfl
  change freeCoord vertical (displacement program sourceRoot) +
    freeCoord vertical (((farNext program)^[count]) (point vertical after 0, root)).1 =
      freeCoord vertical target.1 - free
  rw [freeEndpoint]
  dsimp only [shifted]
  omega

/-- A bound computed from the finite same-direction first-hit spectrum. -/
def timeBound (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : ℕ :=
  (spectrum program vertical fixed sourceRoot).sup Prod.fst

theorem nextEvent_time_le (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (sourceRoot : Fin degree) (time : ℕ) (target : State degree)
    (found : nextEvent program (point vertical fixed free, sourceRoot) = some (time, target))
    (runningTarget : stop program target = false)
    (parallel : fixedCoord vertical target.1 ∈ supports program vertical) :
    time ≤ timeBound program vertical fixed sourceRoot := by
  exact Finset.le_sup (f := Prod.fst)
    (nextEvent_mem_spectrum program vertical fixed free sourceRoot time target found runningTarget parallel)

/-- Translation spectrum in the common parameter `h = x + y`.
The finitely many possible target lines are included without changing coordinates. -/
def heightSpectrum (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Finset ℤ :=
  (supports program vertical).biUnion fun targetFixed =>
    (spectrum program vertical fixed sourceRoot).image fun result => targetFixed - fixed + result.2

theorem nextEvent_height_mem (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (sourceRoot : Fin degree) (time : ℕ) (target : State degree)
    (found : nextEvent program (point vertical fixed free, sourceRoot) = some (time, target))
    (runningTarget : stop program target = false)
    (parallel : fixedCoord vertical target.1 ∈ supports program vertical) :
    target.1.1 + target.1.2 - (fixed + free) ∈ heightSpectrum program vertical fixed sourceRoot := by
  apply Finset.mem_biUnion.mpr
  refine ⟨fixedCoord vertical target.1, parallel, Finset.mem_image.mpr ?_⟩
  refine ⟨(time, freeCoord vertical target.1 - free),
    nextEvent_mem_spectrum program vertical fixed free sourceRoot time target found runningTarget parallel, ?_⟩
  cases vertical <;> simp only [fixedCoord, freeCoord, ite_true, Bool.false_eq_true, ite_false]
  all_goals ring

end Monodromy.Research.ParallelReturn


namespace Monodromy.Research.Transverse

/-- Oriented area in the existing rank-two deck lattice. -/
def wedge (first second : ℤ × ℤ) : ℤ := first.1 * second.2 - first.2 * second.1

theorem wedge_affine (drift point tangent : ℤ × ℤ) (parameter count : ℤ) :
    wedge drift (point + parameter • tangent + count • drift) =
      wedge drift point + parameter * wedge drift tangent := by
  rcases drift with ⟨dx, dy⟩
  rcases point with ⟨px, py⟩
  rcases tangent with ⟨tx, ty⟩
  simp [wedge]
  ring

/-- Parallel drift transport induces a determinant ratio on transverse parameters.
The statement retains the degenerate case and makes no division assumption. -/
theorem transfer (point source destination target drift : ℤ × ℤ)
    (first second outFirst outSecond countFirst countSecond : ℤ)
    (one : point + first • source + countFirst • drift = destination + outFirst • target)
    (two : point + second • source + countSecond • drift = destination + outSecond • target) :
    (outSecond - outFirst) * wedge drift target =
      (second - first) * wedge drift source := by
  have observe (input output count : ℤ)
      (endpoint : point + input • source + count • drift = destination + output • target) :
      wedge drift point + input * wedge drift source =
        wedge drift destination + output * wedge drift target := by
    have equation := congrArg (wedge drift) endpoint
    rw [wedge_affine] at equation
    have right : wedge drift (destination + output • target) =
        wedge drift destination + output * wedge drift target := by
      simpa only [zero_smul, add_zero] using wedge_affine drift destination target output 0
    exact equation.trans right
  have one' := observe first outFirst countFirst one
  have two' := observe second outSecond countSecond two
  rw [sub_mul, sub_mul]
  linarith

/-- With the same tangent identification, a transverse return preserves differences. -/
theorem parallel_transfer (point destination tangent drift : ℤ × ℤ)
    (transverse : wedge drift tangent ≠ 0)
    (first second outFirst outSecond countFirst countSecond : ℤ)
    (one : point + first • tangent + countFirst • drift = destination + outFirst • tangent)
    (two : point + second • tangent + countSecond • drift = destination + outSecond • tangent) :
    outSecond - outFirst = second - first := by
  exact mul_right_cancel₀ transverse (transfer point tangent destination tangent drift
    first second outFirst outSecond countFirst countSecond one two)

open CoupledContinuation Returns
variable {degree : ℕ} [NeZero degree]

/-- Every periodic phase of the program's far analysis obeys the same transfer law. -/
theorem far_phase_transfer (program : Program degree) (point source destination target : ℤ × ℤ)
    (root : Fin degree) (phase : Fin (lasso program (point, root)).2)
    (first second outFirst outSecond : ℤ) (countFirst countSecond : ℕ)
    (one : (((farNext program)^[(lasso program (point, root)).1 + phase.val +
      (lasso program (point, root)).2 * countFirst]) (point + first • source, root)).1 =
        destination + outFirst • target)
    (two : (((farNext program)^[(lasso program (point, root)).1 + phase.val +
      (lasso program (point, root)).2 * countSecond]) (point + second • source, root)).1 =
        destination + outSecond • target) :
    (outSecond - outFirst) * wedge (cycleDrift program (point, root)) target =
      (second - first) * wedge (cycleDrift program (point, root)) source := by
  let base := (((farNext program)^[(lasso program (point, root)).1 + phase.val]) (point, root)).1
  have outline (parameter : ℤ) (count : ℕ) :
      (((farNext program)^[(lasso program (point, root)).1 + phase.val +
        (lasso program (point, root)).2 * count]) (point + parameter • source, root)).1 =
          base + parameter • source + (count : ℤ) • cycleDrift program (point, root) := by
    rw [far_orbit_line, far_decomposition]
    apply Prod.ext <;> simp [base, zsmul_eq_mul, nsmul_eq_mul] <;> ring
  rw [outline] at one two
  exact transfer base source destination target (cycleDrift program (point, root))
    first second outFirst outSecond countFirst countSecond one two

end Monodromy.Research.Transverse


namespace Monodromy.Research.Carrier

open CoupledContinuation Returns NativeWords

variable {degree : ℕ} [NeZero degree]

def exceptions (program : Program degree) (vertical : Bool) (sourceRoot : Fin degree) : Finset ℤ :=
  if vertical then rightSupport (program.table sourceRoot) else leftSupport (program.table sourceRoot)

def root (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Fin degree :=
  Program.indexInt degree ((0, 0), (sourceRoot.val : ℤ) + controlOffset (program.table sourceRoot) +
    if vertical then leftRead (program.table sourceRoot) fixed else rightRead (program.table sourceRoot) fixed)

def base (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : ℤ × ℤ :=
  ParallelReturn.point vertical fixed 0 + displacement program sourceRoot

/-- The actual selected word has one fixed returned-root carrier outside its finite profile. -/
theorem next_eq (program : Program degree) (vertical : Bool) (fixed free : ℤ)
    (sourceRoot : Fin degree) (outside : free ∉ exceptions program vertical sourceRoot) :
    next program (ParallelReturn.point vertical fixed free, sourceRoot) =
      (base program vertical fixed sourceRoot + free • ParallelReturn.point vertical 0 1,
        root program vertical fixed sourceRoot) := by
  have free_zero : (if vertical then rightRead (program.table sourceRoot) free
      else leftRead (program.table sourceRoot) free) = 0 := by
    cases vertical
    · change free ∉ leftSupport (program.table sourceRoot) at outside
      change leftRead (program.table sourceRoot) free = 0
      by_contra probed
      apply outside
      simpa only [leftSupport_eq, Finsupp.mem_support_iff, ← leftRead_eq] using probed
    · change free ∉ rightSupport (program.table sourceRoot) at outside
      change rightRead (program.table sourceRoot) free = 0
      by_contra probed
      apply outside
      simpa only [rightSupport_eq, Finsupp.mem_support_iff, ← rightRead_eq] using probed
  have line : ParallelReturn.point vertical fixed 0 + free • ParallelReturn.point vertical 0 1 =
      ParallelReturn.point vertical fixed free := by
    cases vertical <;> simp [ParallelReturn.point, Prod.add_def]
  have formula := next_on_line program (ParallelReturn.point vertical fixed 0)
    (ParallelReturn.point vertical 0 1) sourceRoot free
  rw [line] at formula
  rw [formula]
  apply Prod.ext
  · rfl
  · cases vertical <;> simp_all [root, ParallelReturn.point, Prod.add_def]

/-- The far control lasso after the first word is independent of the free parameter. -/
theorem lasso_next (program : Program degree) (vertical : Bool) (fixed free : ℤ)
    (sourceRoot : Fin degree) (outside : free ∉ exceptions program vertical sourceRoot) :
    lasso program (next program (ParallelReturn.point vertical fixed free, sourceRoot)) =
      lasso program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot) := by
  rw [next_eq program vertical fixed free sourceRoot outside]
  exact lasso_line program _ _ _ free

/-- Its periodic deck displacement is likewise independent of the free parameter. -/
theorem cycleDrift_next (program : Program degree) (vertical : Bool) (fixed free : ℤ)
    (sourceRoot : Fin degree) (outside : free ∉ exceptions program vertical sourceRoot) :
    cycleDrift program (next program (ParallelReturn.point vertical fixed free, sourceRoot)) =
      cycleDrift program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot) := by
  rw [next_eq program vertical fixed free sourceRoot outside]
  exact cycleDrift_line program _ _ _ free

/-- Inputs whose actual first event is a nonstopping opposite-family probe.
Intersections are included; they contribute only finitely many inputs. -/
def crossInputs (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Set ℤ :=
  {free | ∃ time target,
    nextEvent program (ParallelReturn.point vertical fixed free, sourceRoot) = some (time, target) ∧
    stop program target = false ∧
    ParallelReturn.fixedCoord (!vertical) target.1 ∈ ParallelReturn.supports program (!vertical)}

/-- A nonstopping carrier reaches arbitrarily many transverse inputs precisely
when no parallel probe intervenes and its periodic free displacement is nonzero. -/
def ActiveCrossing (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Prop :=
  program.stop sourceRoot = false ∧
  ParallelReturn.firstParallel? program vertical
      (ParallelReturn.fixedCoord vertical (base program vertical fixed sourceRoot))
      (root program vertical fixed sourceRoot) = none ∧
  ParallelReturn.freeCoord vertical
      (cycleDrift program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)) ≠ 0 ∧
  (ParallelReturn.supports program (!vertical)).Nonempty

instance (program : Program degree) (vertical : Bool) (fixed : ℤ) (sourceRoot : Fin degree) :
    Decidable (ActiveCrossing program vertical fixed sourceRoot) := by
  unfold ActiveCrossing
  infer_instance

/-- A finite computation from the selected word, its far lasso and the probe sets. -/
def crossingCheck (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) : Bool :=
  decide (ActiveCrossing program vertical fixed sourceRoot)

open ParallelReturn


/-- Candidate source parameters from finitely many carrier times and target lines. -/
def crossContainer (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) (times : Finset ℕ) : Finset ℤ :=
  exceptions program vertical sourceRoot ∪ times.biUnion fun time =>
    (supports program (!vertical)).image fun target => target -
      freeCoord vertical (((farNext program)^[time])
        (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1

private theorem source_running (program : Program degree) (source target : State degree)
    (time : ℕ) (found : nextEvent program source = some (time, target))
    (runningTarget : stop program target = false) : stop program source = false := by
  by_contra notRunning
  have stopped : stop program source = true := Bool.eq_true_of_not_eq_false notRunning
  have same : (0, source) = (time, target) :=
    Option.some.inj (by simpa only [nextEvent, stopped, ite_true] using found)
  have sourceTarget : source = target := congrArg Prod.snd same
  rw [← sourceTarget, stopped] at runningTarget
  contradiction

private theorem carrier_event (program : Program degree) (vertical : Bool) (fixed free : ℤ)
    (sourceRoot : Fin degree) (time : ℕ) (target : State degree)
    (found : nextEvent program (point vertical fixed free, sourceRoot) = some (time, target))
    (runningTarget : stop program target = false)
    (outside : free ∉ exceptions program vertical sourceRoot) :
    ∃ count : ℕ, count + 1 = time ∧
      target = ((farNext program)^[count])
        (base program vertical fixed sourceRoot + free • point vertical 0 1,
          root program vertical fixed sourceRoot) ∧
      ∀ earlier < count,
        stop program (((farNext program)^[earlier])
          (base program vertical fixed sourceRoot + free • point vertical 0 1,
            root program vertical fixed sourceRoot)) = false ∧
        event program (((farNext program)^[earlier])
          (base program vertical fixed sourceRoot + free • point vertical 0 1,
            root program vertical fixed sourceRoot)) = false := by
  let source : State degree := (point vertical fixed free, sourceRoot)
  change nextEvent program source = some (time, target) at found
  have running := source_running program source target time found runningTarget
  have mapped : (firstFar program (next program source)).map
      (fun count => (count + 1, ((farNext program)^[count]) (next program source))) =
        some (time, target) := by
    simpa only [nextEvent, running, Bool.false_eq_true, ite_false] using found
  obtain ⟨count, selected, pair⟩ := Option.map_eq_some_iff.mp mapped
  have carrier := next_eq program vertical fixed free sourceRoot outside
  have endpoint := congrArg Prod.snd pair
  have clear := (firstFar_first program (next program source) selected).2
  rw [carrier] at endpoint clear
  exact ⟨count, congrArg Prod.fst pair, endpoint.symm, clear⟩

private theorem free_far_line (program : Program degree) (vertical : Bool)
    (memory : ℤ × ℤ) (control : Fin degree) (free : ℤ) (time : ℕ) :
    freeCoord vertical (((farNext program)^[time])
      (memory + free • point vertical 0 1, control)).1 =
        freeCoord vertical (((farNext program)^[time]) (memory, control)).1 + free := by
  rw [far_orbit_line]
  cases vertical <;> simp [freeCoord, point, Prod.add_def]

private theorem mem_crossContainer (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (sourceRoot : Fin degree) (times : Finset ℕ) (index : ℕ)
    (allowed : index ∈ times) (target : ℤ) (line : target ∈ supports program (!vertical))
    (coordinate : target = freeCoord vertical (((farNext program)^[index])
      (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1 + free) :
    free ∈ crossContainer program vertical fixed sourceRoot times := by
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_biUnion.mpr
  refine ⟨index, allowed, Finset.mem_image.mpr ⟨target, line, ?_⟩⟩
  omega

/-- With stationary transverse drift, every transverse coordinate occurs in the finite lasso. -/
private theorem free_far_representative (program : Program degree) (vertical : Bool)
    (memory : ℤ × ℤ) (control : Fin degree) (time : ℕ)
    (stationary : freeCoord vertical (cycleDrift program (memory, control)) = 0) :
    ∃ index < (lasso program (memory, control)).1 + (lasso program (memory, control)).2,
      freeCoord vertical (((farNext program)^[time]) (memory, control)).1 =
        freeCoord vertical (((farNext program)^[index]) (memory, control)).1 := by
  let entry := (lasso program (memory, control)).1
  let period := (lasso program (memory, control)).2
  have positive : 0 < period := (lasso_spec program (memory, control)).2.1
  by_cases early : time < entry
  · exact ⟨time, by omega, rfl⟩
  let phase : Fin period := ⟨(time - entry) % period, Nat.mod_lt _ positive⟩
  let count := (time - entry) / period
  have divided := Nat.mod_add_div (time - entry) period
  have stamp : time = entry + phase.val + period * count := by
    dsimp only [phase, count]
    omega
  refine ⟨entry + phase.val, by have before := phase.isLt; omega, ?_⟩
  rw [stamp, far_decomposition]
  cases vertical <;> simp only [freeCoord, Bool.false_eq_true, ite_false, ite_true] at stationary ⊢
  all_goals simp [Prod.add_def, stationary, entry]

private theorem parallel_far_visit (program : Program degree) (vertical : Bool)
    (state : State degree) (time : ℕ) :
    visit program.stop (leftSupports program vertical) (rightSupports program vertical)
      (((farNext program)^[time]) (point vertical (fixedCoord vertical state.1) 0, state.2)) ↔
        stop program (((farNext program)^[time]) state) = true ∨
          fixedCoord vertical (((farNext program)^[time]) state).1 ∈ supports program vertical := by
  rcases state with ⟨⟨x, y⟩, control⟩
  cases vertical
  · have shifted := far_line program false y x control time
    simp only [point, Bool.false_eq_true, ite_false] at shifted
    rw [shifted]
    simp [visit, leftSupports, rightSupports, point, fixedCoord, supports, stop]
  · have shifted := far_line program true x y control time
    simp only [point, ite_true] at shifted
    rw [shifted]
    simp [visit, leftSupports, rightSupports, point, fixedCoord, supports, stop]

/-- A parallel-or-stop hit uniformly bounds transverse inputs by a finite computed container. -/
theorem crossInputs_subset_of_parallel_some (program : Program degree) (vertical : Bool)
    (fixed : ℤ) (sourceRoot : Fin degree) (bound : ℕ)
    (selected : firstParallel? program vertical (fixedCoord vertical (base program vertical fixed sourceRoot))
      (root program vertical fixed sourceRoot) = some bound) :
    crossInputs program vertical fixed sourceRoot ⊆
      (↑(crossContainer program vertical fixed sourceRoot (Finset.range (bound + 1))) : Set ℤ) := by
  intro free crossing
  by_cases exceptional : free ∈ exceptions program vertical sourceRoot
  · exact Finset.mem_union.mpr (Or.inl exceptional)
  obtain ⟨time, target, found, runningTarget, crossed⟩ := crossing
  obtain ⟨count, _, endpoint, clear⟩ :=
    carrier_event program vertical fixed free sourceRoot time target found runningTarget exceptional
  let carrier : State degree :=
    (base program vertical fixed sourceRoot + free • point vertical 0 1,
      root program vertical fixed sourceRoot)
  have fixed_after : fixedCoord vertical carrier.1 =
      fixedCoord vertical (base program vertical fixed sourceRoot) := by
    cases vertical <;> simp [carrier, fixedCoord, point, Prod.add_def]
  have dummy := (firstParallel_some_iff program vertical
    (fixedCoord vertical (base program vertical fixed sourceRoot))
    (root program vertical fixed sourceRoot) bound).mp selected |>.1
  have hit : stop program (((farNext program)^[bound]) carrier) = true ∨
      fixedCoord vertical (((farNext program)^[bound]) carrier).1 ∈ supports program vertical := by
    apply (parallel_far_visit program vertical carrier bound).mp
    simpa only [fixed_after] using dummy
  have within : count ≤ bound := by
    by_contra late
    have absent := clear bound (by omega)
    rcases hit with stopped | probed
    · exact Bool.noConfusion (absent.1.symm.trans stopped)
    · have axes := (event_false_iff program _).mp absent.2
      cases vertical
      · exact axes.2 probed
      · exact axes.1 probed
  have target_line : freeCoord vertical target.1 ∈ supports program (!vertical) := by
    cases vertical <;> exact crossed
  have coordinate : freeCoord vertical target.1 =
      freeCoord vertical (((farNext program)^[count])
        (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1 + free := by
    rw [endpoint]
    exact free_far_line program vertical _ _ free count
  exact mem_crossContainer program vertical fixed free sourceRoot _ count
    (Finset.mem_range.mpr (by omega)) _ target_line coordinate

/-- Zero periodic transverse displacement also leaves only finitely many crossing inputs. -/
theorem crossInputs_subset_of_stationary (program : Program degree) (vertical : Bool)
    (fixed : ℤ) (sourceRoot : Fin degree)
    (stationary : freeCoord vertical
      (cycleDrift program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)) = 0) :
    crossInputs program vertical fixed sourceRoot ⊆
      (↑(crossContainer program vertical fixed sourceRoot (Finset.range
        ((lasso program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1 +
          (lasso program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).2))) : Set ℤ) := by
  intro free crossing
  by_cases exceptional : free ∈ exceptions program vertical sourceRoot
  · exact Finset.mem_union.mpr (Or.inl exceptional)
  obtain ⟨time, target, found, runningTarget, crossed⟩ := crossing
  obtain ⟨count, _, endpoint, _⟩ :=
    carrier_event program vertical fixed free sourceRoot time target found runningTarget exceptional
  obtain ⟨index, within, represented⟩ := free_far_representative program vertical
    (base program vertical fixed sourceRoot) (root program vertical fixed sourceRoot) count stationary
  have target_line : freeCoord vertical target.1 ∈ supports program (!vertical) := by
    cases vertical <;> exact crossed
  have coordinate : freeCoord vertical target.1 =
      freeCoord vertical (((farNext program)^[index])
        (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1 + free := by
    rw [endpoint, free_far_line, represented]
  exact mem_crossContainer program vertical fixed free sourceRoot _ index
    (Finset.mem_range.mpr within) _ target_line coordinate

/-- Infinitely many actual transverse first-event inputs force every active-carrier condition. -/
theorem activeCrossing_of_infinite (program : Program degree) (vertical : Bool)
    (fixed : ℤ) (sourceRoot : Fin degree)
    (infinite : (crossInputs program vertical fixed sourceRoot).Infinite) :
    ActiveCrossing program vertical fixed sourceRoot := by
  obtain ⟨free, time, target, found, runningTarget, crossed⟩ := infinite.nonempty
  refine ⟨source_running program (point vertical fixed free, sourceRoot) target time found runningTarget,
    ?_, ?_, ⟨_, crossed⟩⟩
  · cases selected : firstParallel? program vertical
      (fixedCoord vertical (base program vertical fixed sourceRoot))
      (root program vertical fixed sourceRoot) with
    | none => rfl
    | some bound =>
      exact False.elim (infinite ((crossContainer program vertical fixed sourceRoot
        (Finset.range (bound + 1))).finite_toSet.subset
          (crossInputs_subset_of_parallel_some program vertical fixed sourceRoot bound selected)))
  · intro stationary
    exact infinite ((crossContainer program vertical fixed sourceRoot (Finset.range
      ((lasso program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).1 +
        (lasso program (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)).2))).finite_toSet.subset
          (crossInputs_subset_of_stationary program vertical fixed sourceRoot stationary))


private theorem cross_of_far_hit (program : Program degree) (vertical : Bool)
    (fixed free : ℤ) (sourceRoot : Fin degree)
    (running : program.stop sourceRoot = false)
    (absent : firstParallel? program vertical
      (fixedCoord vertical (base program vertical fixed sourceRoot))
      (root program vertical fixed sourceRoot) = none)
    (outside : free ∉ exceptions program vertical sourceRoot)
    (hit : ∃ time, fixedCoord (!vertical)
      (((farNext program)^[time])
        (next program (point vertical fixed free, sourceRoot))).1 ∈ supports program (!vertical)) :
    free ∈ crossInputs program vertical fixed sourceRoot := by
  let source : State degree := (point vertical fixed free, sourceRoot)
  let carrier := base program vertical fixed sourceRoot
  let carrierRoot := root program vertical fixed sourceRoot
  let afterFixed := fixedCoord vertical carrier
  let afterFree := freeCoord vertical carrier + free
  have initial : next program source = (point vertical afterFixed afterFree, carrierRoot) := by
    rw [next_eq program vertical fixed free sourceRoot outside]
    cases vertical <;> simp [afterFixed, afterFree, carrier, point, fixedCoord, freeCoord,
      Prod.add_def, carrierRoot]
  have never := (firstParallel_none_iff program vertical afterFixed carrierRoot).mp absent
  have quiet (time : ℕ) :
      stop program (((farNext program)^[time]) (next program source)) = false ∧
      fixedCoord vertical (((farNext program)^[time]) (next program source)).1 ∉
        supports program vertical := by
    have noVisit := never time
    rw [initial, far_line]
    cases vertical <;>
      simp only [visit, leftSupports, rightSupports, Bool.false_eq_true, ite_false,
        ite_true, Finset.notMem_empty, or_false, false_or] at noVisit <;>
      simpa [stop, point, fixedCoord, supports] using noVisit
  cases found : firstFar program (next program source) with
  | none =>
    obtain ⟨time, hits⟩ := hit
    have clear := (event_false_iff program _).mp
      (firstFar_none_clear program (next program source) found time).2
    cases vertical
    · exact False.elim (clear.1 (by simpa [fixedCoord, supports] using hits))
    · exact False.elim (clear.2 (by simpa [fixedCoord, supports] using hits))
  | some time =>
    let target := ((farNext program)^[time]) (next program source)
    have first := (firstFar_first program (next program source) found).1
    have probed : event program target = true := by
      rcases first with halted | probed
      · exact False.elim (Bool.noConfusion ((quiet time).1.symm.trans halted))
      · exact probed
    have opposite : fixedCoord (!vertical) target.1 ∈ supports program (!vertical) := by
      have both : target.1.1 ∈ leftEvents program ∨ target.1.2 ∈ rightEvents program :=
        of_decide_eq_true probed
      have noParallel := (quiet time).2
      cases vertical <;> simp only [fixedCoord, supports, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] at noParallel ⊢
      · exact both.resolve_right noParallel
      · exact both.resolve_left noParallel
    refine ⟨time + 1, target, ?_, (quiet time).1, opposite⟩
    simp only [nextEvent, source, stop, running, Bool.false_eq_true, ite_false, found,
      Option.map_some]
    rfl

/-- Nonzero transverse deck drift with no intervening parallel probe gives infinitely many
actual nonstopping opposite-family first events. The witness need not be the first hit. -/
theorem activeCrossing_infinite (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) (active : ActiveCrossing program vertical fixed sourceRoot) :
    (crossInputs program vertical fixed sourceRoot).Infinite := by
  obtain ⟨running, absent, moving, axis, axisMember⟩ := active
  let carrier : State degree :=
    (base program vertical fixed sourceRoot, root program vertical fixed sourceRoot)
  let entry := (lasso program carrier).1
  let period := (lasso program carrier).2
  let drift := freeCoord vertical (cycleDrift program carrier)
  let phaseBase := freeCoord vertical (((farNext program)^[entry]) carrier).1
  let parameter (count : ℕ) : ℤ := axis - phaseBase - (count : ℤ) * drift
  have injective : Function.Injective parameter := by
    intro first second same
    have equal : (first : ℤ) * drift = second * drift := by
      dsimp only [parameter] at same
      omega
    have distinctDrift : drift ≠ 0 := moving
    exact_mod_cast (mul_right_cancel₀ distinctDrift equal)
  have infinite : (Set.range parameter).Infinite := Set.infinite_range_of_injective injective
  apply (infinite.sdiff (exceptions program vertical sourceRoot).finite_toSet).mono
  rintro free ⟨⟨count, rfl⟩, outside⟩
  apply cross_of_far_hit program vertical fixed (parameter count) sourceRoot running absent outside
  refine ⟨entry + period * count, ?_⟩
  rw [next_eq program vertical fixed (parameter count) sourceRoot outside,
    far_orbit_line]
  have decomposition := far_decomposition program carrier
    ⟨0, (lasso_spec program carrier).2.1⟩ count
  simp only [add_zero] at decomposition
  change ((farNext program)^[entry + period * count]) carrier = _ at decomposition
  rw [decomposition]
  have coordinate : fixedCoord (!vertical)
      (((((farNext program)^[entry]) carrier).1 + count • cycleDrift program carrier) +
        parameter count • point vertical 0 1) = axis := by
    cases vertical <;> simp [fixedCoord, freeCoord, point, Prod.add_def, Prod.smul_mk,
      nsmul_eq_mul, parameter, phaseBase, drift]
  rw [coordinate]
  exact axisMember

/-- A finite carrier criterion exactly detects infinitely many actual transverse first events. -/
theorem activeCrossing_iff (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) :
    ActiveCrossing program vertical fixed sourceRoot ↔
      (crossInputs program vertical fixed sourceRoot).Infinite :=
  ⟨activeCrossing_infinite program vertical fixed sourceRoot,
    activeCrossing_of_infinite program vertical fixed sourceRoot⟩

/-- This check decides local unbounded crossing activity, rather than global halting. -/
theorem crossingCheck_correct (program : Program degree) (vertical : Bool) (fixed : ℤ)
    (sourceRoot : Fin degree) :
    crossingCheck program vertical fixed sourceRoot = true ↔
      (crossInputs program vertical fixed sourceRoot).Infinite := by
  simp only [crossingCheck, decide_eq_true_eq]
  exact activeCrossing_iff program vertical fixed sourceRoot

end Monodromy.Research.Carrier


namespace Monodromy.Research.Transverse

/-- Transport of deck vectors by an integer linear map given by its two columns. -/
def change (first second vector : ℤ × ℤ) : ℤ × ℤ :=
  vector.1 • first + vector.2 • second

theorem wedge_change (first second left right : ℤ × ℤ) :
    wedge (change first second left) (change first second right) =
      wedge first second * wedge left right := by
  rcases first with ⟨a, b⟩
  rcases second with ⟨c, d⟩
  rcases left with ⟨x, y⟩
  rcases right with ⟨z, w⟩
  simp [wedge, change]
  ring

/-- The transverse ratio is independent of a common nonsingular deck-coordinate change.
This assertion concerns the ratio, not the integer first-hit domain. -/
theorem ratio_change (first second drift source target : ℤ × ℤ)
    (nonsingular : wedge first second ≠ 0) (transverse : wedge drift target ≠ 0) :
    wedge (change first second drift) (change first second target) ≠ 0 ∧
    (wedge (change first second drift) (change first second source) : ℚ) /
        (wedge (change first second drift) (change first second target) : ℚ) =
      (wedge drift source : ℚ) / (wedge drift target : ℚ) := by
  constructor
  · rw [wedge_change]
    exact mul_ne_zero nonsingular transverse
  · rw [wedge_change, wedge_change, Int.cast_mul, Int.cast_mul]
    apply mul_div_mul_left
    exact_mod_cast nonsingular

end Monodromy.Research.Transverse


namespace Monodromy.Research.CrossAxis

open CoupledContinuation Returns NativeWords

def word (A D : ℕ) : Word :=
  (.zeroLeft, false) :: (.zeroRight, false) ::
    ReversibleMemory.memoryWord ((A : ℤ), -(D : ℤ))

def program (A D : ℕ) : Program 1 := ⟨fun _ => word A D, fun _ => false⟩

private theorem memory_eval (move : ℤ × ℤ) (labels : Labels) :
    Word.evalInt (ReversibleMemory.memoryWord move) labels =
      ((labels.1.1 + move.1, labels.1.2 + move.2), labels.2) := by
  apply prepare_injective
  change Labels.prepare (Word.evalInt (ReversibleMemory.memoryWord move) labels) = _
  rw [← Word.execute_evalInt]
  exact ReversibleMemory.execute_memoryWord move labels.1.1 labels.1.2 labels.2

theorem word_eval (A D : ℕ) (labels : Labels) :
    Word.evalInt (word A D) labels =
      ((labels.1.1 + A, labels.1.2 - D),
        labels.2 + (if labels.1.1 = 0 then 1 else 0) + (if labels.1.2 = 0 then 1 else 0)) := by
  simp only [word, Word.evalInt, memory_eval, Gate.evalInt, Bool.false_eq_true, ite_false]
  rfl

private theorem memory_form (move : ℤ × ℤ) :
    normalForm (ReversibleMemory.memoryWord move) = ⟨move.1, move.2, 0, 0, 0⟩ := by
  apply Form.ext_of_eval_eq
  intro labels
  rw [normalForm_eval, memory_eval]
  simp [Form.eval]

/-- Both event axes are the exact net supports of the original fixed native word. -/
theorem event_axes (A D : ℕ) : leftEvents (program A D) = {0} ∧ rightEvents (program A D) = {0} := by
  constructor <;> ext value <;>
    simp [leftEvents, rightEvents, program, leftSupport_eq, rightSupport_eq,
      word, normalForm, memory_form, Form.prepend]

theorem next_shift (A D : ℕ) (x y : ℤ) :
    next (program A D) ((x, y), 0) = ((x + A, y - D), 0) := by
  change observe (Word.evalInt (word A D) ((x, y), 0)) = _
  rw [word_eval]
  apply Prod.ext
  · rfl
  · exact Subsingleton.elim _ _

theorem orbit (A D : ℕ) (x y : ℤ) (time : ℕ) :
    ((next (program A D))^[time]) ((x, y), 0) =
      ((x + (A : ℤ) * time, y - (D : ℤ) * time), 0) := by
  induction time with
  | zero => simp
  | succ time previous =>
    rw [Function.iterate_succ_apply', previous, next_shift]
    congr 2 <;> push_cast <;> ring

private theorem nextEvent_positive (A D : ℕ) (state : State 1) {time : ℕ} {target : State 1}
    (found : nextEvent (program A D) state = some (time, target)) : 0 < time := by
  have mapped : (firstFar (program A D) (next (program A D) state)).map
      (fun count => (count + 1, ((farNext (program A D))^[count]) (next (program A D) state))) =
        some (time, target) := by simpa [nextEvent, stop, program] using found
  obtain ⟨count, _, same⟩ := Option.map_eq_some_iff.mp mapped
  have stamp := congrArg Prod.fst same
  change count + 1 = time at stamp
  omega

/-- A positive integral crossing has no earlier positive event on either axis. -/
theorem cross_return (A D count : ℕ) (A_positive : 0 < A) (D_positive : 0 < D)
    (count_positive : 0 < count) :
    nextEvent (program A D) (((0, (D : ℤ) * count), 0) : State 1) =
      some (count, (((A : ℤ) * count, 0), 0)) := by
  let source : State 1 := ((0, (D : ℤ) * count), 0)
  have endpoint : ((next (program A D))^[count]) source = (((A : ℤ) * count, 0), 0) := by
    simp only [source, orbit, zero_add, sub_self]
  have hit : event (program A D) (((next (program A D))^[count]) source) = true := by
    rw [endpoint]
    simp [event, (event_axes A D).2]
  have clear (time : ℕ) (positive : 0 < time) (before : time < count) :
      event (program A D) (((next (program A D))^[time]) source) = false := by
    have a : 0 < (A : ℤ) := by exact_mod_cast A_positive
    have d : 0 < (D : ℤ) := by exact_mod_cast D_positive
    have t : 0 < (time : ℤ) := by exact_mod_cast positive
    have remaining : (time : ℤ) < count := by exact_mod_cast before
    have x_nonzero : (A : ℤ) * time ≠ 0 := ne_of_gt (mul_pos a t)
    have y_positive : 0 < (D : ℤ) * count - (D : ℤ) * time := by nlinarith
    simp [source, orbit, event, (event_axes A D).1, (event_axes A D).2, x_nonzero, ne_of_gt y_positive]
  cases found : nextEvent (program A D) source with
  | none =>
    have absent := (nextEvent_none_clear (program A D) source found).2 count count_positive
    rw [hit] at absent
    exact False.elim (Bool.noConfusion absent.2)
  | some pair =>
    obtain ⟨time, target⟩ := pair
    have positive := nextEvent_positive A D source found
    have sound := nextEvent_sound (program A D) source found
    have time_eq : time = count := by
      by_contra different
      rcases lt_or_gt_of_ne different with before | after
      · have disabled := clear time positive before
        rw [sound.1] at sound
        have selected : event (program A D) (((next (program A D))^[time]) source) = true := by
          exact sound.2.1.resolve_left (by simp [stop, program])
        rw [disabled] at selected
        contradiction
      · have absent := sound.2.2 count count_positive after
        rw [hit] at absent
        exact Bool.noConfusion absent.2
    have target_eq : target = (((A : ℤ) * count, 0), 0) := by
      rw [time_eq] at sound
      exact sound.1.trans endpoint
    simp only [time_eq, target_eq]

/-- Before the crossing only the initial left-zero write changes the full upper branch. -/
theorem labels_orbit (A D count : ℕ) (A_positive : 0 < A) (D_positive : 0 < D)
    (count_positive : 0 < count) (upper : ℤ) (time : ℕ) :
    0 < time → time ≤ count →
      (((program A D).nextInt)^[time]) (((0, (D : ℤ) * count), upper) : Labels) =
        (((A : ℤ) * time, (D : ℤ) * count - (D : ℤ) * time), upper + 1) := by
  have a : 0 < (A : ℤ) := by exact_mod_cast A_positive
  have d : 0 < (D : ℤ) := by exact_mod_cast D_positive
  have n : 0 < (count : ℤ) := by exact_mod_cast count_positive
  induction time with
  | zero => intro positive _; omega
  | succ time previous =>
    intro positive within
    by_cases initial : time = 0
    · subst time
      change Word.evalInt (word A D) (((0, (D : ℤ) * count), upper) : Labels) = _
      rw [word_eval]
      have y_nonzero : (D : ℤ) * count ≠ 0 := ne_of_gt (mul_pos d n)
      simp [y_nonzero]
    · have past : 0 < time := by omega
      have before : time < count := by omega
      have t : 0 < (time : ℤ) := by exact_mod_cast past
      have earlier : (time : ℤ) < count := by exact_mod_cast before
      have x_nonzero : (A : ℤ) * time ≠ 0 := ne_of_gt (mul_pos a t)
      have y_nonzero : (D : ℤ) * count - (D : ℤ) * time ≠ 0 := by
        apply ne_of_gt
        nlinarith
      rw [Function.iterate_succ_apply', previous past (by omega)]
      change Word.evalInt (word A D)
        (((A : ℤ) * time, (D : ℤ) * count - (D : ℤ) * time), upper + 1) = _
      rw [word_eval]
      simp only [ite_eq_right x_nonzero, ite_eq_right y_nonzero, add_zero]
      congr 2; push_cast; ring

/-- Native transport retains the complete endpoint, including its upper integer. -/
theorem native_advance (A D count : ℕ) (A_positive : 0 < A) (D_positive : 0 < D)
    (count_positive : 0 < count) (upper : ℤ) :
    (((program A D).advance)^[count]) (Labels.prepare (((0, (D : ℤ) * count), upper) : Labels)) =
      Labels.prepare ((((A : ℤ) * count, 0), upper + 1) : Labels) := by
  have endpoint := labels_orbit A D count A_positive D_positive count_positive upper count count_positive le_rfl
  simp only [sub_self] at endpoint
  have transport : Function.Semiconj Labels.prepare (program A D).nextInt (program A D).advance :=
    fun labels => ((program A D).advance_prepareInt labels).symm
  have actual := transport.iterate_right count (((0, (D : ℤ) * count), upper) : Labels)
  rw [endpoint] at actual
  exact actual.symm

/-- Both successive lifts are the actual native runtime paths of the crossing. -/
theorem actual_lifts (A D count : ℕ) (A_positive : 0 < A) (D_positive : 0 < D)
    (count_positive : 0 < count) (upper : ℤ) :
    let initial := Labels.prepare (((0, (D : ℤ) * count), upper) : Labels)
    let target := Labels.prepare ((((A : ℤ) * count, 0), upper + 1) : Labels)
    let driver := (program A D).runDriver count initial
    intermediateCurve driver initial =
      CoupledPullback.lowerCovering.liftPath driver.restrictedPath
        (CoupledPullback.upperProjection (restrictedState initial))
        (driver.restrictedPath.source.trans (restrictedState_over_base initial).symm) ∧
    restrictedTrajectory driver initial =
      CoupledPullback.upperCovering.liftPath (intermediatePath driver initial) (restrictedState initial)
        (intermediatePath driver initial).source ∧
    restrictedTrajectory driver initial 1 = restrictedState target := by
  simpa only [native_advance A D count A_positive D_positive count_positive upper] using
    (program A D).runDriver_actual_lifts count (Labels.prepare (((0, (D : ℤ) * count), upper) : Labels))

/-- All other integer inputs escape the original event section. -/
theorem cross_none (A D : ℕ) (A_positive : 0 < A) (u : ℤ) :
    nextEvent (program A D) (((0, u), 0) : State 1) = none ↔
      ∀ count : ℕ, 0 < count → u ≠ (D : ℤ) * count := by
  constructor
  · intro absent count positive same
    have clear := (nextEvent_none_clear (program A D) _ absent).2 count positive
    have hit : event (program A D)
        (((next (program A D))^[count]) (((0, u), 0) : State 1)) = true := by
      simp [orbit, event, (event_axes A D).2, same]
    exact Bool.noConfusion (clear.2.symm.trans hit)
  · intro avoids
    apply (nextEvent_none_iff (program A D) _).mpr
    refine ⟨rfl, fun count positive => ⟨rfl, ?_⟩⟩
    have a : 0 < (A : ℤ) := by exact_mod_cast A_positive
    have n : 0 < (count : ℤ) := by exact_mod_cast positive
    have x_nonzero : (A : ℤ) * count ≠ 0 := ne_of_gt (mul_pos a n)
    have y_nonzero : u - (D : ℤ) * count ≠ 0 := sub_ne_zero.mpr (avoids count positive)
    simp [orbit, event, (event_axes A D).1, (event_axes A D).2, x_nonzero, y_nonzero]

/-- The complete successful-input condition is a positive divisibility guard. -/
theorem cross_guard (A D : ℕ) (A_positive : 0 < A) (D_positive : 0 < D) (u : ℤ) :
    (nextEvent (program A D) (((0, u), 0) : State 1)).isSome = true ↔
      0 < u ∧ (D : ℤ) ∣ u := by
  have positive : 0 < (D : ℤ) := by exact_mod_cast D_positive
  have multiple : (∃ count : ℕ, 0 < count ∧ u = (D : ℤ) * count) ↔
      0 < u ∧ (D : ℤ) ∣ u := by
    constructor
    · rintro ⟨count, nonzero, rfl⟩
      exact ⟨mul_pos positive (by exact_mod_cast nonzero), ⟨count, rfl⟩⟩
    · rintro ⟨above, quotient, equation⟩
      have quotient_positive : 0 < quotient := by nlinarith
      refine ⟨quotient.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (le_of_lt quotient_positive)]
      exact equation
  rw [← multiple]
  have absent := cross_none A D A_positive u
  cases result : nextEvent (program A D) (((0, u), 0) : State 1) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    push Not
    exact absent.mp result
  | some pair =>
    simp only [Option.isSome_some, true_iff]
    have not_all : ¬ ∀ count : ℕ, 0 < count → u ≠ (D : ℤ) * count := by
      intro all
      have impossible := absent.mpr all
      rw [result] at impossible
      contradiction
    push Not at not_all
    exact not_all

/-- Equal rational gains can have different actual first-event domains. -/
theorem same_gain_different_domain :
    nextEvent (program 1 1) (((0, 1), 0) : State 1) = some (1, (((1, 0), 0) : State 1)) ∧
      nextEvent (program 2 2) (((0, 1), 0) : State 1) = none := by
  constructor
  · exact cross_return 1 1 1 (by decide) (by decide) (by decide)
  · apply (cross_none 2 2 (by decide) 1).mpr
    intro count positive
    omega

/-- Every original branch input diverges because the native table has no stopping root. -/
theorem never_halts (A D : ℕ) (labels : Labels) :
    ¬ ((program A D).eval (Labels.prepare labels)).Dom := by
  rw [native_dom, Observation.stopped_dom_iff]
  simp [stop, program]

end Monodromy.Research.CrossAxis


namespace Monodromy.Research.Transverse

/-- A calibrated determinant ratio bounds the exact affine coefficient. -/
theorem weighted_slope (denominator slope normal tangent sourceScale targetScale : ℤ)
    (positive : 0 < denominator) (transverse : normal ≠ 0)
    (coefficient : normal * slope = tangent * denominator)
    (calibrated : targetScale * |tangent| ≤ sourceScale * |normal|) :
    targetScale * |slope| ≤ sourceScale * denominator := by
  have magnitudes := congrArg abs coefficient
  rw [abs_mul, abs_mul, abs_of_pos positive] at magnitudes
  have normal_positive : 0 < |normal| := abs_pos.mpr transverse
  apply (mul_le_mul_iff_left₀ normal_positive).mp
  calc
    targetScale * |slope| * |normal| = denominator * (targetScale * |tangent|) := by
      calc
        _ = targetScale * (|normal| * |slope|) := by ring
        _ = targetScale * (|tangent| * denominator) := by rw [magnitudes]
        _ = _ := by ring
    _ ≤ denominator * (sourceScale * |normal|) :=
      mul_le_mul_of_nonneg_left calibrated (le_of_lt positive)
    _ = _ := by ring
end Monodromy.Research.Transverse


namespace Monodromy.Research.FeedbackReturns


open CoupledContinuation Returns NativeWords
variable {degree : ℕ} [NeZero degree]

/-- Actual returned-root feedback relative to the selected row's far control. -/
def feedback (program : Program degree) (state : State degree) : Bool :=
  decide ((next program state).2 ≠ farTurn program state.2)

/-- The exact finite router reads the combined net profiles of its selected word. -/
theorem next_root (program : Program degree) (state : State degree) :
    (next program state).2 = Program.indexInt degree ((0, 0), (state.2.val : ℤ) +
      controlOffset (program.table state.2) + leftRead (program.table state.2) state.1.1 +
        rightRead (program.table state.2) state.1.2) := by
  have formula := next_on_line program state.1 0 state.2 0
  simpa only [zero_smul, add_zero] using congrArg Prod.snd formula

/-- Away from actual root feedback, the complete observed state follows its far row. -/
theorem feedback_false_iff_next_far (program : Program degree) (state : State degree) :
    feedback program state = false ↔ next program state = farNext program state := by
  have memories : (next program state).1 = (farNext program state).1 := by
    simp [next, observe, farNext, displacement, evalInt_memories]
  constructor
  · intro clear
    apply Prod.ext
    · exact memories
    · simpa only [feedback, decide_eq_false_iff_not, not_not, farNext] using clear
  · intro same
    simpa only [feedback, decide_eq_false_iff_not, not_not, farNext] using congrArg Prod.snd same


/-- Times at which a moving coordinate meets the finite support. -/
def movingHits (initial drift : ℤ) (support : Finset ℤ) : Finset ℕ :=
  if drift = 0 then ∅ else
    support.biUnion fun target => (linearHit initial drift target).toFinset

theorem mem_movingHits (initial drift : ℤ) (support : Finset ℤ) (time : ℕ) :
    time ∈ movingHits initial drift support ↔
      drift ≠ 0 ∧ initial + (time : ℤ) * drift ∈ support := by
  by_cases stationary : drift = 0
  · simp [movingHits, stationary]
  · simp only [movingHits, stationary, ite_false, Finset.mem_biUnion]
    constructor
    · rintro ⟨target, present, chosen⟩
      have hit := ((linearHit_some_iff _ _ _ _).mp (Option.mem_toFinset.mp chosen)).1
      exact ⟨stationary, hit ▸ present⟩
    · rintro ⟨_, present⟩
      refine ⟨initial + (time : ℤ) * drift, present, Option.mem_toFinset.mpr ?_⟩
      apply (linearHit_some_iff _ _ _ _).mpr
      refine ⟨rfl, ?_⟩
      intro earlier before alleged
      have same := progression_unique initial drift _ stationary alleged rfl
      omega

/-- Outside finitely many moving-support hits, a finite profile is constant.
A stationary coordinate retains its actual profile value. -/
theorem profile_off_hits (read : ℤ → ℤ) (support : Finset ℤ)
    (vanishes : ∀ value, value ∉ support → read value = 0)
    (initial drift : ℤ) (time : ℕ) (outside : time ∉ movingHits initial drift support) :
    read (initial + (time : ℤ) * drift) = if drift = 0 then read initial else 0 := by
  by_cases stationary : drift = 0
  · simp [stationary]
  · simp only [stationary, ite_false]
    apply vanishes
    intro present
    exact outside ((mem_movingHits initial drift support time).mpr ⟨stationary, present⟩)

/-- Exceptional times for the two actual profiles of one selected path word. -/
def profileTimes (word : Word) (point drift : ℤ × ℤ) : Finset ℕ :=
  movingHits point.1 drift.1 (leftSupport word) ∪
    movingHits point.2 drift.2 (rightSupport word)

private theorem left_vanishes (word : Word) (value : ℤ) (outside : value ∉ leftSupport word) :
    leftRead word value = 0 := by
  simpa only [leftSupport_eq, Finsupp.mem_support_iff, not_not, ← leftRead_eq] using outside

private theorem right_vanishes (word : Word) (value : ℤ) (outside : value ∉ rightSupport word) :
    rightRead word value = 0 := by
  simpa only [rightSupport_eq, Finsupp.mem_support_iff, not_not, ← rightRead_eq] using outside

/-- Both profile values agree at any two times outside their finite exceptional set. -/
theorem reads_off_times (word : Word) (point drift : ℤ × ℤ) (first second : ℕ)
    (one : first ∉ profileTimes word point drift)
    (two : second ∉ profileTimes word point drift) :
    leftRead word (point.1 + (first : ℤ) * drift.1) =
        leftRead word (point.1 + (second : ℤ) * drift.1) ∧
      rightRead word (point.2 + (first : ℤ) * drift.2) =
        rightRead word (point.2 + (second : ℤ) * drift.2) := by
  have one' := Finset.notMem_union.mp one
  have two' := Finset.notMem_union.mp two
  constructor
  · exact (profile_off_hits _ _ (left_vanishes word) _ _ _ one'.1).trans
      (profile_off_hits _ _ (left_vanishes word) _ _ _ two'.1).symm
  · exact (profile_off_hits _ _ (right_vanishes word) _ _ _ one'.2).trans
      (profile_off_hits _ _ (right_vanishes word) _ _ _ two'.2).symm


private theorem indexInt_eq_iff (first second : Labels) :
    Program.indexInt degree first = Program.indexInt degree second ↔
      Int.ModEq (degree : ℤ) first.2 second.2 := by
  constructor
  · intro same
    change first.2 % (degree : ℤ) = second.2 % (degree : ℤ)
    have values := congrArg (fun root : Fin degree => (root.val : ℤ)) same
    simpa only [Program.indexInt_cast] using values
  · exact Program.indexInt_eq_of_mod_eq

/-- Only the combined profile modulo the covering degree changes the returned root. -/
theorem feedback_iff (program : Program degree) (state : State degree) :
    feedback program state = true ↔ ¬ (degree : ℤ) ∣
      leftRead (program.table state.2) state.1.1 + rightRead (program.table state.2) state.1.2 := by
  rw [feedback, decide_eq_true_eq]
  apply not_congr
  change Program.indexInt degree (Word.evalInt (program.table state.2) (state.1, state.2.val)) =
    Program.indexInt degree ((0, 0), (state.2.val : ℤ) + controlOffset (program.table state.2)) ↔ _
  rw [indexInt_eq_iff, ← normalForm_eval, controlOffset_eq, leftRead_eq, rightRead_eq]
  change Int.ModEq (degree : ℤ)
    ((state.2.val : ℤ) + (normalForm (program.table state.2)).controlShift +
      (normalForm (program.table state.2)).leftProfile state.1.1 +
      (normalForm (program.table state.2)).rightProfile state.1.2)
    ((state.2.val : ℤ) + (normalForm (program.table state.2)).controlShift) ↔ _
  simpa only [← add_assoc] using
    (Int.add_modEq_left_iff (n := (degree : ℤ))
      (a := (state.2.val : ℤ) + (normalForm (program.table state.2)).controlShift)
      (b := (normalForm (program.table state.2)).leftProfile state.1.1 +
        (normalForm (program.table state.2)).rightProfile state.1.2))

/-- Feedback implies a selected-row probe; the converse fails. -/
theorem feedback_row_support (program : Program degree) (state : State degree)
    (changed : feedback program state = true) :
    state.1.1 ∈ leftSupport (program.table state.2) ∨
      state.1.2 ∈ rightSupport (program.table state.2) := by
  by_contra absent
  have left_zero : leftRead (program.table state.2) state.1.1 = 0 := by
    by_contra nonzero
    apply absent
    left
    simpa only [leftSupport_eq, Finsupp.mem_support_iff, ← leftRead_eq] using nonzero
  have right_zero : rightRead (program.table state.2) state.1.2 = 0 := by
    by_contra nonzero
    apply absent
    right
    simpa only [rightSupport_eq, Finsupp.mem_support_iff, ← rightRead_eq] using nonzero
  exact ((feedback_iff program state).mp changed) (by simp [left_zero, right_zero])



abbrev hit (program : Program degree) (state : State degree) : Prop :=
  stop program state = true ∨ feedback program state = true

/-- The exact router, including cancellation and residue blindness, is constant
outside the selected word's finite exceptional times. -/
theorem hit_off_times (program : Program degree) (point drift : ℤ × ℤ) (root : Fin degree)
    (first second : ℕ)
    (one : first ∉ profileTimes (program.table root) point drift)
    (two : second ∉ profileTimes (program.table root) point drift) :
    hit program (point + first • drift, root) ↔ hit program (point + second • drift, root) := by
  rcases drift with ⟨dx, dy⟩
  have reads := reads_off_times (program.table root) point (dx, dy) first second one two
  have same : feedback program (point + first • (dx, dy), root) =
      feedback program (point + second • (dx, dy), root) := by
    simp only [feedback, next_root, Prod.add_def, Prod.smul_mk, nsmul_eq_mul]
    rw [reads.1, reads.2]
  change (program.stop root = true ∨ _) ↔ (program.stop root = true ∨ _)
  rw [same]

/-- One exact first-feedback candidate for a periodic phase. -/
def phaseFirst? (program : Program degree) (point drift : ℤ × ℤ) (root : Fin degree) : Option ℕ :=
  exceptionalFirst? (fun count => hit program (point + count • drift, root))
    (profileTimes (program.table root) point drift)

theorem phaseFirst?_some_iff (program : Program degree) (point drift : ℤ × ℤ)
    (root : Fin degree) (time : ℕ) :
    phaseFirst? program point drift root = some time ↔
      hit program (point + time • drift, root) ∧
        ∀ earlier, hit program (point + earlier • drift, root) → time ≤ earlier :=
  exceptionalFirst?_some_iff _ _ (fun first one second two => hit_off_times program point drift root first second one two) time

private theorem phaseFirst_before (program : Program degree) (point drift : ℤ × ℤ)
    (root : Fin degree) (time : ℕ) (event : hit program (point + time • drift, root)) :
    ∃ first, phaseFirst? program point drift root = some first ∧ first ≤ time := by
  cases found : phaseFirst? program point drift root with
  | none =>
    have never := (exceptionalFirst?_none_iff _ _ (fun first one second two => hit_off_times program point drift root first second one two)).mp found
    exact False.elim (never time event)
  | some first => exact ⟨first, rfl, ((phaseFirst?_some_iff _ _ _ _ _).mp found).2 time event⟩

/-- A finite transient and one arithmetic candidate for each periodic root phase. -/
def candidates (program : Program degree) (state : State degree) : Finset ℕ :=
  let entry := (lasso program state).1
  let period := (lasso program state).2
  ((Finset.range entry).filter fun time => hit program (((farNext program)^[time]) state)) ∪
    Finset.univ.biUnion fun phase : Fin period =>
      (phaseFirst? program (((farNext program)^[entry + phase.val]) state).1
        (cycleDrift program state) (((farNext program)^[entry + phase.val]) state).2).toFinset.image
          (fun count => entry + phase.val + period * count)

private theorem candidates_sound (program : Program degree) (state : State degree)
    (time : ℕ) (chosen : time ∈ candidates program state) :
    hit program (((farNext program)^[time]) state) := by
  rcases Finset.mem_union.mp chosen with early | tail
  · exact (Finset.mem_filter.mp early).2
  · obtain ⟨phase, _, selected⟩ := Finset.mem_biUnion.mp tail
    obtain ⟨count, present, stamp⟩ := Finset.mem_image.mp selected
    rw [← stamp, far_decomposition]
    exact ((phaseFirst?_some_iff _ _ _ _ _).mp (Option.mem_toFinset.mp present)).1

private theorem candidates_before (program : Program degree) (state : State degree)
    (time : ℕ) (event : hit program (((farNext program)^[time]) state)) :
    ∃ first ∈ candidates program state, first ≤ time := by
  let entry := (lasso program state).1
  let period := (lasso program state).2
  have positive : 0 < period := (lasso_spec program state).2.1
  by_cases early : time < entry
  · exact ⟨time, Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr early, event⟩), le_rfl⟩
  · let phase : Fin period := ⟨(time - entry) % period, Nat.mod_lt _ positive⟩
    let count := (time - entry) / period
    have stamp : time = entry + phase.val + period * count := by
      have divided := Nat.mod_add_div (time - entry) period
      dsimp only [phase, count]
      omega
    rw [stamp, far_decomposition] at event
    obtain ⟨first, found, before⟩ := phaseFirst_before program
      (((farNext program)^[entry + phase.val]) state).1 (cycleDrift program state)
      (((farNext program)^[entry + phase.val]) state).2 count event
    refine ⟨entry + phase.val + period * first, Finset.mem_union_right _ ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨phase, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨first, Option.mem_toFinset.mpr found, rfl⟩⟩
    · rw [stamp]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left period before) _

private theorem candidates_first (program : Program degree) (state : State degree)
    (nonempty : (candidates program state).Nonempty) :
    let first := (candidates program state).min' nonempty
    hit program (((farNext program)^[first]) state) ∧
      ∀ time, hit program (((farNext program)^[time]) state) → first ≤ time := by
  constructor
  · exact candidates_sound program state _ (Finset.min'_mem _ nonempty)
  · intro time event
    obtain ⟨candidate, chosen, before⟩ := candidates_before program state time event
    exact (Finset.min'_le _ candidate chosen).trans before

/-- Exact first stopping root or actual memory-to-root feedback on the far orbit. -/
def firstFar (program : Program degree) (state : State degree) : Option ℕ :=
  if nonempty : (candidates program state).Nonempty then
    some ((candidates program state).min' nonempty)
  else none

theorem firstFar_some_iff (program : Program degree) (state : State degree) (time : ℕ) :
    firstFar program state = some time ↔ hit program (((farNext program)^[time]) state) ∧
      ∀ earlier, hit program (((farNext program)^[earlier]) state) → time ≤ earlier := by
  unfold firstFar
  split
  · rename_i nonempty
    rw [Option.some.injEq]
    constructor
    · intro same
      subst time
      exact candidates_first program state nonempty
    · intro first
      have least := candidates_first program state nonempty
      exact Nat.le_antisymm (least.2 time first.1) (first.2 _ least.1)
  · rename_i empty
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨event, _⟩
      obtain ⟨candidate, chosen, _⟩ := candidates_before program state time event
      exact (empty ⟨candidate, chosen⟩).elim

theorem firstFar_first (program : Program degree) (state : State degree) {time : ℕ}
    (found : firstFar program state = some time) :
    hit program (((farNext program)^[time]) state) ∧
      ∀ earlier < time, stop program (((farNext program)^[earlier]) state) = false ∧
        feedback program (((farNext program)^[earlier]) state) = false := by
  have first := (firstFar_some_iff program state time).mp found
  refine ⟨first.1, ?_⟩
  intro earlier before
  have quiet : ¬ hit program (((farNext program)^[earlier]) state) := by
    intro event
    have tooLate := first.2 earlier event
    omega
  exact ⟨Bool.eq_false_iff.mpr (fun done => quiet (Or.inl done)),
    Bool.eq_false_iff.mpr (fun probed => quiet (Or.inr probed))⟩

theorem firstFar_none_clear (program : Program degree) (state : State degree)
    (absent : firstFar program state = none) (time : ℕ) :
    stop program (((farNext program)^[time]) state) = false ∧
      feedback program (((farNext program)^[time]) state) = false := by
  have quiet : ¬ hit program (((farNext program)^[time]) state) := by
    intro event
    obtain ⟨candidate, chosen, _⟩ := candidates_before program state time event
    have nonempty : (candidates program state).Nonempty := ⟨candidate, chosen⟩
    simp only [firstFar, nonempty, dite_true, reduceCtorEq] at absent
  exact ⟨Bool.eq_false_iff.mpr (fun done => quiet (Or.inl done)),
    Bool.eq_false_iff.mpr (fun probed => quiet (Or.inr probed))⟩


/-- Before actual feedback, the original observed execution follows the far orbit. -/
theorem iterate_eq_far (program : Program degree) (state : State degree) (rounds : ℕ)
    (clear : ∀ index < rounds, feedback program (((farNext program)^[index]) state) = false) :
    ((next program)^[rounds]) state = ((farNext program)^[rounds]) state := by
  induction rounds with
  | zero => rfl
  | succ rounds previous =>
    have before := previous (fun index bounded => clear index (by omega))
    rw [Function.iterate_succ_apply', before, Function.iterate_succ_apply']
    exact (feedback_false_iff_next_far program _).mp (clear rounds (by omega))

/-- First positive feedback or halt after one actual word; stopped inputs retain time zero. -/
def nextEvent (program : Program degree) (state : State degree) : Option (ℕ × State degree) :=
  if stop program state then some (0, state)
  else (firstFar program (next program state)).map fun time =>
    (time + 1, ((farNext program)^[time]) (next program state))

theorem nextEvent_sound (program : Program degree) (state : State degree)
    {time : ℕ} {target : State degree} (found : nextEvent program state = some (time, target)) :
    target = ((next program)^[time]) state ∧
      (stop program target = true ∨ feedback program target = true) ∧
      ∀ earlier, 0 < earlier → earlier < time →
        stop program (((next program)^[earlier]) state) = false ∧
          feedback program (((next program)^[earlier]) state) = false := by
  unfold nextEvent at found
  split_ifs at found with done
  · cases Option.some.inj found
    exact ⟨rfl, Or.inl done, fun earlier positive before => by omega⟩
  · obtain ⟨rounds, chosen, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have first := firstFar_first program (next program state) chosen
    have agrees := iterate_eq_far program (next program state) rounds (fun index bounded => (first.2 index bounded).2)
    refine ⟨?_, first.1, ?_⟩
    · rw [Function.iterate_succ_apply, agrees]
    · intro earlier positive before
      have preceding : earlier - 1 < rounds := by omega
      have safe := first.2 (earlier - 1) preceding
      have atEarlier := iterate_eq_far program (next program state) (earlier - 1)
        (fun index bounded => (first.2 index (lt_trans bounded preceding)).2)
      have stamp : earlier - 1 + 1 = earlier := by omega
      have sameOrbit : ((next program)^[earlier]) state =
          ((farNext program)^[earlier - 1]) (next program state) := by
        conv_lhs => rw [← stamp, Function.iterate_succ_apply]
        exact atEarlier
      rw [sameOrbit]
      exact safe

theorem nextEvent_none_clear (program : Program degree) (state : State degree)
    (absent : nextEvent program state = none) :
    stop program state = false ∧ ∀ time, 0 < time →
      stop program (((next program)^[time]) state) = false ∧
        feedback program (((next program)^[time]) state) = false := by
  by_cases done : stop program state = true
  · simp [nextEvent, done] at absent
  · have failed : firstFar program (next program state) = none := by
      simpa [nextEvent, done] using absent
    have clear := firstFar_none_clear program (next program state) failed
    refine ⟨Bool.eq_false_iff.mpr done, ?_⟩
    intro time positive
    have agrees := iterate_eq_far program (next program state) (time - 1) (fun index _ => (clear index).2)
    have stamp : time - 1 + 1 = time := by omega
    have sameOrbit : ((next program)^[time]) state =
        ((farNext program)^[time - 1]) (next program state) := by
      conv_lhs => rw [← stamp, Function.iterate_succ_apply]
      exact agrees
    rw [sameOrbit]
    exact clear (time - 1)

/-- All words before the exact feedback return are enabled by the original stopping rule. -/
theorem nextEvent_before (program : Program degree) (state : State degree)
    {time : ℕ} {target : State degree} (found : nextEvent program state = some (time, target)) :
    ∀ earlier < time, stop program (((next program)^[earlier]) state) = false := by
  intro earlier before
  by_cases initial : earlier = 0
  · subst earlier
    apply Bool.eq_false_iff.mpr
    intro done
    change stop program state = true at done
    have immediate := found
    rw [nextEvent, ite_eq_left done] at immediate
    have forced := Option.some.inj immediate
    have zero := congrArg Prod.fst forced
    change 0 = time at zero
    omega
  · exact ((nextEvent_sound program state found).2.2 earlier (by omega) before).1

/-- Empty feedback candidates certify divergence of the original geometric program. -/
theorem nextEvent_none_diverges (program : Program degree) (labels : Labels)
    (absent : nextEvent program (observe labels) = none) :
    ¬ (program.eval (Labels.prepare labels)).Dom := by
  have clear := nextEvent_none_clear program (observe labels) absent
  rw [native_dom, Observation.stopped_dom_iff]
  rintro ⟨time, finished⟩
  cases time with
  | zero => exact Bool.noConfusion (clear.1.symm.trans finished)
  | succ time => exact Bool.noConfusion ((clear.2 (time + 1) (by omega)).1.symm.trans finished)

/-- The safe excursion preserves the complete observed final result. -/
theorem nextEvent_eval_eq (program : Program degree) (state : State degree)
    {time : ℕ} {target : State degree} (found : nextEvent program state = some (time, target)) :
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

/-- The exact root-feedback return has the same halting domain as its native input. -/
theorem native_nextEvent_dom (program : Program degree) (labels : Labels)
    {time : ℕ} {target : State degree} (found : nextEvent program (observe labels) = some (time, target)) :
    (program.eval (Labels.prepare labels)).Dom ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) target).Dom := by
  rw [native_dom, nextEvent_eval_eq program (observe labels) found]

/-- The original path driver reaches the feedback endpoint with its full upper branch retained. -/
theorem nextEvent_native (program : Program degree) (labels : Labels)
    {time : ℕ} {target : State degree} (found : nextEvent program (observe labels) = some (time, target)) :
    ((program.advance^[time]) (Labels.prepare labels) =
      Labels.prepare ((program.nextInt^[time]) labels)) ∧
      observe ((program.nextInt^[time]) labels) = target := by
  have lifts : Function.Semiconj Labels.prepare program.nextInt program.advance :=
    fun labels => (Program.advance_prepareInt program labels).symm
  have roots : Function.Semiconj observe program.nextInt (next program) := observe_next program
  exact ⟨(lifts.iterate_right time labels).symm,
    (roots.iterate_right time labels).trans (nextEvent_sound program (observe labels) found).1.symm⟩

/-- The full branch endpoint is reached without executing past a stopping root. -/
theorem nextEvent_native_reaches (program : Program degree) (labels : Labels)
    {time : ℕ} {target : State degree} (found : nextEvent program (observe labels) = some (time, target)) :
    StateTransition.Reaches program.step (Labels.prepare labels)
      (Labels.prepare ((program.nextInt^[time]) labels)) :=
  Returns.native_reaches_of_safe program labels time (nextEvent_before program (observe labels) found)

/-- Exact feedback compression preserves the full native result, including its upper branch. -/
theorem native_eval_eq (program : Program degree) (labels : Labels)
    {time : ℕ} {target : State degree} (found : nextEvent program (observe labels) = some (time, target)) :
    program.eval (Labels.prepare labels) =
      program.eval (Labels.prepare ((program.nextInt^[time]) labels)) :=
  StateTransition.reaches_eval (nextEvent_native_reaches program labels found)

end Monodromy.Research.FeedbackReturns

namespace Monodromy.Research.FeedbackCounterexamples
open CoupledContinuation Returns NativeWords FeedbackReturns
/-- Two genuine conditional windings can cancel at an intersection. -/
def cancelling : Word := [(.zeroLeft, false), (.zeroRight, true)]

theorem cancellation :
    0 ∈ leftSupport cancelling ∧ 0 ∈ rightSupport cancelling ∧
      leftRead cancelling 0 = 1 ∧ rightRead cancelling 0 = -1 ∧
        Word.evalInt cancelling (((0, 0), 0) : Labels) = (((0, 0), 0) : Labels) := by decide

/-- A nonzero persistent upper write can be invisible to the finite router. -/
def doubleWrite : Word := [(.zeroLeft, false), (.zeroLeft, false)]

def doubled : Program 2 := ⟨fun _ => doubleWrite, fun _ => false⟩

theorem upper_write_without_feedback :
    Word.evalInt doubleWrite (((0, 1), 0) : Labels) = (((0, 1), 2) : Labels) ∧
      feedback doubled (((0, 1), 0) : State 2) = false := by decide

/-- The global probe union can name a line absent from the selected row. -/
def foreignRow : Program 2 :=
  ⟨fun root => if root = 0 then [] else [(.zeroLeft, false)], fun _ => false⟩

theorem foreign_row_event :
    event foreignRow (((0, 1), 0) : State 2) = true ∧
      leftSupport (foreignRow.table 0) = ∅ ∧ rightSupport (foreignRow.table 0) = ∅ ∧
        feedback foreignRow (((0, 1), 0) : State 2) = false := by decide

/-- Doubled conditional writes retain both true geometric probe families,
while their residue contribution vanishes on the degree-two router. -/
def ballistic : Program 2 :=
  ⟨fun _ => [(.zeroLeft, false), (.zeroLeft, false), (.zeroRight, false),
    (.zeroRight, false), (.left, false), (.right, true)], fun _ => false⟩

theorem ballistic_no_feedback (state : State 2) : feedback ballistic state = false := by
  rcases state with ⟨⟨left, right⟩, root⟩
  fin_cases root
  all_goals by_cases left_zero : left = 0 <;> by_cases right_zero : right = 0 <;>
    simp [feedback, next, observe, farTurn, ballistic, controlOffset, Word.evalInt,
      Gate.evalInt, Program.indexInt, left_zero, right_zero]

theorem active_without_root_feedback :
    Carrier.crossingCheck ballistic true 0 0 = true ∧
      (Carrier.crossInputs ballistic true 0 0).Infinite ∧
        ∀ state : State 2, feedback ballistic state = false := by
  have active : Carrier.crossingCheck ballistic true 0 0 = true := by decide
  exact ⟨active, (Carrier.crossingCheck_correct ballistic true 0 0).mp active, ballistic_no_feedback⟩

end Monodromy.Research.FeedbackCounterexamples


namespace Monodromy.Research.SilentPreprocessing

open CoupledContinuation Returns

/-- The vertical write is a full degree-two turn; the horizontal write changes the router. -/
def program : Program 2 :=
  ⟨fun root => if root = 0 then
    [(.zeroLeft, false), (.zeroLeft, false), (.zeroRight, false), (.right, true)] else [],
    fun _ => false⟩

theorem global_axes : leftEvents program = {0} ∧ rightEvents program = {0} := by decide

theorem feedback_axis (value : ℤ) :
    FeedbackReturns.feedback program (((0, value), 0) : State 2) = decide (value = 0) := by
  by_cases zero : value = 0
  all_goals simp [FeedbackReturns.feedback, next, observe, farTurn, program, NativeWords.controlOffset,
    Word.evalInt, Gate.evalInt, Program.indexInt, zero]

private theorem next_positive (value : ℤ) (positive : 0 < value) :
    next program (((0, value), 0) : State 2) = (((0, value - 1), 0) : State 2) := by
  have nonzero := ne_of_gt positive
  simp [next, observe, program, Word.evalInt, Gate.evalInt, Program.indexInt, nonzero, sub_eq_add_neg]

private theorem initial_orbit (height time : ℕ) (before : time ≤ height) :
    ((next program)^[time]) (((0, height), 0) : State 2) =
      (((0, (height : ℤ) - time), 0) : State 2) := by
  induction time with
  | zero => simp
  | succ time previous =>
    rw [Function.iterate_succ_apply', previous (by omega), next_positive _ (by omega)]
    congr 2
    push_cast
    ring

/-- The input is on the old global vertical section but has no root feedback.
This is preprocessing into the feedback section, rather than a return from a feedback source. -/
theorem silent_vertical_preprocessing (count : ℕ) :
    FeedbackReturns.feedback program (((0, (count + 1 : ℕ)), 0) : State 2) = false ∧
      FeedbackReturns.nextEvent program (((0, (count + 1 : ℕ)), 0) : State 2) =
        some (count + 1, (((0, 0), 0) : State 2)) := by
  let source : State 2 := ((0, (count + 1 : ℕ)), 0)
  have endpoint : ((next program)^[count + 1]) source = (((0, 0), 0) : State 2) := by
    simpa [source] using initial_orbit (count + 1) (count + 1) le_rfl
  have target_feedback : FeedbackReturns.feedback program (((0, 0), 0) : State 2) = true := by decide
  have quiet : ∀ time < count + 1,
      stop program (((next program)^[time]) source) = false ∧
        FeedbackReturns.feedback program (((next program)^[time]) source) = false := by
    intro time before
    rw [show ((next program)^[time]) source = (((0, ((count + 1 : ℕ) : ℤ) - time), 0) : State 2) from
      initial_orbit (count + 1) time (by omega)]
    constructor
    · rfl
    · rw [feedback_axis]
      apply decide_eq_false
      omega
  refine ⟨(quiet 0 (by omega)).2, ?_⟩
  cases found : FeedbackReturns.nextEvent program source with
  | none =>
    have clear := (FeedbackReturns.nextEvent_none_clear program source found).2 (count + 1) (by omega)
    rw [endpoint] at clear
    exact False.elim (Bool.noConfusion (clear.2.symm.trans target_feedback))
  | some result =>
    rcases result with ⟨time, target⟩
    have sound := FeedbackReturns.nextEvent_sound program source found
    have not_before : ¬ time < count + 1 := by
      intro before
      have clear := quiet time before
      rw [← sound.1] at clear
      rcases sound.2.1 with halted | active
      · exact Bool.noConfusion (clear.1.symm.trans halted)
      · exact Bool.noConfusion (clear.2.symm.trans active)
    have not_after : ¬ count + 1 < time := by
      intro after
      have clear := sound.2.2 (count + 1) (by omega) after
      rw [endpoint] at clear
      exact Bool.noConfusion (clear.2.symm.trans target_feedback)
    have same_time : time = count + 1 := by omega
    subst time
    have same_target : target = (((0, 0), 0) : State 2) := sound.1.trans endpoint
    subst target
    rfl

end Monodromy.Research.SilentPreprocessing
