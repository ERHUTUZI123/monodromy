module

public import Research.Iteration
public import Research.Holonomy
public import Mathlib.NumberTheory.Divisors

/-!
# Native event returns as exact affine tables

Every native program has an effective finite affine description of its event
returns. The section coordinate is the sum of the two existing deck coordinates;
the finite chart retains the probe axis and control root. No conserved character
or far-cycle hypothesis is used. The event section differs from the dispatch
section used by the arithmetic simulation in `Research.Iteration`. Clean dispatch
inputs lie on stop-or-event, and primitive-recursive section preparation places
both the decision theorem and the universal family in this same return calculus.
-/

@[expose] public section

namespace Monodromy.Research.NativeAffine

open CoupledContinuation Returns FarIntegral Symbolic

variable {degree : ℕ} [NeZero degree]

abbrev Chart (program : Program degree) := NativeDecision.Chart program
abbrev Control (program : Program degree) := NativeDecision.Control program

abbrev Related (program : Program degree) :=
  NativeDecision.Related program 1 1 (by decide) (by decide) (fun _ => 0)

def sourceConstant (program : Program degree) (chart : Chart program) : ℤ :=
  height 1 1 (fun _ => 0) (NativeDecision.chartPoint program chart, NativeDecision.chartRoot program chart)

def sourceInverse (program : Program degree) (chart : Chart program) : Affine :=
  .integer 1 (-sourceConstant program chart)

omit [NeZero degree] in
private theorem sourceInverse_exact (program : Program degree) (chart : Chart program) (level : ℤ) :
    (sourceInverse program chart).exact.eval level = true := by
  simp [sourceInverse, Affine.integer, Affine.exact, Guard.eval]

omit [NeZero degree] in
private theorem sourceInverse_eval (program : Program degree) (chart : Chart program) (level : ℤ) :
    (sourceInverse program chart).eval level = level + -sourceConstant program chart := by
  simp only [sourceInverse, Affine.integer_eval, one_mul]

omit [NeZero degree] in
private theorem sourceInverse_parameter (program : Program degree) (chart : Chart program) :
    inverseParameter (linear 1 1 (NativeDecision.chartDirection program chart))
      (height 1 1 (fun _ => 0) (NativeDecision.chartPoint program chart, NativeDecision.chartRoot program chart))
      (NativeDecision.chart_moving program 1 1 (by decide) (by decide) chart) = sourceInverse program chart := by
  have slope : linear 1 1 (NativeDecision.chartDirection program chart) = 1 := by
    cases chart <;> simp [NativeDecision.chartDirection, linear]
  simp only [slope, inverseParameter, sourceInverse, Affine.integer, sourceConstant]
  congr 1; simp

omit [NeZero degree] in
private theorem decoded_line (program : Program degree) (level : ℤ) (chart : Chart program)
    (state : State degree)
    (decoded : SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) = some state) :
    (NativeDecision.chartPoint program chart + (sourceInverse program chart).eval level •
      NativeDecision.chartDirection program chart, NativeDecision.chartRoot program chart) = state := by
  simpa only [sourceInverse_parameter] using NativeDecision.decoded_line program
    1 1 (by decide) (by decide) (fun _ => 0) level chart state decoded

def targetUpdate (program : Program degree) (chart : Chart program) (term : Candidate degree) :
    HeightTarget program → Affine
  | .inl _ => .integer 0 0
  | .inr (.inl (axis, _)) => term.right.translate (-sourceConstant program chart) axis.val
  | .inr (.inr (axis, _)) => term.left.translate (-sourceConstant program chart) axis.val

def compileEntry (program : Program degree) (chart : Chart program) (term : Candidate degree)
    (destination : Guard × HeightTarget program) : AffineDecision.Entry (Control program) where
  guard := .conj (sourceInverse program chart).exact
    (Guard.pullback (sourceInverse program chart) destination.1)
  update := targetUpdate program chart term destination.2
  target := some destination.2

def entries (program : Program degree) (chart : Chart program) : List (AffineDecision.Entry (Control program)) :=
  (nativeTable program (NativeDecision.chartPoint program chart)
    (NativeDecision.chartDirection program chart) (NativeDecision.chartRoot program chart)).flatMap fun term =>
      (targetPieces program term).map (compileEntry program chart term)

def table (program : Program degree) : Control program → List (AffineDecision.Entry (Control program))
  | none => []
  | some (.inl _) => [⟨.constant true, .integer 0 0, some (.inl ())⟩]
  | some (.inr chart) => entries program chart

omit [NeZero degree] in
private theorem compile_guard (program : Program degree) (chart : Chart program)
    (term : Candidate degree) (destination : Guard × HeightTarget program) (level : ℤ) :
    (compileEntry program chart term destination).guard.eval level =
      destination.1.eval ((sourceInverse program chart).eval level) := by
  change ((sourceInverse program chart).exact.eval level &&
    (Guard.pullback (sourceInverse program chart) destination.1).eval level) = _
  rw [sourceInverse_exact, Bool.true_and, Guard.pullback_eval _ _ _ (sourceInverse_exact program chart level)]

omit [NeZero degree] in
private theorem compile_data (program : Program degree) (chart : Chart program)
    (term : Candidate degree) (valid : term.Valid) (destination : Guard × HeightTarget program)
    (member : destination ∈ targetPieces program term) (level : ℤ)
    (enabled : destination.1.eval ((sourceInverse program chart).eval level) = true) :
    (compileEntry program chart term destination).update.exact.eval level = true ∧
      Related program (some (term.output ((sourceInverse program chart).eval level)).2)
        ((compileEntry program chart term destination).update.eval level,
          (compileEntry program chart term destination).target) := by
  rcases destination with ⟨guard, destination⟩
  have sound := targetPieces_sound program term valid ((sourceInverse program chart).eval level) member enabled
  have coordinates := valid ((sourceInverse program chart).eval level) sound.1
  cases destination with
  | inl marker =>
    constructor
    · simp [compileEntry, targetUpdate, Affine.integer, Affine.exact, Guard.eval]
    · exact ⟨_, rfl, sound.2⟩
  | inr targetChart =>
    cases targetChart with
    | inl axis =>
      have integral : term.right.exact.eval (level + -sourceConstant program chart) = true := by
        simpa only [sourceInverse_eval] using coordinates.2.2.2
      have new_exact := (term.right.translate_exact (-sourceConstant program chart) axis.1.val level).mpr integral
      have new_value := term.right.translate_eval (-sourceConstant program chart) axis.1.val level integral
      refine ⟨new_exact, ?_⟩
      refine ⟨_, rfl, sound.2.1, ?_⟩
      apply NativeDecision.matches_decode program 1 1 (by decide) (by decide) (fun _ => 0)
        _ (.inl axis) _ sound.2
      simp only [height, linear, one_mul, sub_zero, Candidate.output]
      have fixed : term.left.eval ((sourceInverse program chart).eval level) = axis.1.val := sound.2.2.2
      change _ = (term.right.translate (-sourceConstant program chart) axis.1.val).eval level
      rw [new_value, ← sourceInverse_eval, fixed]
      omega
    | inr axis =>
      have integral : term.left.exact.eval (level + -sourceConstant program chart) = true := by
        simpa only [sourceInverse_eval] using coordinates.2.2.1
      have new_exact := (term.left.translate_exact (-sourceConstant program chart) axis.1.val level).mpr integral
      have new_value := term.left.translate_eval (-sourceConstant program chart) axis.1.val level integral
      refine ⟨new_exact, ?_⟩
      refine ⟨_, rfl, sound.2.1, ?_⟩
      apply NativeDecision.matches_decode program 1 1 (by decide) (by decide) (fun _ => 0)
        _ (.inr axis) _ sound.2
      simp only [height, linear, one_mul, sub_zero, Candidate.output]
      have fixed : term.right.eval ((sourceInverse program chart).eval level) = axis.1.val := sound.2.2.2.2
      change _ = (term.left.translate (-sourceConstant program chart) axis.1.val).eval level
      rw [new_value, ← sourceInverse_eval, fixed]

theorem entries_sound (program : Program degree) (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) = some state)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program chart)
    (enabled : entry.enabled.eval level = true) :
    ∃ time target, nextEvent program state = some (time, target) ∧
      Related program (some target) (entry.update.eval level, entry.target) := by
  obtain ⟨term, term_member, mapped⟩ := List.mem_flatMap.mp member
  obtain ⟨destination, destination_member, rfl⟩ := List.mem_map.mp mapped
  have active := (Bool.and_eq_true_iff.mp enabled).1
  rw [compile_guard] at active
  have valid := nativeTable_valid program (NativeDecision.chartPoint program chart)
    (NativeDecision.chartDirection program chart) (NativeDecision.chartRoot program chart) term term_member
  have selected := targetPieces_sound program term valid _ destination_member active
  have found := nativeTable_each program (NativeDecision.chartPoint program chart)
    (NativeDecision.chartDirection program chart) (NativeDecision.chartRoot program chart)
    ((sourceInverse program chart).eval level) term term_member selected.1
  rw [decoded_line program level chart state decoded] at found
  exact ⟨_, _, found, (compile_data program chart term valid destination destination_member level active).2⟩

theorem entries_complete (program : Program degree) (level : ℤ) (chart : Chart program) (state : State degree)
    (decoded : SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) = some state)
    (result : ℕ × State degree) (found : nextEvent program state = some result) :
    ∃ entry ∈ entries program chart, entry.enabled.eval level = true := by
  let parameter := (sourceInverse program chart).eval level
  have line := decoded_line program level chart state decoded
  have found_line : nextEvent program (NativeDecision.chartPoint program chart + parameter •
      NativeDecision.chartDirection program chart, NativeDecision.chartRoot program chart) = some result := by
    rw [line]
    exact found
  obtain ⟨term, term_member, active⟩ := nativeTable_complete program
    (NativeDecision.chartPoint program chart) (NativeDecision.chartDirection program chart)
    (NativeDecision.chartRoot program chart) parameter result found_line
  have valid := nativeTable_valid program (NativeDecision.chartPoint program chart)
    (NativeDecision.chartDirection program chart) (NativeDecision.chartRoot program chart) term term_member
  have correct := nativeTable_each program (NativeDecision.chartPoint program chart)
    (NativeDecision.chartDirection program chart) (NativeDecision.chartRoot program chart)
    parameter term term_member active
  have hit := (nextEvent_sound program _ correct).2.1
  obtain ⟨destination, destination_member, destination_active⟩ :=
    targetPieces_complete program term valid parameter active hit
  refine ⟨compileEntry program chart term destination, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨term, term_member,
      List.mem_map.mpr ⟨destination, destination_member, rfl⟩⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨(compile_guard program chart term destination level).trans destination_active,
      (compile_data program chart term valid destination destination_member level destination_active).1⟩

theorem related_step (program : Program degree) (native : Option (State degree))
    (code : ℤ × Control program) (related : Related program native code) :
    Related program (Iteration.eventAdvance program native)
      (AffineDecision.step (table program) none code) := by
  rcases code with ⟨level, control⟩
  cases control with
  | none =>
    change native = none at related
    subst native
    simp [AffineDecision.step, AffineDecision.selected, table, Iteration.eventAdvance, Related,
      NativeDecision.Related]
  | some tag =>
    cases tag with
    | inl marker =>
      cases marker
      obtain ⟨state, rfl, stopped⟩ := related
      have advances : Iteration.eventAdvance program (some state) = some state := by
        simp [Iteration.eventAdvance, nextEvent, stopped]
      rw [advances]
      simpa [AffineDecision.step, AffineDecision.selected, table, AffineDecision.Entry.enabled,
        Affine.exact, Affine.integer, Guard.eval, Related, NativeDecision.Related] using
        (show ∃ target, some state = some target ∧ stop program target = true from ⟨state, rfl, stopped⟩)
    | inr chart =>
      obtain ⟨state, rfl, running, decoded⟩ := related
      cases chosen : AffineDecision.selected (table program) (level, some (.inr chart)) with
      | none =>
        have absent : nextEvent program state = none := by
          cases found : nextEvent program state with
          | none => rfl
          | some result =>
            obtain ⟨entry, member, enabled⟩ := entries_complete program level chart state decoded result found
            exact False.elim ((List.find?_eq_none.mp chosen) entry member enabled)
        simp [AffineDecision.step, chosen, Iteration.eventAdvance, absent, Related, NativeDecision.Related]
      | some entry =>
        have member : entry ∈ entries program chart := List.mem_of_find?_eq_some chosen
        have enabled := List.find?_some chosen
        change entry.enabled.eval level = true at enabled
        obtain ⟨time, target, found, target_related⟩ :=
          entries_sound program level chart state decoded entry member enabled
        have advances : Iteration.eventAdvance program (some state) = some target := by
          simp [Iteration.eventAdvance, found]
        rw [advances]
        simpa only [AffineDecision.step, chosen] using target_related

theorem related_iterate (program : Program degree) (native : Option (State degree))
    (code : ℤ × Control program) (related : Related program native code) (count : ℕ) :
    Related program (((Iteration.eventAdvance program)^[count]) native)
      (((AffineDecision.step (table program) none)^[count]) code) := by
  induction count with
  | zero => exact related
  | succ count previous =>
    simpa only [Function.iterate_succ_apply'] using related_step program _ _ previous

/-- The literal affine table preserves the native halting domain for every program. -/
theorem compiled_dom_iff (program : Program degree) (state : State degree)
    (code : ℤ × Control program) (related : Related program (some state) code) :
    (StateTransition.eval (Observation.stopped (AffineDecision.step (table program) none)
      (fun current => NativeDecision.accepting program current.2)) code).Dom ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  rw [Observation.stopped_dom_iff, Iteration.event_halting_iff]
  apply exists_congr
  intro count
  rw [NativeDecision.related_accepting program 1 1 (by decide) (by decide) (fun _ => 0) _ _
    (related_iterate program _ _ related count)]

instance controlDecidableEq (program : Program degree) : DecidableEq (Control program) := by
  let equality : ∀ A B : Finset ℤ, DecidableEq (Option (Unit ⊕ SectionCode.Chart degree A B)) :=
    fun A B => by
      let : DecidableEq (SectionCode.Chart degree A B) := inferInstance
      let : DecidableEq (Unit ⊕ SectionCode.Chart degree A B) := inferInstance
      infer_instance
  exact equality (leftEvents program) (rightEvents program)

/-- Replace finite effective domains by their exact constant actions before measuring gains. -/
def returnTable (program : Program degree) : Control program → List (AffineDecision.Entry (Control program)) :=
  AffineDecision.finiteTable (table program)

/-- A finite cycle test on the affine table compiled from the original native path words. -/
def check (program : Program degree) : Bool :=
  AffineDecision.cycleCheck (AffineDecision.orientTable (returnTable program))

/-- Encode the existing stopping-or-event section, with stopping roots taking priority. -/
def sectionCode (program : Program degree) (state : State degree) : ℤ × Control program :=
  if stop program state then (0, some (.inl ()))
  else match SectionCode.encode 1 1 (fun _ => 0) (leftEvents program) (rightEvents program) state with
    | none => (0, none)
    | some code => (code.1, some (.inr code.2))

theorem sectionCode_related (program : Program degree) (state : State degree)
    (hit : stop program state = true ∨ event program state = true) :
    Related program (some state) (sectionCode program state) := by
  by_cases finished : stop program state = true
  · simpa only [sectionCode, finished, ite_true] using
      (show Related program (some state) (0, some (.inl ())) from ⟨state, rfl, finished⟩)
  · have running : stop program state = false := Bool.eq_false_iff.mpr finished
    have probed : event program state = true := hit.resolve_left finished
    have present := (SectionCode.actual_event_iff program 1 1 (fun _ => 0) state).mpr probed
    obtain ⟨code, encoded⟩ := Option.isSome_iff_exists.mp present
    have decoded := SectionCode.actual_event_roundtrip program 1 1 (by decide) (by decide)
      (fun _ => 0) state probed
    rw [encoded] at decoded
    change SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) code = some state at decoded
    simpa only [sectionCode, running, Bool.false_eq_true, ite_false, encoded] using
      (show Related program (some state) (code.1, some (.inr code.2)) from ⟨state, rfl, running, decoded⟩)

/-- The exact table used by the cycle check has the same domain on this section. -/
theorem sectionCode_dom (program : Program degree) (state : State degree)
    (hit : stop program state = true ∨ event program state = true) :
    (StateTransition.eval (Observation.stopped (AffineDecision.step (returnTable program) none)
      (fun current => NativeDecision.accepting program current.2)) (sectionCode program state)).Dom ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  have same : AffineDecision.step (returnTable program) none = AffineDecision.step (table program) none :=
    funext (AffineDecision.finiteTable_step (table program) none)
  rw [same]
  exact compiled_dom_iff program state _ (sectionCode_related program state hit)

def sectionHalts (program : Program degree) (state : State degree) : Bool :=
  AffineDecision.signedCycleHalts (returnTable program) none (NativeDecision.accepting program)
    (sectionCode program state)

theorem sectionHalts_correct (program : Program degree) (checked : check program = true)
    (state : State degree) (hit : stop program state = true ∨ event program state = true) :
    sectionHalts program state = true ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom :=
  (AffineDecision.signedCycleHalts_correct (returnTable program) none rfl
    (NativeDecision.accepting program) checked (sectionCode program state)).trans
      (sectionCode_dom program state hit)

def halts (program : Program degree) (labels : Labels) : Bool :=
  match nextEvent program (observe labels) with
  | none => false
  | some result => sectionHalts program result.2

/-- Passing the computed cycle test decides halting of the original geometric execution. -/
theorem halts_correct (program : Program degree) (checked : check program = true) (labels : Labels) :
    halts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  cases found : nextEvent program (observe labels) with
  | none =>
    have diverges := nextEvent_none_diverges program labels found
    simp [halts, found, diverges]
  | some result =>
    have correct := sectionHalts_correct program checked result.2
      (nextEvent_sound program (observe labels) found).2.1
    rw [native_nextEvent_dom program labels found]
    simpa [halts, found] using correct

end Monodromy.Research.NativeAffine


namespace Monodromy.Research.SectionBridge

open CoupledContinuation Returns NativeWords

variable {m : ℕ} [NeZero m]

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

local instance (source : Counter.Program 3 m) : NeZero (Counter.Compression.size source) :=
  ⟨by have bounded := (Counter.Compression.dispatch source 0).isLt; omega⟩

theorem observe_label (left right : ℤ) (position : Fin m) (phase : Fin 3) :
    observe (((left, right), CounterContinuation.label position phase) : Labels) =
      ((left, right), finProdFinEquiv (position, phase)) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have residue := Program.indexInt_cast (degree := m * 3)
      (((left, right), CounterContinuation.label position phase) : Labels)
    change (_ : ℤ) = (CounterContinuation.label position phase) % (m * 3 : ℕ) at residue
    have bounded := (finProdFinEquiv (position, phase)).isLt
    rw [CounterContinuation.label, Int.emod_eq_of_lt (by omega) (by exact_mod_cast bounded)] at residue
    exact_mod_cast residue

omit [NeZero m] in
/-- The net profile, rather than mere occurrence of a zero gate, supplies the event line. -/
theorem dec_right_event (source : Counter.Program 2 m) (position zero nonzero : Fin m)
    (instruction : source position = .dec 1 zero nonzero) :
    0 ∈ rightEvents (CounterContinuation.compile source) := by
  let index : Fin (m * 3) := finProdFinEquiv (position, 0)
  have word : (CounterContinuation.compile source).table index =
      [(.control, false), (.zeroRight, false)] := by
    rw [CounterContinuation.compile_table_address]
    simp [CounterContinuation.instructionWord, instruction, Word.control, Word.atom, CounterContinuation.zeroGate]
  have running : (CounterContinuation.compile source).stop index = false := by
    rw [CounterContinuation.compile_stop_address]
    simp [CounterContinuation.stopping, CounterContinuation.instructionStop, instruction]
  apply Finset.mem_biUnion.mpr
  refine ⟨index, Finset.mem_univ _, ?_⟩
  simp only [running, Bool.false_eq_true, ite_false, word]
  decide

noncomputable def dispatchLabels (source : Counter.Program 3 m) (row : Fin m) (value : ℕ) : Labels :=
  (((value : ℤ), 0), CounterContinuation.label (Counter.Compression.dispatch source row) 0)

theorem dispatch_stop (source : Counter.Program 3 m) (row : Fin m) (value : ℕ) :
    stop (NativeFirstReturn.native source) (observe (dispatchLabels source row value)) =
      (match source row with | .halt => true | _ => false) := by
  rw [dispatchLabels, observe_label]
  change (CounterContinuation.compile (Counter.Compression.program source)).stop
    (finProdFinEquiv (Counter.Compression.dispatch source row, 0)) = _
  rw [CounterContinuation.compile_stop_address]
  simp only [CounterContinuation.stopping, ite_true]
  rw [Counter.Compression.program_dispatch]
  split <;> rename_i chosen
  all_goals simp only [CounterContinuation.instructionStop, chosen]

/-- Every live clean dispatch point lies on the original program's net probe section. -/
theorem dispatch_event (source : Counter.Program 3 m) (row : Fin m) (value : ℕ)
    (live : source row ≠ .halt) :
    event (NativeFirstReturn.native source) (observe (dispatchLabels source row value)) = true := by
  have dispatch : ∃ target, Counter.Compression.program source (Counter.Compression.dispatch source row) =
      .dec 1 target target := by
    rw [Counter.Compression.program_dispatch]
    split
    next stopped => exact False.elim (live stopped)
    next register next selected => exact ⟨_, rfl⟩
    next register zero nonzero selected => exact ⟨_, rfl⟩
  obtain ⟨target, instruction⟩ := dispatch
  have probed := dec_right_event (Counter.Compression.program source)
    (Counter.Compression.dispatch source row) target target instruction
  apply decide_eq_true
  exact Or.inr probed

/-- Halt and live dispatch cases share the already established event-return section. -/
theorem dispatch_on_section (source : Counter.Program 3 m) (row : Fin m) (value : ℕ) :
    stop (NativeFirstReturn.native source) (observe (dispatchLabels source row value)) = true ∨
      event (NativeFirstReturn.native source) (observe (dispatchLabels source row value)) = true := by
  by_cases stopped : source row = .halt
  · left; rw [dispatch_stop, stopped]
  · exact Or.inr (dispatch_event source row value stopped)

end Monodromy.Research.SectionBridge

namespace Monodromy.Research.Returns

open CoupledContinuation

variable {degree : ℕ} [NeZero degree]

/-- A proof certificate of consecutive original events, retaining their exact total word time. -/
inductive EventTrace (program : Program degree) : ℕ → State degree → State degree → Prop
  | refl (state : State degree) : EventTrace program 0 state state
  | cons {first middle last : State degree} {time rest : ℕ}
      (found : nextEvent program first = some (time, middle)) (positive : 0 < time)
      (tail : EventTrace program rest middle last) : EventTrace program (time + rest) first last

/-- Each certificate follows the unchanged native word dynamics for exactly its recorded time. -/
theorem EventTrace.word_iterate (program : Program degree) {words : ℕ} {first last : State degree}
    (trace : EventTrace program words first last) : ((next program)^[words]) first = last := by
  induction trace with
  | refl state => rfl
  | @cons first middle last time rest found positive tail previous =>
    rw [Nat.add_comm, Function.iterate_add_apply, ← (nextEvent_sound program first found).1]
    exact previous

/-- Consecutive first events give consecutive iterations, including every intermediate event. -/
theorem EventTrace.event_iterate (program : Program degree) {words : ℕ} {first last : State degree}
    (trace : EventTrace program words first last) :
    ∃ count : ℕ, (0 < words → 0 < count) ∧
      ((Iteration.eventAdvance program)^[count]) (some first) = some last := by
  induction trace with
  | refl state => exact ⟨0, by omega, rfl⟩
  | @cons first middle last time rest found positive tail previous =>
    obtain ⟨count, _, reached⟩ := previous
    have departure : Iteration.eventAdvance program (some first) = some middle := by
      simp [Iteration.eventAdvance, found]
    refine ⟨count + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, departure]
    exact reached

private theorem nextEvent_time_positive (program : Program degree) (state : State degree)
    (running : stop program state = false) {time : ℕ} {target : State degree}
    (found : nextEvent program state = some (time, target)) : 0 < time := by
  have mapped : (firstFar program (next program state)).map
      (fun count => (count + 1, ((farNext program)^[count]) (next program state))) =
        some (time, target) := by simpa [nextEvent, running] using found
  obtain ⟨count, _, same⟩ := Option.map_eq_some_iff.mp mapped
  have stamp := congrArg Prod.fst same
  change count + 1 = time at stamp
  omega

/-- Every enabled finite word run ending on stop-or-E decomposes into actual first events. -/
theorem endpoint_eventTrace (program : Program degree) (words : ℕ) :
    ∀ first last : State degree, ((next program)^[words]) first = last →
      (stop program last = true ∨ event program last = true) →
      (∀ index < words, stop program (((next program)^[index]) first) = false) →
        EventTrace program words first last := by
  induction words using Nat.strong_induction_on with
  | h words previous =>
    intro first last endpoint hit safe
    by_cases zero : words = 0
    · subst words
      cases endpoint
      exact EventTrace.refl first
    · have positive : 0 < words := by omega
      have running : stop program first = false := safe 0 positive
      cases found : nextEvent program first with
      | none =>
        have clear := (nextEvent_none_clear program first found).2 words positive
        rw [endpoint] at clear
        rcases hit with stopped | probed
        · exact False.elim (Bool.noConfusion (clear.1.symm.trans stopped))
        · exact False.elim (Bool.noConfusion (clear.2.symm.trans probed))
      | some pair =>
        obtain ⟨time, middle⟩ := pair
        have time_positive := nextEvent_time_positive program first running found
        have time_bounded : time ≤ words := by
          by_contra exceeds
          have clear := (nextEvent_sound program first found).2.2 words positive (by omega)
          rw [endpoint] at clear
          rcases hit with stopped | probed
          · exact Bool.noConfusion (clear.1.symm.trans stopped)
          · exact Bool.noConfusion (clear.2.symm.trans probed)
        have remaining : ((next program)^[words - time]) middle = last := by
          rw [(nextEvent_sound program first found).1, ← Function.iterate_add_apply,
            Nat.sub_add_cancel time_bounded]
          exact endpoint
        have safe_tail : ∀ index < words - time,
            stop program (((next program)^[index]) middle) = false := by
          intro index bounded
          rw [(nextEvent_sound program first found).1, ← Function.iterate_add_apply]
          exact safe (index + time) (by omega)
        have tail := previous (words - time) (by omega) middle last remaining hit safe_tail
        have stamp : time + (words - time) = words := by omega
        simpa only [stamp] using EventTrace.cons found time_positive tail

end Monodromy.Research.Returns



noncomputable section

namespace Monodromy.Research.SectionBridge

open Turing CoupledContinuation Returns

local instance (source : ToPartrec.Code) :
    NeZero (Counter.Compression.size (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))) :=
  ⟨by have bounded := (Counter.Compression.dispatch
      (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

theorem input_on_section (source : ToPartrec.Code) (input : ℕ) :
    stop (TwoPrimeBoundary.program source) (observe (TwoPrimeBoundary.inputLabels source input)) = true ∨
      event (TwoPrimeBoundary.program source) (observe (TwoPrimeBoundary.inputLabels source input)) = true := by
  have labels : TwoPrimeBoundary.inputLabels source input =
      dispatchLabels (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))
        (NativeInterface.initial source input).pc (TwoPrimeReturn.code (NativeInterface.initial source input)) := by
    apply prepare_injective
    change Labels.prepare (TwoPrimeBoundary.inputLabels source input) = Labels.prepare _
    rw [TwoPrimeBoundary.input_prepare, TwoPrimeReturn.iota_point]
    rfl
  rw [labels]
  exact dispatch_on_section (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) _ _

def initialCode (source : ToPartrec.Code) (input : ℕ) : ℤ × NativeAffine.Control (TwoPrimeBoundary.program source) :=
  NativeAffine.sectionCode (TwoPrimeBoundary.program source) (observe (TwoPrimeBoundary.inputLabels source input))

/-- Upper and lower bounds refer to the same compiled native event table and execution. -/
theorem every_partrec_event_domain {function : ℕ → Part ℕ} (effective : Partrec function) :
    ∃ source : ToPartrec.Code, ∀ input : ℕ,
      (StateTransition.eval (Observation.stopped
        (AffineDecision.step (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none)
        (fun current => NativeDecision.accepting (TwoPrimeBoundary.program source) current.2))
        (initialCode source input)).Dom ↔ (function input).Dom := by
  obtain ⟨source, domains⟩ := TwoPrimeBoundary.every_partrec_domain effective
  refine ⟨source, fun input => ?_⟩
  exact (NativeAffine.sectionCode_dom (TwoPrimeBoundary.program source)
    (observe (TwoPrimeBoundary.inputLabels source input)) (input_on_section source input)).trans
      ((native_dom (TwoPrimeBoundary.program source) (TwoPrimeBoundary.inputLabels source input)).symm.trans
        (domains input))

end Monodromy.Research.SectionBridge

end


namespace Monodromy.Research.SectionBridge

open CoupledContinuation Returns NativeWords FarIntegral

variable {m : ℕ}

private theorem free_append {first second : Word} (left : first.ProbeFree) (right : second.ProbeFree) :
    (first ++ second).ProbeFree := by
  induction first with
  | nil => exact right
  | cons atom rest previous => exact ⟨left.1, previous left.2⟩

private theorem control_free (amount : ℤ) : (Word.control amount).ProbeFree := by
  have repeated : ∀ count : ℕ, ∀ backward : Bool,
      Word.ProbeFree (List.replicate count (Gate.control, backward)) := by
    intro count
    induction count with
    | zero => intro _; trivial
    | succ count previous => intro backward; exact ⟨trivial, previous backward⟩
  cases amount <;> exact repeated _ _

private theorem memory_free (register : Fin 2) (backward : Bool) :
    (Word.atom (CounterContinuation.memoryGate register) backward).ProbeFree := by
  fin_cases register <;> simp [Word.atom, CounterContinuation.memoryGate, Word.ProbeFree, Gate.ProbeFree]

private theorem profiles_free (word : Word) (free : word.ProbeFree) (value : ℤ) :
    (normalForm word).leftProfile value = 0 ∧ (normalForm word).rightProfile value = 0 := by
  have profiles := normalForm_profiles_probeFree word free
  rw [profiles.1, profiles.2]
  exact ⟨rfl, rfl⟩

/-- In the existing compiler, no word shifts a zero probe away from the zero axis. -/
theorem instruction_profiles_zero (source : Counter.Program 2 m) (position : Fin m)
    (phase : Fin 3) (value : ℤ) (nonzero : value ≠ 0) :
    (normalForm (CounterContinuation.instructionWord source position phase)).leftProfile value = 0 ∧
      (normalForm (CounterContinuation.instructionWord source position phase)).rightProfile value = 0 := by
  cases instruction : source position with
  | halt => simp [CounterContinuation.instructionWord, instruction, normalForm]
  | inc register target =>
    fin_cases phase
    · exact profiles_free _ (by
        simpa [CounterContinuation.instructionWord, instruction] using control_free 1) value
    · apply profiles_free
      simpa [CounterContinuation.instructionWord, instruction] using
        free_append (memory_free register false)
          (control_free (CounterContinuation.label target 0 - CounterContinuation.label position 1))
    · simp [CounterContinuation.instructionWord, instruction, normalForm]
  | dec register zero target =>
    fin_cases phase
    · fin_cases register <;>
        simp [CounterContinuation.instructionWord, instruction, Word.control, Word.atom,
          CounterContinuation.zeroGate, normalForm, Form.prepend, nonzero]
    · apply profiles_free
      simpa [CounterContinuation.instructionWord, instruction] using
        free_append (memory_free register true)
          (control_free (CounterContinuation.label target 0 - CounterContinuation.label position 1))
    · exact profiles_free _ (by
        simpa [CounterContinuation.instructionWord, instruction] using
          control_free (CounterContinuation.label zero 0 - CounterContinuation.label position 2)) value

/-- The support claim concerns the actual net returned profiles of all compiled rows. -/
theorem compile_events_zero (source : Counter.Program 2 m) :
    leftEvents (CounterContinuation.compile source) ⊆ {0} ∧
      rightEvents (CounterContinuation.compile source) ⊆ {0} := by
  have profiles (index : Fin (m * 3)) (value : ℤ) (nonzero : value ≠ 0) :
      (normalForm ((CounterContinuation.compile source).table index)).leftProfile value = 0 ∧
        (normalForm ((CounterContinuation.compile source).table index)).rightProfile value = 0 := by
    obtain ⟨⟨position, phase⟩, rfl⟩ :=
      (finProdFinEquiv : Fin m × Fin 3 ≃ Fin (m * 3)).surjective index
    rw [CounterContinuation.compile_table_address]
    exact instruction_profiles_zero source position phase value nonzero
  constructor
  · intro value member
    apply Finset.mem_singleton.mpr
    by_contra nonzero
    obtain ⟨index, _, inside_support⟩ := Finset.mem_biUnion.mp member
    cases stopped : (CounterContinuation.compile source).stop index with
    | true => simp [stopped] at inside_support
    | false =>
      have active : (normalForm ((CounterContinuation.compile source).table index)).leftProfile value ≠ 0 := by
        simpa [stopped, leftSupport_eq, Finsupp.mem_support_iff] using inside_support
      exact active (profiles index value nonzero).1
  · intro value member
    apply Finset.mem_singleton.mpr
    by_contra nonzero
    obtain ⟨index, _, inside_support⟩ := Finset.mem_biUnion.mp member
    cases stopped : (CounterContinuation.compile source).stop index with
    | true => simp [stopped] at inside_support
    | false =>
      have active : (normalForm ((CounterContinuation.compile source).table index)).rightProfile value ≠ 0 := by
        simpa [stopped, rightSupport_eq, Finsupp.mem_support_iff] using inside_support
      exact active (profiles index value nonzero).2

variable [NeZero m]

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

private theorem positive_section_code (source : Counter.Program 2 m) (value control : ℤ)
    (nonzero : value ≠ 0) :
    NativeAffine.sectionCode (CounterContinuation.compile source) (observe (((value, 0), control) : Labels)) =
      ((NativeAffine.sectionCode (CounterContinuation.compile source) (observe (((1, 0), control) : Labels))).1 * value,
        (NativeAffine.sectionCode (CounterContinuation.compile source) (observe (((1, 0), control) : Labels))).2) := by
  let program := CounterContinuation.compile source
  have outside : value ∉ leftEvents program := by
    intro inside
    exact nonzero (Finset.mem_singleton.mp ((compile_events_zero source).1 inside))
  have one_outside : (1 : ℤ) ∉ leftEvents program := by
    intro inside
    have impossible := Finset.mem_singleton.mp ((compile_events_zero source).1 inside)
    norm_num at impossible
  let root := Program.indexInt (m * 3) (((0, 0), control) : Labels)
  change NativeAffine.sectionCode program ((value, 0), root) =
    ((NativeAffine.sectionCode program ((1, 0), root)).1 * value,
      (NativeAffine.sectionCode program ((1, 0), root)).2)
  by_cases stopped : program.stop root = true
  · simp [NativeAffine.sectionCode, stop, stopped]
  · have running : program.stop root = false := Bool.eq_false_iff.mpr stopped
    by_cases supported : (0 : ℤ) ∈ rightEvents program
    all_goals simp [NativeAffine.sectionCode, stop, running, SectionCode.encode,
      outside, one_outside, supported, height, linear]

end Monodromy.Research.SectionBridge

noncomputable section

namespace Monodromy.Research.SectionBridge

open Turing CoupledContinuation Returns

local instance (source : ToPartrec.Code) :
    NeZero (Counter.Compression.size (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))) :=
  ⟨by have bounded := (Counter.Compression.dispatch
      (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

/-- The finite lookup chooses the same chart using a fixed positive test memory. -/
def headCode (source : ToPartrec.Code) (letter : Fin NativeInterface.letters) :
    ℤ × NativeAffine.Control (TwoPrimeBoundary.program source) :=
  NativeAffine.sectionCode (TwoPrimeBoundary.program source)
    (observe (((1, 0), TwoPrimeBoundary.inputControl source letter) : Labels))

theorem initialCode_head (source : ToPartrec.Code) (input : ℕ) :
    initialCode source input =
      ((headCode source (NativeInterface.word input).headI).1 *
        Int.ofNat (2 ^ (3 ^ NativeInterface.rightCode input)),
        (headCode source (NativeInterface.word input).headI).2) := by
  have positive : 0 < (2 : ℕ) ^ (3 ^ NativeInterface.rightCode input) := pow_pos (by decide) _
  have nonzero : Int.ofNat (2 ^ (3 ^ NativeInterface.rightCode input)) ≠ 0 := by
    change ((2 ^ (3 ^ NativeInterface.rightCode input) : ℕ) : ℤ) ≠ 0
    exact_mod_cast Nat.ne_of_gt positive
  exact positive_section_code
    (Counter.Compression.program (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)))
    _ _ nonzero

/-- The common affine event table receives primitive-recursive input data. -/
theorem initialCode_primrec (source : ToPartrec.Code)
    [Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source))] :
    Primrec (initialCode source) := by
  have memory : Primrec (fun input : ℕ => Int.ofNat (2 ^ (3 ^ NativeInterface.rightCode input))) :=
    IntegerPrimrec.ofNat.comp ((PrimeReadout.primrec_power 2).comp
      ((PrimeReadout.primrec_power 3).comp NativeInterface.primrec_rightCode))
  have head : Primrec (fun input : ℕ => (NativeInterface.word input).headI) :=
    Primrec.list_headI.comp NativeInterface.primrec_word
  have rows : ∀ letter : Fin NativeInterface.letters,
      Primrec (fun value : ℤ => ((headCode source letter).1 * value, (headCode source letter).2)) :=
    fun letter => (IntegerPrimrec.scale (headCode source letter).1).pair (Primrec.const (headCode source letter).2)
  exact ((Primrec.fin_curry₁.mpr rows).comp head memory).of_eq
    (fun input => (initialCode_head source input).symm)

/-- A standard finite control presentation closes the effective input-domain correspondence. -/
theorem every_partrec_effective_event_domain {function : ℕ → Part ℕ} (effective : Partrec function) :
    ∃ source : ToPartrec.Code, ∃ coding : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)),
      letI : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)) := coding
      Primrec (initialCode source) ∧ ∀ input : ℕ,
        (StateTransition.eval (Observation.stopped
          (AffineDecision.step (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none)
          (fun current => NativeDecision.accepting (TwoPrimeBoundary.program source) current.2))
          (initialCode source input)).Dom ↔ (function input).Dom := by
  obtain ⟨source, domains⟩ := every_partrec_event_domain effective
  let coding : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)) :=
    Primcodable.ofEquiv (Fin (Fintype.card (NativeAffine.Control (TwoPrimeBoundary.program source))))
      (Fintype.equivFin (NativeAffine.Control (TwoPrimeBoundary.program source)))
  refine ⟨source, coding, ?_⟩
  let := coding
  exact ⟨initialCode_primrec source, domains⟩

/-- One actual native event table has undecidable halting, with effective finite-control input coding. -/
theorem exists_undecidable_event_halting :
    ∃ source : ToPartrec.Code, ∃ coding : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)),
      letI : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)) := coding
      ¬ ComputablePred (fun code : ℤ × NativeAffine.Control (TwoPrimeBoundary.program source) =>
        (StateTransition.eval (Observation.stopped
          (AffineDecision.step (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none)
          (fun current => NativeDecision.accepting (TwoPrimeBoundary.program source) current.2)) code).Dom) := by
  obtain ⟨source, coding, specification⟩ := every_partrec_effective_event_domain ForwardBoundary.hardFunction_partrec
  refine ⟨source, coding, ?_⟩
  let := coding
  obtain ⟨input_primitive, domains⟩ := specification
  intro decision
  have input_decision := ForwardBoundary.computablePred_comp decision input_primitive.to_comp
  exact ForwardBoundary.hardFunction_undecidable (input_decision.of_eq domains)

end Monodromy.Research.SectionBridge

end


namespace Monodromy.Research.NativeAffine

open CoupledContinuation Returns FarIntegral Symbolic
variable {degree : ℕ} [NeZero degree]

/-- Orientation of an existing canonical probe chart. -/
def chartVertical (program : Program degree) : Chart program → Bool
  | .inl _ => true
  | .inr _ => false

/-- Horizontal encodings omit the finitely many intersections assigned to vertical charts. -/
def sourceExceptions (program : Program degree) : Chart program → Finset ℤ
  | .inl _ => ∅
  | .inr (axis, _) => (leftEvents program).image fun point => point + axis.val

omit [NeZero degree] in
theorem source_decode (program : Program degree) (chart : Chart program) (level : ℤ)
    (outside : level ∉ sourceExceptions program chart) :
    SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) =
      some (ParallelReturn.point (chartVertical program chart) (sourceConstant program chart)
        (level - sourceConstant program chart), NativeDecision.chartRoot program chart) := by
  rcases chart with ⟨axis, root⟩ | ⟨axis, root⟩
  · simp [SectionCode.decode, inverseParameter, Affine.exact, Affine.eval, Affine.numerator,
      Guard.eval, chartVertical, sourceConstant, NativeDecision.chartPoint,
      NativeDecision.chartRoot, height, linear, ParallelReturn.point, sub_eq_add_neg]
  · have absent : level - axis.val ∉ leftEvents program := by
      intro inside
      apply outside
      exact Finset.mem_image.mpr ⟨level - axis.val, inside, by omega⟩
    simpa [SectionCode.decode, inverseParameter, Affine.exact, Affine.eval, Affine.numerator,
      Guard.eval, chartVertical, sourceConstant, NativeDecision.chartPoint,
      NativeDecision.chartRoot, height, linear, ParallelReturn.point, sub_eq_add_neg] using absent

omit [NeZero degree] in
theorem decoded_support (program : Program degree) (chart : Chart program) (level : ℤ)
    (state : State degree)
    (decoded : SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) = some state) :
    ParallelReturn.fixedCoord (chartVertical program chart) state.1 ∈
      ParallelReturn.supports program (chartVertical program chart) := by
  rcases chart with ⟨axis, root⟩ | ⟨axis, root⟩
  · simp only [SectionCode.decode] at decoded
    split at decoded
    · cases Option.some.inj decoded
      exact axis.property
    · contradiction
  · simp only [SectionCode.decode] at decoded
    split at decoded
    · split at decoded
      · contradiction
      · cases Option.some.inj decoded
        exact axis.property
    · contradiction

/-- An unbounded, genuinely parallel native event entry has unit affine slope.
The conclusion is forced by actual path execution and its finite geometric displacement spectrum. -/
theorem entries_parallel_slope (program : Program degree) (sourceChart targetChart : Chart program)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program sourceChart)
    (destination : entry.target = some (.inr targetChart))
    (parallel : chartVertical program sourceChart = chartVertical program targetChart)
    (unbounded : entry.enabled.isBounded = false) :
    entry.update.slope = entry.update.denominator := by
  apply entry.update.slope_eq_denominator_of_unbounded_guard entry.enabled
    (sourceExceptions program sourceChart)
    (ParallelReturn.heightSpectrum program (chartVertical program sourceChart)
      (sourceConstant program sourceChart) (NativeDecision.chartRoot program sourceChart)) unbounded
  · intro level enabled
    exact (Bool.and_eq_true_iff.mp enabled).2
  · intro level enabled outside
    let source : State degree :=
      (ParallelReturn.point (chartVertical program sourceChart) (sourceConstant program sourceChart)
        (level - sourceConstant program sourceChart), NativeDecision.chartRoot program sourceChart)
    have decoded := source_decode program sourceChart level outside
    obtain ⟨time, target, found, related⟩ := entries_sound program level sourceChart source decoded entry member enabled
    rw [destination] at related
    change ∃ state, some target = some state ∧ stop program state = false ∧
      SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
        (leftEvents program) (rightEvents program) (entry.update.eval level, targetChart) = some state at related
    obtain ⟨state, equal, running, target_decoded⟩ := related
    cases Option.some.inj equal
    have target_parallel : ParallelReturn.fixedCoord (chartVertical program sourceChart) target.1 ∈
        ParallelReturn.supports program (chartVertical program sourceChart) := by
      rw [parallel]
      exact decoded_support program targetChart _ target target_decoded
    have actual := ParallelReturn.nextEvent_height_mem program (chartVertical program sourceChart)
      (sourceConstant program sourceChart) (level - sourceConstant program sourceChart)
      (NativeDecision.chartRoot program sourceChart) time target found running target_parallel
    have target_height := (SectionCode.encode_decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (entry.update.eval level, targetChart) target target_decoded).1
    have height_eq : target.1.1 + target.1.2 = entry.update.eval level := by
      simpa only [height, linear, one_mul, sub_zero] using target_height
    have source_sum : sourceConstant program sourceChart +
        (level - sourceConstant program sourceChart) = level := by omega
    rw [height_eq, source_sum] at actual
    exact actual

end Monodromy.Research.NativeAffine


namespace Monodromy.Research.NativeAffine

open CoupledContinuation Returns FarIntegral Symbolic

variable {degree : ℕ} [NeZero degree]

def chartTangent (program : Program degree) (chart : Chart program) : ℤ × ℤ :=
  ParallelReturn.point (chartVertical program chart) 0 1

def carrierDrift (program : Program degree) (chart : Chart program) : ℤ × ℤ :=
  cycleDrift program
    (Carrier.base program (chartVertical program chart) (sourceConstant program chart)
      (NativeDecision.chartRoot program chart),
      Carrier.root program (chartVertical program chart) (sourceConstant program chart)
        (NativeDecision.chartRoot program chart))

def carrierExceptions (program : Program degree) (chart : Chart program) : Finset ℤ :=
  sourceExceptions program chart ∪
    (Carrier.exceptions program (chartVertical program chart) (NativeDecision.chartRoot program chart)).image
      (fun parameter => parameter + sourceConstant program chart)

omit [NeZero degree] in
private theorem decoded_point (program : Program degree) (level : ℤ) (chart : Chart program)
    (state : State degree)
    (decoded : SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
      (leftEvents program) (rightEvents program) (level, chart) = some state) :
    state.1 = ParallelReturn.point (chartVertical program chart) (sourceConstant program chart)
      (level - sourceConstant program chart) := by
  have actual := congrArg Prod.fst (NativeDecision.decoded_line program
    1 1 (by decide) (by decide) (fun _ => 0) level chart state decoded)
  rcases chart with ⟨axis, root⟩ | ⟨axis, root⟩
  all_goals simpa [sourceConstant, NativeDecision.chartPoint, NativeDecision.chartDirection,
    NativeDecision.chartRoot, chartVertical, height, linear, inverseParameter,
    Affine.eval, Affine.numerator, ParallelReturn.point, sub_eq_add_neg] using actual.symm

private theorem point_affine (vertical : Bool) (fixed parameter : ℤ) :
    ParallelReturn.point vertical fixed (parameter - fixed) =
      ParallelReturn.point vertical fixed 0 - fixed • ParallelReturn.point vertical 0 1 +
        parameter • ParallelReturn.point vertical 0 1 := by
  cases vertical <;> simp [ParallelReturn.point, Prod.add_def, sub_eq_add_neg, add_comm]

private theorem translate_base (base direction : ℤ × ℤ) (fixed parameter : ℤ) :
    base + (parameter - fixed) • direction = (base - fixed • direction) + parameter • direction := by
  rw [sub_smul]
  abel

/-- An actual unbounded cross-axis event entry has the determinant coefficient of its own carrier. -/
theorem entries_transverse_slope (program : Program degree) (sourceChart targetChart : Chart program)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program sourceChart)
    (destination : entry.target = some (.inr targetChart))
    (transverse : chartVertical program sourceChart ≠ chartVertical program targetChart)
    (unbounded : entry.enabled.isBounded = false) :
    Transverse.wedge (carrierDrift program sourceChart) (chartTangent program targetChart) ≠ 0 ∧
      Transverse.wedge (carrierDrift program sourceChart) (chartTangent program targetChart) * entry.update.slope =
        Transverse.wedge (carrierDrift program sourceChart) (chartTangent program sourceChart) * entry.update.denominator := by
  let fixed := sourceConstant program sourceChart
  let tangent := chartTangent program sourceChart
  let targetFixed := sourceConstant program targetChart
  let targetTangent := chartTangent program targetChart
  let base := Carrier.base program (chartVertical program sourceChart) fixed
    (NativeDecision.chartRoot program sourceChart)
  let root := Carrier.root program (chartVertical program sourceChart) fixed
    (NativeDecision.chartRoot program sourceChart)
  let domain : Set ℤ := {level | entry.enabled.eval level = true} \
    (↑(carrierExceptions program sourceChart) : Set ℤ)
  obtain ⟨initial, drift, moving, enabled⟩ := entry.enabled.unbounded_progression unbounded
  have injective : Function.Injective (fun rounds : ℕ => initial + (rounds : ℤ) * drift) := by
    intro first second same
    have equal : (first : ℤ) = second :=
      Int.eq_of_mul_eq_mul_right moving (add_left_cancel same)
    exact_mod_cast equal
  have infinite : ({level : ℤ | entry.enabled.eval level = true} : Set ℤ).Infinite :=
    (Set.infinite_range_of_injective injective).mono (by
      rintro level ⟨rounds, rfl⟩
      exact enabled rounds)
  have infinite_domain : domain.Infinite := infinite.sdiff (carrierExceptions program sourceChart).finite_toSet
  have cross : Transverse.wedge tangent targetTangent ≠ 0 := by
    rcases sourceChart with ⟨axis, root⟩ | ⟨axis, root⟩ <;>
      rcases targetChart with ⟨other, targetRoot⟩ | ⟨other, targetRoot⟩ <;>
      simp_all [tangent, targetTangent, chartTangent, chartVertical, ParallelReturn.point, Transverse.wedge]
  have integral : ∀ level ∈ domain, entry.update.exact.eval level = true := by
    intro level present
    exact (Bool.and_eq_true_iff.mp present.1).2
  have endpoints : ∀ level ∈ domain, ∃ time,
      (((farNext program)^[time]) (base - fixed • tangent + level • tangent, root)).1 =
        (ParallelReturn.point (chartVertical program targetChart) targetFixed 0 -
          targetFixed • targetTangent) + entry.update.eval level • targetTangent := by
    intro level present
    have active : entry.enabled.eval level = true := present.1
    have outside_source : level ∉ sourceExceptions program sourceChart := by
      intro excluded
      exact present.2 (Finset.mem_union.mpr (Or.inl excluded))
    have outside_profile : level - fixed ∉
        Carrier.exceptions program (chartVertical program sourceChart) (NativeDecision.chartRoot program sourceChart) := by
      intro excluded
      apply present.2
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨level - fixed, excluded, by dsimp only [fixed]; omega⟩
    let source : State degree :=
      (ParallelReturn.point (chartVertical program sourceChart) fixed (level - fixed),
        NativeDecision.chartRoot program sourceChart)
    have decoded := source_decode program sourceChart level outside_source
    obtain ⟨time, target, found, related⟩ := entries_sound program level sourceChart source decoded entry member active
    rw [destination] at related
    change ∃ state, some target = some state ∧ stop program state = false ∧
      SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
        (leftEvents program) (rightEvents program) (entry.update.eval level, targetChart) = some state at related
    obtain ⟨state, equal, target_running, target_decoded⟩ := related
    cases Option.some.inj equal
    have carrier : next program source = (base - fixed • tangent + level • tangent, root) := by
      rw [Carrier.next_eq program (chartVertical program sourceChart) fixed (level - fixed)
        (NativeDecision.chartRoot program sourceChart) outside_profile]
      rw [translate_base]
      rfl
    have far_endpoint : ∃ rounds, ((farNext program)^[rounds]) (next program source) = target := by
      by_cases stopped : stop program source = true
      · have immediate : nextEvent program source = some (0, source) := by simp [nextEvent, stopped]
        rw [immediate] at found
        have same : source = target := congrArg Prod.snd (Option.some.inj found)
        have target_stopped : stop program target = true := by rw [← same]; exact stopped
        exact False.elim (Bool.noConfusion (target_running.symm.trans target_stopped))
      · have running : stop program source = false := Bool.eq_false_iff.mpr stopped
        simp only [nextEvent, running, Bool.false_eq_true, ite_false] at found
        obtain ⟨rounds, _, same⟩ := Option.map_eq_some_iff.mp found
        exact ⟨rounds, congrArg Prod.snd same⟩
    obtain ⟨rounds, actual⟩ := far_endpoint
    refine ⟨rounds, ?_⟩
    rw [carrier] at actual
    rw [actual, decoded_point program _ targetChart target target_decoded, point_affine]
    rfl
  have result := Transverse.far_affine program (base - fixed • tangent) tangent
    (ParallelReturn.point (chartVertical program targetChart) targetFixed 0 - targetFixed • targetTangent)
    targetTangent root entry.update domain infinite_domain cross integral endpoints
  have same_drift : cycleDrift program (base - fixed • tangent, root) = carrierDrift program sourceChart := by
    have shifted := cycleDrift_line program base tangent root (-fixed)
    simpa only [neg_smul, ← sub_eq_add_neg, base, root, fixed, carrierDrift] using shifted
  rw [same_drift] at result
  exact ⟨result.1, by simpa only [mul_comm] using result.2.symm⟩

end Monodromy.Research.NativeAffine


namespace Monodromy.Research.NativeAffine

open CoupledContinuation Returns Symbolic
variable {degree : ℕ} [NeZero degree]


/-- An actual unbounded transverse entry supplies infinitely many genuine
crossing inputs, retaining its original guard and exactness conditions. -/
theorem entries_crossInputs_infinite (program : Program degree) (sourceChart targetChart : Chart program)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program sourceChart)
    (destination : entry.target = some (.inr targetChart))
    (transverse : chartVertical program sourceChart ≠ chartVertical program targetChart)
    (unbounded : entry.enabled.isBounded = false) :
    (Carrier.crossInputs program (chartVertical program sourceChart) (sourceConstant program sourceChart)
      (NativeDecision.chartRoot program sourceChart)).Infinite := by
  let domain : Set ℤ := {level | entry.enabled.eval level = true} \
    (↑(sourceExceptions program sourceChart) : Set ℤ)
  obtain ⟨initial, drift, moving, enabled⟩ := entry.enabled.unbounded_progression unbounded
  have injective : Function.Injective (fun rounds : ℕ => initial + (rounds : ℤ) * drift) := by
    intro first second same
    have equal : (first : ℤ) = second :=
      Int.eq_of_mul_eq_mul_right moving (add_left_cancel same)
    exact_mod_cast equal
  have infinite : ({level : ℤ | entry.enabled.eval level = true} : Set ℤ).Infinite :=
    (Set.infinite_range_of_injective injective).mono (by
      rintro level ⟨rounds, rfl⟩
      exact enabled rounds)
  have infinite_domain : domain.Infinite := infinite.sdiff (sourceExceptions program sourceChart).finite_toSet
  apply Set.infinite_of_injOn_mapsTo
    (f := fun level => level - sourceConstant program sourceChart) _ _ infinite_domain
  · intro first _ second _ same
    change first - sourceConstant program sourceChart = second - sourceConstant program sourceChart at same
    omega
  · intro level present
    let source : State degree :=
      (ParallelReturn.point (chartVertical program sourceChart) (sourceConstant program sourceChart)
        (level - sourceConstant program sourceChart), NativeDecision.chartRoot program sourceChart)
    have decoded := source_decode program sourceChart level present.2
    obtain ⟨time, target, found, related⟩ := entries_sound program level sourceChart source decoded
      entry member present.1
    rw [destination] at related
    change ∃ state, some target = some state ∧ stop program state = false ∧
      SectionCode.decode 1 1 (by decide) (by decide) (fun _ => 0)
        (leftEvents program) (rightEvents program) (entry.update.eval level, targetChart) = some state at related
    obtain ⟨state, equal, running, target_decoded⟩ := related
    cases Option.some.inj equal
    refine ⟨time, target, found, running, ?_⟩
    have opposite : (!chartVertical program sourceChart) = chartVertical program targetChart := by
      cases first : chartVertical program sourceChart <;>
        cases second : chartVertical program targetChart <;> simp_all
    rw [opposite]
    exact decoded_support program targetChart _ target target_decoded

/-- Every unbounded transverse entry in the native table has an active geometric carrier. -/
theorem entries_activeCrossing (program : Program degree) (sourceChart targetChart : Chart program)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program sourceChart)
    (destination : entry.target = some (.inr targetChart))
    (transverse : chartVertical program sourceChart ≠ chartVertical program targetChart)
    (unbounded : entry.enabled.isBounded = false) :
    Carrier.ActiveCrossing program (chartVertical program sourceChart) (sourceConstant program sourceChart)
      (NativeDecision.chartRoot program sourceChart) :=
  Carrier.activeCrossing_of_infinite program _ _ _
    (entries_crossInputs_infinite program sourceChart targetChart entry member destination transverse unbounded)


/-- The exact local criterion for infinitely many native transverse first returns. -/
abbrev crossingActive (program : Program degree) (chart : Chart program) : Prop :=
  Carrier.ActiveCrossing program (chartVertical program chart) (sourceConstant program chart)
    (NativeDecision.chartRoot program chart)

/-- One positive deck scale for each of the two existing probe directions. -/
def axisScale (vertical horizontal : ℕ) (direction : Bool) : ℕ :=
  if direction then vertical else horizontal

def probeScale (program : Program degree) (vertical horizontal : ℕ) : Control program → ℕ
  | some (.inr chart) => axisScale vertical horizontal (chartVertical program chart)
  | _ => 1

omit [NeZero degree] in
private theorem probeScale_positive (program : Program degree) (vertical horizontal : ℕ)
    (vpos : 0 < vertical) (hpos : 0 < horizontal) (control : Control program) :
    0 < probeScale program vertical horizontal control := by
  cases control with
  | none => exact Nat.zero_lt_one
  | some tag =>
    cases tag with
    | inl marker => exact Nat.zero_lt_one
    | inr chart =>
      simp only [probeScale, axisScale]
      split <;> assumption

/-- A finite geometric condition on active periodic carriers, before compiling return guards.
Parallel interception and stationary transverse carriers contribute no constraint. -/
def Calibrated (program : Program degree) (vertical horizontal : ℕ) : Prop :=
  ∀ source target : Chart program,
    chartVertical program source ≠ chartVertical program target →
    crossingActive program source →
      Transverse.wedge (carrierDrift program source) (chartTangent program target) = 0 ∨
        (axisScale vertical horizontal (chartVertical program target) : ℤ) *
            |Transverse.wedge (carrierDrift program source) (chartTangent program source)| ≤
          (axisScale vertical horizontal (chartVertical program source) : ℤ) *
            |Transverse.wedge (carrierDrift program source) (chartTangent program target)|

instance calibratedDecidable (program : Program degree) (vertical horizontal : ℕ) :
    Decidable (Calibrated program vertical horizontal) := by
  unfold Calibrated
  infer_instance

def calibrationCheck (program : Program degree) (vertical horizontal : ℕ) : Bool :=
  decide (0 < vertical ∧ 0 < horizontal ∧ Calibrated program vertical horizontal)

private theorem entries_target_kind (program : Program degree) (source : Chart program)
    (entry : AffineDecision.Entry (Control program)) (member : entry ∈ entries program source) :
    (entry.target = some (.inl ()) ∧ entry.update.slope = 0) ∨
      ∃ target : Chart program, entry.target = some (.inr target) := by
  obtain ⟨term, _, mapped⟩ := List.mem_flatMap.mp member
  obtain ⟨destination, _, rfl⟩ := List.mem_map.mp mapped
  cases target : destination.2 with
  | inl marker =>
    cases marker
    left
    simp [compileEntry, targetUpdate, target, Affine.integer]
  | inr chart => exact Or.inr ⟨chart, by simp [compileEntry, target]⟩

private theorem calibrated_entry_bound (program : Program degree) (vertical horizontal : ℕ)
    (calibrated : Calibrated program vertical horizontal)
    (source : Control program) (entry : AffineDecision.Entry (Control program))
    (member : entry ∈ table program source) (unbounded : entry.enabled.isBounded = false) :
    (probeScale program vertical horizontal entry.target : ℤ) * |entry.update.slope| ≤
      (probeScale program vertical horizontal source : ℤ) * entry.update.denominator := by
  cases source with
  | none => simp [table] at member
  | some tag =>
    cases tag with
    | inl marker =>
      cases marker
      have same : entry = ⟨.constant true, .integer 0 0, some (.inl ())⟩ := by
        simpa only [table, List.mem_singleton] using member
      subst entry
      simp [probeScale, Affine.integer]
    | inr sourceChart =>
      change entry ∈ entries program sourceChart at member
      rcases entries_target_kind program sourceChart entry member with ⟨destination, reset⟩ | ⟨target, destination⟩
      · rw [reset, abs_zero, mul_zero]
        exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt entry.update.positive)
      · by_cases parallel : chartVertical program sourceChart = chartVertical program target
        · have unit := entries_parallel_slope program sourceChart target entry member destination parallel unbounded
          rw [unit, abs_of_pos entry.update.positive, destination]
          simp only [probeScale, parallel]
          exact le_rfl
        · obtain ⟨normal, coefficient⟩ :=
            entries_transverse_slope program sourceChart target entry member destination parallel unbounded
          have active := entries_activeCrossing program sourceChart target entry member destination parallel unbounded
          have cone := (calibrated sourceChart target parallel active).resolve_left normal
          have bound := Transverse.weighted_slope entry.update.denominator entry.update.slope
            (Transverse.wedge (carrierDrift program sourceChart) (chartTangent program target))
            (Transverse.wedge (carrierDrift program sourceChart) (chartTangent program sourceChart))
            (axisScale vertical horizontal (chartVertical program sourceChart))
            (axisScale vertical horizontal (chartVertical program target))
            entry.update.positive normal coefficient cone
          simpa only [probeScale, destination] using bound

/-- The drift condition supplies a certificate for the existing exact-return decision theorem. -/
theorem calibration_checked (program : Program degree) (vertical horizontal : ℕ)
    (verified : calibrationCheck program vertical horizontal = true) : check program = true := by
  obtain ⟨vpos, hpos, calibrated⟩ := of_decide_eq_true verified
  exact AffineDecision.cycleCheck_finiteTable_of_scaling (table program)
    (probeScale program vertical horizontal)
    (probeScale_positive program vertical horizontal vpos hpos)
    (calibrated_entry_bound program vertical horizontal calibrated)

/-- Native periodic drift calibration decides the original geometric execution's halting. -/
theorem calibration_halting_correct (program : Program degree) (vertical horizontal : ℕ)
    (verified : calibrationCheck program vertical horizontal = true) (labels : Labels) :
    halts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom :=
  halts_correct program (calibration_checked program vertical horizontal verified) labels

end Monodromy.Research.NativeAffine


namespace Monodromy.Research.IndependentCycles

open CoupledContinuation Returns FarIntegral

/-- A finite check of the original word-derived carrier drifts. -/
theorem calibration_check : NativeAffine.calibrationCheck program 1 2 = true := by decide

/-- The existing geometric decision algorithm now applies to every original branch input. -/
theorem calibration_native_decision (labels : Labels) :
    NativeAffine.halts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom :=
  NativeAffine.calibration_halting_correct program 1 2 calibration_check labels

/-- This concrete calibrated program admits no nonzero holonomy character certificate. -/
theorem calibration_outside_holonomy :
    NativeAffine.calibrationCheck program 1 2 = true ∧
      ¬ ∃ first second : ℤ, (first ≠ 0 ∨ second ≠ 0) ∧ holonomyCheck program first second = true := by
  refine ⟨calibration_check, ?_⟩
  rintro ⟨first, second, nonzero, verified⟩
  obtain ⟨first_zero, second_zero⟩ := (holonomyCheck_iff first second).mp verified
  exact nonzero.elim (fun unequal => unequal first_zero) (fun unequal => unequal second_zero)

end Monodromy.Research.IndependentCycles


namespace Monodromy.Research.Symbolic

/-- A fixed exact affine datum has primitive-recursive total quotient semantics. -/
theorem Affine.primrec_eval (term : Affine) : Primrec term.eval := by
  let divisor := term.denominator.toNat - 1
  have denominator : (((divisor + 1 : ℕ) : ℤ)) = term.denominator := by
    have positive := term.positive
    dsimp only [divisor]
    omega
  have numerator := IntegerPrimrec.add.comp (IntegerPrimrec.scale term.slope) (Primrec.const term.offset)
  exact ((IntegerPrimrec.quotient divisor).comp numerator).of_eq (fun input => by
    simp only [Affine.eval, Affine.numerator, denominator])

end Monodromy.Research.Symbolic

namespace Monodromy.Research.AffineDecision

open Symbolic

/-- Priority scanning evaluates the original guards and exactness tests. -/
theorem row_primrec {Q : Type*} [Primcodable Q] (row : List (Entry Q)) (escape : Q) :
    Primrec (fun input : ℤ =>
      match row.find? (fun entry => entry.enabled.eval input) with
      | none => (input, escape)
      | some entry => (entry.update.eval input, entry.target)) := by
  induction row with
  | nil => exact Primrec.id.pair (Primrec.const escape)
  | cons entry rest previous =>
    have selected := entry.update.primrec_eval.pair (Primrec.const entry.target)
    exact (Primrec.cond entry.enabled.primrec_eval selected previous).of_eq fun input => by
      cases tested : entry.enabled.eval input <;> simp [tested]

/-- Finite control lookup contributes no unbounded oracle. -/
theorem step_primrec {Q : Type*} [Fintype Q] [Primcodable Q]
    (table : Q → List (Entry Q)) (escape : Q) : Primrec (step table escape) := by
  let coding := Fintype.equivFin Q
  have rows : ∀ control : Fin (Fintype.card Q),
      Primrec (fun input : ℤ => step table escape (input, coding.symm control)) := by
    intro control
    exact (row_primrec (table (coding.symm control)) escape).of_eq (fun _ => rfl)
  have curried : Primrec₂ (fun control : Fin (Fintype.card Q) => fun input : ℤ =>
      step table escape (input, coding.symm control)) := Primrec.fin_curry₁.mpr rows
  exact (curried.comp ((Primrec.dom_finite coding).comp Primrec.snd) Primrec.fst).of_eq
    (fun state => by simp)

private theorem integer_natAbs_primrec : Primrec Int.natAbs := by
  have pieces := IntegerPrimrec.cases (α := ℤ) (β := ℕ) Primrec.id
    Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂
  exact pieces.of_eq (fun value => by cases value <;> rfl)

/-- The proved first-halting bound makes the normalized domain primitive recursive. -/
theorem halting_primrec {Q : Type*} [Fintype Q] [Primcodable Q]
    (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool)
    (nonexpanding : Nonexpanding table) :
    PrimrecPred (fun state : ℤ × Q =>
      (StateTransition.eval (Observation.stopped (step table escape)
        (fun current => halt current.2)) state).Dom) := by
  let extra := Monodromy.Research.Nonexpanding.allowance (Q := Q)
    (period table) (radius table) (offsetBound table)
  have heights : Primrec (Monodromy.Research.Nonexpanding.height (Q := Q)
      (period table) (radius table) (offsetBound table)
      (denominatorBound table) (denominatorBound table + 1)) := by
    change Primrec (fun state : ℤ × Q =>
      max (max state.1.natAbs (radius table + offsetBound table))
        (denominatorBound table * extra + (denominatorBound table + 1) * offsetBound table) + extra)
    exact Primrec.nat_add.comp
      (Primrec.nat_max.comp
        (Primrec.nat_max.comp (integer_natAbs_primrec.comp Primrec.fst)
          (Primrec.const (radius table + offsetBound table)))
        (Primrec.const (denominatorBound table * extra +
          (denominatorBound table + 1) * offsetBound table))) (Primrec.const extra)
  let searchBound := fun state : ℤ × Q => Fintype.card Q *
    (2 * Monodromy.Research.Nonexpanding.height (period table) (radius table) (offsetBound table)
      (denominatorBound table) (denominatorBound table + 1) state + 1)
  have bound_primitive : Primrec searchBound :=
    Primrec.nat_mul.comp (Primrec.const (Fintype.card Q))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) heights))
  exact halting_primrec_of_bound (step table escape) (fun current => halt current.2) searchBound
    (step_primrec table escape) ((Primrec.dom_finite halt).comp Primrec.snd) bound_primitive
    (fun state => Monodromy.Research.Nonexpanding.halting_bound (step table escape) halt (unit table)
      (period table) (radius table) (offsetBound table) (denominatorBound table) (denominatorBound table + 1)
      (period_pos table) (by omega) (unit_periodic table escape) (unit_jump table escape)
      (nonunit_contracts table escape nonexpanding) state)

end Monodromy.Research.AffineDecision


namespace Monodromy.Research.AffineDecision

variable {Q : Type*} [Fintype Q] [Primcodable Q]

/-- Fixed finite control-dependent rescaling is an effective change of analysis coordinates. -/
theorem encode_primrec (scale : Q → ℕ) : Primrec (encode scale) := by
  let presentation := Fintype.equivFin Q
  have rows : ∀ index : Fin (Fintype.card Q),
      Primrec (fun value : ℤ => (scale (presentation.symm index) : ℤ) * value) :=
    fun index => IntegerPrimrec.scale_nat (scale (presentation.symm index))
  have value := (Primrec.fin_curry₁.mpr rows).comp
    ((Primrec.dom_finite presentation).comp (Primrec.snd : Primrec (Prod.snd : ℤ × Q → Q)))
    (Primrec.fst : Primrec (Prod.fst : ℤ × Q → ℤ))
  exact (value.pair Primrec.snd).of_eq fun state => by
    simp [encode]

omit [Fintype Q] in
theorem orientEncode_primrec (orientation : Bool) : Primrec (@orientEncode Q orientation) :=
  ((IntegerPrimrec.scale (orientationSign orientation)).comp Primrec.fst).pair
    (Primrec.snd.pair (Primrec.const orientation))

/-- The checked signed cycle class has a primitive-recursive halting domain
in its original input representation. -/
theorem signed_halting_primrec [DecidableEq Q] (table : Q → List (Entry Q))
    (escape : Q) (empty : table escape = []) (halt : Q → Bool)
    (checked : cycleCheck (orientTable table) = true) :
    PrimrecPred (fun state : ℤ × Q =>
      (StateTransition.eval (Observation.stopped (step table escape)
        (fun current => halt current.2)) state).Dom) := by
  let oriented := orientTable table
  let scale := scales oriented
  have positive : ∀ root, 0 < scale root := scales_pos oriented
  have empty_oriented : oriented (escape, false) = [] := by
    simp [oriented, orientTable, empty]
  obtain ⟨nonnegative, cycles⟩ := (cycleCheck_correct (orientTable table)).mp checked
  have normalized : Nonexpanding (rescaleTable scale positive oriented) :=
    rescaleTable_nonexpanding scale positive oriented fun source entry member =>
      ⟨nonnegative source entry member,
        scales_coefficients oriented cycles nonnegative source entry member⟩
  have effective := halting_primrec (rescaleTable scale positive oriented)
    (escape, false) (fun root => halt root.1) normalized
  have pulled := effective.comp ((encode_primrec scale).comp (orientEncode_primrec false))
  apply pulled.of_eq
  intro state
  have rescaled := related_dom_iff scale positive oriented (escape, false)
    empty_oriented (fun root => halt root.1) (orientEncode false state)
    (encode scale (orientEncode false state))
    (encode_related scale (escape, false) (orientEncode false state))
  exact ((orient_dom_iff table escape empty halt false state).trans rescaled).symm

end Monodromy.Research.AffineDecision

noncomputable section
namespace Monodromy.Research.SectionBridge

open Turing CoupledContinuation Returns

local instance (source : ToPartrec.Code) :
    NeZero (Counter.Compression.size (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))) :=
  ⟨by have bounded := (Counter.Compression.dispatch
      (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

/-- One fixed two-prime native program admits no positive axis-scale calibration. -/
theorem exists_uncalibratable_twoPrime :
    ∃ source : ToPartrec.Code, ∀ vertical horizontal : ℕ,
      NativeAffine.calibrationCheck (TwoPrimeBoundary.program source) vertical horizontal = false := by
  obtain ⟨source, coding, hard⟩ := exists_undecidable_event_halting
  let := coding
  refine ⟨source, fun vertical horizontal => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro verified
  have checked := NativeAffine.calibration_checked (TwoPrimeBoundary.program source)
    vertical horizontal verified
  exact hard (AffineDecision.signed_halting_primrec
    (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none rfl
    (NativeDecision.accepting (TwoPrimeBoundary.program source)) checked).computablePred

end Monodromy.Research.SectionBridge
end


namespace Monodromy.Research.NativeAffine

open CoupledContinuation Returns

variable {degree : ℕ} [NeZero degree]

def calibrationGains (program : Program degree) (direction : Bool) : Finset ℚ :=
  ((((Finset.univ : Finset (Chart program × Chart program)).filter fun pair =>
    chartVertical program pair.1 = direction ∧
      chartVertical program pair.1 ≠ chartVertical program pair.2 ∧
      crossingActive program pair.1).image fun pair =>
        (|Transverse.wedge (carrierDrift program pair.1) (chartTangent program pair.1)| : ℚ) /
          (|Transverse.wedge (carrierDrift program pair.1) (chartTangent program pair.2)| : ℚ)).filter
            fun value => 0 < value)

/-- Positive ratios from active transverse carriers; finite crossing families contribute no edges.
The graph does not assert that its consecutive edges share a realizable input. -/
def calibrationGraph (program : Program degree) : ReturnGains.Graph Bool := fun direction =>
  ((calibrationGains program direction).attach.sort (· ≤ ·)).map fun value =>
    ⟨!direction, value.val, (Finset.mem_filter.mp value.property).2⟩

def calibrationScale (program : Program degree) : Bool → ℕ :=
  ReturnGains.integerScale (ReturnGains.scale (calibrationGraph program))

def calibrationSynthesis (program : Program degree) : Bool :=
  ReturnGains.check (calibrationGraph program)

private theorem opposite_of_ne (first second : Bool) (different : first ≠ second) :
    second = !first := by
  cases first <;> cases second <;> simp_all

private theorem gains_mem_iff (program : Program degree) (direction : Bool) (value : ℚ) :
    value ∈ calibrationGains program direction ↔ 0 < value ∧
      ∃ source target : Chart program, chartVertical program source = direction ∧
        chartVertical program source ≠ chartVertical program target ∧ crossingActive program source ∧
          value = (|Transverse.wedge (carrierDrift program source) (chartTangent program source)| : ℚ) /
            (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) := by
  constructor
  · intro member
    obtain ⟨image, positive⟩ := Finset.mem_filter.mp member
    obtain ⟨pair, pair_member, same⟩ := Finset.mem_image.mp image
    obtain ⟨source_axis, different, active⟩ := (Finset.mem_filter.mp pair_member).2
    exact ⟨positive, pair.1, pair.2, source_axis, different, active, same.symm⟩
  · rintro ⟨positive, source, target, source_axis, different, active, same⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(source, target), ?_, same.symm⟩, positive⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, source_axis, different, active⟩

private theorem graph_member (program : Program degree) (direction : Bool) (value : ℚ)
    (member : value ∈ calibrationGains program direction) :
    (⟨!direction, value, (gains_mem_iff program direction value).mp member |>.1⟩ : ReturnGains.Edge Bool) ∈
      calibrationGraph program direction := by
  apply List.mem_map.mpr
  refine ⟨⟨value, member⟩, ?_, rfl⟩
  exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_attach _ _)

/-- The computed integer scales pass the original geometric certificate check. -/
theorem calibrationSynthesis_calibrates (program : Program degree)
    (verified : calibrationSynthesis program = true) :
    calibrationCheck program (calibrationScale program true) (calibrationScale program false) = true := by
  have positive (direction : Bool) : 0 < calibrationScale program direction :=
    ReturnGains.integerScale_pos _ (ReturnGains.scale_pos _) direction
  have scale_axis (direction : Bool) :
      axisScale (calibrationScale program true) (calibrationScale program false) direction =
        calibrationScale program direction := by cases direction <;> rfl
  apply decide_eq_true
  refine ⟨positive true, positive false, ?_⟩
  intro source target different active
  by_cases normal : Transverse.wedge (carrierDrift program source) (chartTangent program target) = 0
  · exact Or.inl normal
  right
  rw [scale_axis, scale_axis]
  by_cases numerator : Transverse.wedge (carrierDrift program source) (chartTangent program source) = 0
  · rw [numerator, abs_zero, mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)
  have gain_positive : 0 <
      (|Transverse.wedge (carrierDrift program source) (chartTangent program source)| : ℚ) /
        (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) :=
    div_pos (by exact_mod_cast abs_pos.mpr numerator) (by exact_mod_cast abs_pos.mpr normal)
  let gain : ℚ :=
    (|Transverse.wedge (carrierDrift program source) (chartTangent program source)| : ℚ) /
      (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ)
  have member : gain ∈ calibrationGains program (chartVertical program source) :=
    (gains_mem_iff program _ gain).mpr ⟨gain_positive, source, target, rfl, different, active, rfl⟩
  have cycles := (ReturnGains.check_correct (calibrationGraph program)).mp verified
  have edge_bound := ReturnGains.scale_edge (calibrationGraph program) cycles
    (chartVertical program source) _ (graph_member program _ gain member)
  have bounded : ReturnGains.scale (calibrationGraph program) (!(chartVertical program source)) * gain ≤
      ReturnGains.scale (calibrationGraph program) (chartVertical program source) := by
    simpa only [mul_comm] using edge_bound
  have integer_bound := ReturnGains.integerScale_gain_le
    (ReturnGains.scale (calibrationGraph program)) (ReturnGains.scale_pos _)
    (chartVertical program source) (!(chartVertical program source)) gain bounded
  have denominator_positive :
      (0 : ℚ) < (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) := by
    exact_mod_cast abs_pos.mpr normal
  have multiplied :
      (calibrationScale program (!(chartVertical program source)) : ℚ) *
          (|Transverse.wedge (carrierDrift program source) (chartTangent program source)| : ℚ) ≤
        (calibrationScale program (chartVertical program source) : ℚ) *
          (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) :=
    (div_le_iff₀ denominator_positive).mp (by simpa only [gain, calibrationScale, mul_div_assoc] using integer_bound)
  rw [opposite_of_ne _ _ different]
  exact_mod_cast multiplied

/-- Synthesis decides existence of a positive two-direction calibration. -/
theorem calibrationSynthesis_iff (program : Program degree) :
    calibrationSynthesis program = true ↔
      ∃ vertical horizontal : ℕ, calibrationCheck program vertical horizontal = true := by
  constructor
  · intro verified
    exact ⟨_, _, calibrationSynthesis_calibrates program verified⟩
  · rintro ⟨vertical, horizontal, verified⟩
    obtain ⟨vpos, hpos, calibrated⟩ := of_decide_eq_true verified
    apply (ReturnGains.check_correct (calibrationGraph program)).mpr
    apply ReturnGains.nonexpanding_of_scaling _
      (fun direction => (axisScale vertical horizontal direction : ℚ))
    · intro direction
      cases direction <;> simp only [axisScale, Bool.false_eq_true, ite_false, ite_true]
      · exact_mod_cast hpos
      · exact_mod_cast vpos
    · intro direction edge member
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
      obtain ⟨positive, source, target, source_axis, different, active, ratio⟩ :=
        (gains_mem_iff program direction value.val).mp value.property
      have target_axis : chartVertical program target = !direction := by
        rw [← source_axis]
        exact opposite_of_ne _ _ different
      have normal : Transverse.wedge (carrierDrift program source) (chartTangent program target) ≠ 0 := by
        intro zero
        simp [ratio, zero] at positive
      have bound := (calibrated source target different active).resolve_left normal
      have rational_bound :
          (axisScale vertical horizontal (chartVertical program target) : ℚ) *
              (|Transverse.wedge (carrierDrift program source) (chartTangent program source)| : ℚ) ≤
            (axisScale vertical horizontal (chartVertical program source) : ℚ) *
              (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) := by
        exact_mod_cast bound
      have denominator_positive :
          (0 : ℚ) < (|Transverse.wedge (carrierDrift program source) (chartTangent program target)| : ℚ) := by
        exact_mod_cast abs_pos.mpr normal
      change value.val * (axisScale vertical horizontal (!direction) : ℚ) ≤
        (axisScale vertical horizontal direction : ℚ)
      rw [ratio, div_mul_eq_mul_div]
      apply (div_le_iff₀ denominator_positive).mpr
      rw [source_axis, target_axis] at rational_bound
      simpa only [mul_comm] using rational_bound

/-- The synthesized geometric condition feeds the existing original-runtime decision algorithm. -/
theorem synthesis_halting_correct (program : Program degree)
    (verified : calibrationSynthesis program = true) (labels : Labels) :
    halts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom :=
  calibration_halting_correct program _ _ (calibrationSynthesis_calibrates program verified) labels

end Monodromy.Research.NativeAffine

namespace Monodromy.Research.IndependentCycles

/-- The two-feedback witness's scales are synthesized from its original carrier drifts. -/
theorem calibration_synthesized :
    NativeAffine.calibrationSynthesis program = true :=
  (NativeAffine.calibrationSynthesis_iff program).mpr ⟨1, 2, calibration_check⟩

end Monodromy.Research.IndependentCycles

namespace Monodromy.Research.ExpansionCounterexample

/-- A global section hit need not trigger the word selected by its current root. -/
theorem section_hit_without_write :
    Returns.event program (((1, 4), 1) : Returns.State 4) = true ∧
      NativeWords.leftRead (program.table 1) 1 = 0 ∧
      NativeWords.rightRead (program.table 1) 4 = 0 ∧
      program.nextInt ((1, 4), 1) = ((2, 3), 1) := by decide

/-- No pair of positive direction scales can certify this program.
Its separate `halts_correct` theorem still decides every original branch input. -/
theorem no_calibration (vertical horizontal : ℕ) :
    NativeAffine.calibrationCheck program vertical horizontal = false := by
  apply Bool.eq_false_iff.mpr
  intro verified
  obtain ⟨vpos, _, calibrated⟩ := of_decide_eq_true verified
  let V : NativeAffine.Chart program := .inl (⟨1, by decide⟩, 1)
  let H : NativeAffine.Chart program := .inr (⟨1, by decide⟩, 0)
  have vdrift : NativeAffine.carrierDrift program V = (1, -1) := by decide
  have hdrift : NativeAffine.carrierDrift program H = (-1, 2) := by decide
  have first := calibrated V H (by decide) (by decide)
  have second := calibrated H V (by decide) (by decide)
  change Transverse.wedge (NativeAffine.carrierDrift program V) (1, 0) = 0 ∨
    (horizontal : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program V) (0, 1)| ≤
      (vertical : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program V) (1, 0)| at first
  change Transverse.wedge (NativeAffine.carrierDrift program H) (0, 1) = 0 ∨
    (vertical : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program H) (1, 0)| ≤
      (horizontal : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program H) (0, 1)| at second
  rw [vdrift] at first
  rw [hdrift] at second
  norm_num [Transverse.wedge] at first second
  omega

/-- The same geometric criterion rejects the existing decidable expanding example. -/
theorem calibration_rejected : NativeAffine.calibrationSynthesis program = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨vertical, horizontal, verified⟩ := (NativeAffine.calibrationSynthesis_iff program).mp accepted
  rw [no_calibration vertical horizontal] at verified
  contradiction

end Monodromy.Research.ExpansionCounterexample


noncomputable section
namespace Monodromy.Research.SectionBridge

open Turing CoupledContinuation Returns

local instance (source : ToPartrec.Code) :
    NeZero (Counter.Compression.size (TwoPrimeReturn.lifted (NativeInterface.counterProgram source))) :=
  ⟨by have bounded := (Counter.Compression.dispatch
      (TwoPrimeReturn.lifted (NativeInterface.counterProgram source)) 0).isLt; omega⟩

local instance (size : ℕ) [NeZero size] : NeZero (size * 3) :=
  ⟨Nat.mul_ne_zero (NeZero.ne size) (by decide)⟩

/-- The same effective two-prime event table has undecidable halting and fails
geometric calibration synthesis. -/
theorem exists_hard_uncalibrated_event_table :
    ∃ source : ToPartrec.Code, ∃ coding : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)),
      letI : Primcodable (NativeAffine.Control (TwoPrimeBoundary.program source)) := coding
      (¬ ComputablePred (fun code : ℤ × NativeAffine.Control (TwoPrimeBoundary.program source) =>
        (StateTransition.eval (Observation.stopped
          (AffineDecision.step (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none)
          (fun current => NativeDecision.accepting (TwoPrimeBoundary.program source) current.2)) code).Dom)) ∧
        NativeAffine.calibrationSynthesis (TwoPrimeBoundary.program source) = false := by
  obtain ⟨source, coding, hard⟩ := exists_undecidable_event_halting
  refine ⟨source, coding, ?_⟩
  let := coding
  refine ⟨hard, Bool.eq_false_iff.mpr ?_⟩
  intro accepted
  have calibrated := NativeAffine.calibrationSynthesis_calibrates (TwoPrimeBoundary.program source) accepted
  have checked := NativeAffine.calibration_checked (TwoPrimeBoundary.program source) _ _ calibrated
  exact hard (AffineDecision.signed_halting_primrec
    (NativeAffine.returnTable (TwoPrimeBoundary.program source)) none rfl
    (NativeDecision.accepting (TwoPrimeBoundary.program source)) checked).computablePred

end Monodromy.Research.SectionBridge
end


namespace Monodromy.Research.NativeAffine
open CoupledContinuation Returns Symbolic
variable {degree : ℕ} [NeZero degree]

/-- The same actual return table, with only its unused post-halt rows removed. -/
def powerTable (program : Program degree) : Control program → List (AffineDecision.Entry (Control program)) :=
  AffineDecision.haltTrim (returnTable program) (NativeDecision.accepting program)

def powerSectionHalts (program : Program degree)
    (certificate : PowerPresentation.Certificate (powerTable program)) (state : State degree) : Bool :=
  PowerPresentation.halts certificate none (NativeDecision.accepting program) (sectionCode program state)

theorem powerSectionHalts_correct (program : Program degree)
    (certificate : PowerPresentation.Certificate (powerTable program))
    (escape_terminal : certificate.terminal none = true)
    (numerator : 2 ≤ certificate.ratio.num.natAbs) (denominator : 2 ≤ certificate.ratio.den)
    (state : State degree) (hit : stop program state = true ∨ event program state = true) :
    powerSectionHalts program certificate state = true ↔
      (StateTransition.eval (Observation.stopped (next program) (stop program)) state).Dom := by
  have actual := PowerPresentation.mixed_halting_correct certificate none escape_terminal numerator denominator
    (NativeDecision.accepting program) rfl (sectionCode program state)
  have same := AffineDecision.haltTrim_stopped (returnTable program) none (NativeDecision.accepting program)
  change _ ↔ (StateTransition.eval (Observation.stopped
    (AffineDecision.step (AffineDecision.haltTrim (returnTable program) (NativeDecision.accepting program)) none)
    (fun current => NativeDecision.accepting program current.2)) (sectionCode program state)).Dom at actual
  rw [same] at actual
  exact actual.trans (sectionCode_dom program state hit)

/-- The finite chart certificate decides the original path-word execution from every branch label. -/
def powerHalts (program : Program degree)
    (certificate : PowerPresentation.Certificate (powerTable program)) (labels : Labels) : Bool :=
  match nextEvent program (observe labels) with
  | none => false
  | some result => powerSectionHalts program certificate result.2

theorem powerHalts_correct (program : Program degree)
    (certificate : PowerPresentation.Certificate (powerTable program))
    (escape_terminal : certificate.terminal none = true)
    (numerator : 2 ≤ certificate.ratio.num.natAbs) (denominator : 2 ≤ certificate.ratio.den)
    (labels : Labels) :
    powerHalts program certificate labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  cases found : nextEvent program (observe labels) with
  | none =>
    have diverges := nextEvent_none_diverges program labels found
    simp [powerHalts, found, diverges]
  | some result =>
    have correct := powerSectionHalts_correct program certificate escape_terminal numerator denominator
      result.2 (nextEvent_sound program (observe labels) found).2.1
    rw [native_nextEvent_dom program labels found]
    simpa only [powerHalts, found] using correct

end Monodromy.Research.NativeAffine


namespace Monodromy.Research.ExpandingHolonomy
open CoupledContinuation Returns

/-- No positive pair of old two-direction scales calibrates these actual active carriers. -/
theorem no_axis_calibration (vertical horizontal : ℕ) :
    NativeAffine.calibrationCheck program vertical horizontal = false := by
  apply Bool.eq_false_iff.mpr
  intro verified
  obtain ⟨vpos, _, calibrated⟩ := of_decide_eq_true verified
  let V : NativeAffine.Chart program := .inl (⟨1, by decide⟩, 1)
  let H : NativeAffine.Chart program := .inr (⟨3, by decide⟩, 1)
  have vdrift : NativeAffine.carrierDrift program V = (1, -3) := by decide
  have hdrift : NativeAffine.carrierDrift program H = (-1, 4) := by decide
  have first := calibrated V H (by decide) (by decide)
  have second := calibrated H V (by decide) (by decide)
  change Transverse.wedge (NativeAffine.carrierDrift program V) (1, 0) = 0 ∨
    (horizontal : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program V) (0, 1)| ≤
      (vertical : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program V) (1, 0)| at first
  change Transverse.wedge (NativeAffine.carrierDrift program H) (0, 1) = 0 ∨
    (vertical : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program H) (1, 0)| ≤
      (horizontal : ℤ) * |Transverse.wedge (NativeAffine.carrierDrift program H) (0, 1)| at second
  rw [vdrift] at first
  rw [hdrift] at second
  norm_num [Transverse.wedge] at first second
  omega

/-- The original axis-calibration synthesis rejects this program. -/
theorem axis_calibration_rejected : NativeAffine.calibrationSynthesis program = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨vertical, horizontal, verified⟩ := (NativeAffine.calibrationSynthesis_iff program).mp accepted
  rw [no_axis_calibration vertical horizontal] at verified
  contradiction

end Monodromy.Research.ExpandingHolonomy


namespace Monodromy.Research.NativeCharacter
open CoupledContinuation Returns Iteration
variable {degree : ℕ} [NeZero degree]

/-- Positive prime resources for an integer observable of actual native returns. -/
structure Certificate (program : Program degree) where
  primes : Finset ℕ
  prime : ∀ p ∈ primes, Nat.Prime p
  weight : ℕ → ℕ
  positive : ∀ p ∈ primes, 0 < weight p
  value : State degree → ℤ
  fiber : ℤ → Finset (State degree)
  proper : ∀ state, stop program state = false → event program state = true →
    state ∈ fiber (value state)
  transport : ∀ source target time, nextEvent program source = some (time, target) →
    stop program target = false → PrimeBudget.ExactStep primes weight (value source) (value target)

variable {program : Program degree}

private def Resources (certificate : Certificate program) (source target : State degree) : Prop :=
  (certificate.value target = 0 ↔ certificate.value source = 0) ∧
    PrimeBudget.budget certificate.primes certificate.weight (certificate.value target).natAbs =
      PrimeBudget.budget certificate.primes certificate.weight (certificate.value source).natAbs ∧
    ∀ p ∉ certificate.primes, (certificate.value target).natAbs.factorization p =
      (certificate.value source).natAbs.factorization p

/-- Every surviving nonterminal return preserves the initial prime resources. -/
private theorem represented (certificate : Certificate program) (source : State degree) (rounds : ℕ) :
    match ((eventAdvance program)^[rounds]) (some source) with
    | none => True
    | some state => stop program state = true ∨ Resources certificate source state := by
  induction rounds with
  | zero => exact Or.inr ⟨Iff.rfl, rfl, fun _ _ => rfl⟩
  | succ rounds previous =>
    rw [Function.iterate_succ_apply']
    cases current : ((eventAdvance program)^[rounds]) (some source) with
    | none => simp [eventAdvance]
    | some state =>
      have old : stop program state = true ∨ Resources certificate source state := by
        simpa only [current] using previous
      cases found : nextEvent program state with
      | none => simp [eventAdvance, found]
      | some result =>
        rcases result with ⟨time, target⟩
        simp only [eventAdvance, Option.bind_some, found, Option.map_some]
        by_cases done : stop program target = true
        · exact Or.inl done
        · have live : stop program target = false := Bool.eq_false_iff.mpr done
          right
          rcases old with halted | ⟨oldZero, oldBudget, oldOutside⟩
          · have immediate : nextEvent program state = some (0, state) := by simp [nextEvent, halted]
            rw [immediate] at found
            have same : state = target := congrArg Prod.snd (Option.some.inj found)
            exact False.elim (done (same ▸ halted))
          · obtain ⟨zero, budget, outside⟩ := (certificate.transport state target time found live).invariants
            exact ⟨zero.trans oldZero, budget.trans oldBudget,
              fun p absent => (outside p absent).trans (oldOutside p absent)⟩

/-- Signed divisors of the conserved prime bound cover all nonzero observable values. -/
def values (certificate : Certificate program) (source : State degree) : Finset ℤ :=
  if certificate.value source = 0 then {0} else
    let divisors := (PrimeBudget.bound certificate.primes certificate.weight
      (certificate.value source).natAbs).divisors
    divisors.image (fun n : ℕ => (n : ℤ)) ∪ divisors.image (fun n : ℕ => -(n : ℤ))

private theorem value_mem (certificate : Certificate program) (source state : State degree)
    (resources : Resources certificate source state) :
    certificate.value state ∈ values certificate source := by
  by_cases zero : certificate.value source = 0
  · have targetZero := resources.1.mpr zero
    simp [values, zero, targetZero]
  · have initial_nonzero : (certificate.value source).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr zero
    have target_nonzero : (certificate.value state).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (fun vanished => zero (resources.1.mp vanished))
    have divides := PrimeBudget.dvd_bound certificate.primes certificate.prime certificate.weight
      certificate.positive (certificate.value source).natAbs (certificate.value state).natAbs
      initial_nonzero target_nonzero resources.2.1 resources.2.2
    have product_nonzero : certificate.primes.prod id ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p present => (certificate.prime p present).ne_zero
    have bound_nonzero : PrimeBudget.bound certificate.primes certificate.weight
        (certificate.value source).natAbs ≠ 0 :=
      mul_ne_zero initial_nonzero (pow_ne_zero _ product_nonzero)
    have member := Nat.mem_divisors.mpr ⟨divides, bound_nonzero⟩
    simp only [values, zero, ite_false]
    by_cases nonnegative : 0 ≤ certificate.value state
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(certificate.value state).natAbs, member,
        by simp only [Int.natCast_natAbs, abs_of_nonneg nonnegative]⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(certificate.value state).natAbs, member, ?_⟩
      simp only [Int.natCast_natAbs, abs_of_nonpos (le_of_not_ge nonnegative), neg_neg]

/-- This finite set is assembled from integrality and the supplied fiber cover. -/
def core (certificate : Certificate program) (source : State degree) : Finset (Option (State degree)) :=
  ((values certificate source).biUnion certificate.fiber).image some

def searchStates (certificate : Certificate program) (source : State degree) : Finset (Option (State degree)) :=
  let seeds := insert (some source) (core certificate source)
  seeds ∪ seeds.image (eventAdvance program)

private theorem returned_section (source target : State degree) (rounds : ℕ)
    (positive : 0 < rounds)
    (endpoint : ((eventAdvance program)^[rounds]) (some source) = some target) :
    stop program target = true ∨ event program target = true := by
  cases rounds with
  | zero => omega
  | succ rounds =>
    rw [Function.iterate_succ_apply'] at endpoint
    cases current : ((eventAdvance program)^[rounds]) (some source) with
    | none => simp [current, eventAdvance] at endpoint
    | some state =>
      cases found : nextEvent program state with
      | none => simp [current, eventAdvance, found] at endpoint
      | some result =>
        rcases result with ⟨time, nextState⟩
        have same : nextState = target := by simpa [current, eventAdvance, found] using endpoint
        subst target
        exact (nextEvent_sound program state found).2.1

/-- The whole observed return orbit lies in the computed finite cover, including
absorbing absence and stopped endpoints. No future-halting assumption is used. -/
theorem iterate_mem_searchStates (certificate : Certificate program)
    (source : State degree) (rounds : ℕ) :
    ((eventAdvance program)^[rounds]) (some source) ∈ searchStates certificate source := by
  induction rounds with
  | zero =>
    apply Finset.mem_union_left
    exact Finset.mem_insert_self _ _
  | succ rounds previous =>
    rw [Function.iterate_succ_apply']
    cases endpoint : ((eventAdvance program)^[rounds]) (some source) with
    | none =>
      simpa only [endpoint, eventAdvance, Option.bind_none] using previous
    | some state =>
      by_cases stopped : stop program state = true
      · have fixed : eventAdvance program (some state) = some state := by
          simp [eventAdvance, nextEvent, stopped]
        rw [fixed]
        simpa only [endpoint] using previous
      · have running : stop program state = false := Bool.eq_false_iff.mpr stopped
        have seed : some state ∈ insert (some source) (core certificate source) := by
          by_cases zero : rounds = 0
          · subst rounds
            have same : source = state := Option.some.inj endpoint
            subst state
            exact Finset.mem_insert_self _ _
          · have onSection := (returned_section source state rounds (by omega) endpoint).resolve_left
              (by rw [running]; decide)
            have invariant := represented certificate source rounds
            rw [endpoint] at invariant
            have resources := invariant.resolve_left (by rw [running]; decide)
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.mpr
            refine ⟨state, Finset.mem_biUnion.mpr ?_, rfl⟩
            exact ⟨certificate.value state, value_mem certificate source state resources,
              certificate.proper state running onSection⟩
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨some state, seed, rfl⟩

/-- The return observation, consisting of lower labels and a finite root or absence,
has finite range. -/
theorem finite_return_orbit (certificate : Certificate program) (source : State degree) :
    (Set.range (fun rounds : ℕ => ((eventAdvance program)^[rounds]) (some source))).Finite := by
  apply (searchStates certificate source).finite_toSet.subset
  rintro state ⟨rounds, rfl⟩
  exact iterate_mem_searchStates certificate source rounds

/-- Positive prime resources and proper fibers bound the first native stopping return. -/
theorem halting_bound (certificate : Certificate program)
    (source : State degree) :
    (StateTransition.eval (Observation.stopped (eventAdvance program) (eventStop program)) (some source)).Dom ↔
      ∃ time < (searchStates certificate source).card,
        eventStop program (((eventAdvance program)^[time]) (some source)) = true := by
  apply first_visit_finite_bound (eventAdvance program) (eventStop program) (some source)
    (searchStates certificate source)
  intro _ _ _ time _
  exact iterate_mem_searchStates certificate source time

/-- Bounded search of the unchanged native event endpoints. Its effectiveness is relative
to the supplied value and fiber functions; explicit computable data give an algorithm. -/
def halts (certificate : Certificate program) (source : State degree) : Bool :=
  (List.range (searchStates certificate source).card).any fun time =>
    eventStop program (((eventAdvance program)^[time]) (some source))

/-- The search decides the original covering-space execution from any branch labels. -/
theorem halts_correct (certificate : Certificate program)
    (labels : Labels) :
    halts certificate (observe labels) = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  have bounded := halting_bound certificate (observe labels)
  rw [Observation.stopped_dom_iff] at bounded
  have searched : halts certificate (observe labels) = true ↔
      ∃ time < (searchStates certificate (observe labels)).card,
        eventStop program (((eventAdvance program)^[time]) (some (observe labels))) = true := by
    simp only [halts, List.any_eq_true, List.mem_range]
  exact searched.trans (bounded.symm.trans (native_event_halting_iff program labels).symm)

section Cyclic

variable (ratio : ℚ) (numerator : 2 ≤ ratio.num.natAbs) (denominator : 2 ≤ ratio.den)
  (value : State degree → ℤ) (fiber : ℤ → Finset (State degree))
  (proper : ∀ state, stop program state = false → event program state = true →
    state ∈ fiber (value state))
  (transport : ∀ source target time, nextEvent program source = some (time, target) →
    stop program target = false → ∃ jump : ℤ,
      (value target : ℚ) = (value source : ℚ) * ratio ^ jump)

/-- Every former mixed single-ratio observable is a positive prime-budget certificate. -/
def Certificate.ofCyclic : Certificate program where
  primes := PrimeBudget.cyclicPrimes ratio
  prime := PrimeBudget.cyclicPrimes_prime ratio
  weight := PrimeBudget.cyclicWeight ratio
  positive := fun p _ => PrimeBudget.cyclicWeight_pos ratio numerator denominator p
  value := value
  fiber := fiber
  proper := proper
  transport := by
    intro source target time found running
    obtain ⟨jump, execution⟩ := transport source target time found running
    exact PrimeBudget.zpow_exactStep ratio numerator denominator (value source) (value target) jump execution

/-- The same search retains the complete mixed-ratio criterion, including signed powers. -/
theorem cyclic_halts_correct (labels : Labels) :
    halts (Certificate.ofCyclic ratio numerator denominator value fiber proper transport) (observe labels) = true ↔
      (program.eval (Labels.prepare labels)).Dom :=
  halts_correct _ labels

end Cyclic

end Monodromy.Research.NativeCharacter

namespace Monodromy.Research.ExpandingHolonomy
open CoupledContinuation Returns

private theorem four_three_balanced :
    PrimeBudget.Balanced {2, 3} (fun p => if p = 2 then 1 else 2) 4 3 := by
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · change (2 ^ 2 : ℕ).primeFactors ⊆ _
    rw [Nat.primeFactors_pow _ (by decide), two.primeFactors]
    simp
  · rw [three.primeFactors]
    simp
  · have four : (4 : ℕ).factorization = Finsupp.single 2 2 := by
      simpa using two.factorization_pow (k := 2)
    simp [PrimeBudget.budget, four, three.factorization, Finsupp.single_apply]

/-- The 4/3 native character preserves one positive two-prime budget. -/
def characterCertificate : NativeCharacter.Certificate program where
  primes := {2, 3}
  prime := by intro p member; simp at member; rcases member with rfl | rfl <;> decide
  weight := fun p => if p = 2 then 1 else 2
  positive := by intro p _; split <;> decide
  value := character
  fiber := fun value => fiberCandidates 4 (value + 36)
  proper := fun state running onSection => character_fiber_mem _ state running onSection rfl
  transport := by
    intro source target time found running
    have law := character_first_return source target time found running
    by_cases changed : scales source
    · rw [ite_eq_left changed] at law
      exact ⟨4, 3, four_three_balanced, law⟩
    · rw [ite_eq_right changed] at law
      exact ⟨1, 1, ⟨by decide, by decide, by simp, by simp, rfl⟩,
        by simpa only [one_mul] using law⟩

def halts (labels : Labels) : Bool := NativeCharacter.halts characterCertificate (observe labels)

theorem halts_correct (labels : Labels) :
    halts labels = true ↔ (program.eval (Labels.prepare labels)).Dom :=
  NativeCharacter.halts_correct characterCertificate labels

end Monodromy.Research.ExpandingHolonomy

