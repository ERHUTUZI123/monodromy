module

public import Monodromy.ForwardBoundary
public import Research.Boundary
public import Mathlib.Data.Finsupp.Basic

/-!
# The action of a fixed native path word

Each signed word translates its two lower branch labels by fixed integers.
Its upper displacement is a constant plus two finitely supported functions,
one of each initial lower label. This describes the existing lifted action;
it does not introduce an execution rule. The classification concerns returned
states, not base-path homotopy classes. The finite forms remain proof
descriptions. Their constants and probe supports are extracted below by the
existing integer interpretation, solely to analyse the native execution.
-/

@[expose] public section

namespace Monodromy.Research.NativeWords

open CoupledContinuation

/-- Finite memory translations and finite conditional upper winding. -/
structure Form where
  leftShift : ℤ
  rightShift : ℤ
  controlShift : ℤ
  leftProfile : ℤ →₀ ℤ
  rightProfile : ℤ →₀ ℤ

def Form.eval (form : Form) (labels : Labels) : Labels :=
  ((labels.1.1 + form.leftShift, labels.1.2 + form.rightShift),
    labels.2 + form.controlShift + form.leftProfile labels.1.1 +
      form.rightProfile labels.1.2)

noncomputable def shiftProfile (profile : ℤ →₀ ℤ) (amount : ℤ) : ℤ →₀ ℤ :=
  Finsupp.comapDomain (fun value => value + amount) profile
    (fun _ _ _ _ same => add_right_cancel same)

@[simp] theorem shiftProfile_apply (profile : ℤ →₀ ℤ) (amount value : ℤ) :
    shiftProfile profile amount value = profile (value + amount) := rfl

@[simp] theorem shiftProfile_zero (amount : ℤ) : shiftProfile 0 amount = 0 := by
  ext value
  rfl

noncomputable def Form.prepend (gate : Gate) (backward : Bool) (form : Form) : Form :=
  let amount : ℤ := if backward then -1 else 1
  match gate with
  | .left => { form with
      leftShift := amount + form.leftShift
      leftProfile := shiftProfile form.leftProfile amount }
  | .right => { form with
      rightShift := amount + form.rightShift
      rightProfile := shiftProfile form.rightProfile amount }
  | .zeroLeft => { form with leftProfile := form.leftProfile + Finsupp.single 0 amount }
  | .zeroRight => { form with rightProfile := form.rightProfile + Finsupp.single 0 amount }
  | .control => { form with controlShift := amount + form.controlShift }

theorem Form.eval_prepend (gate : Gate) (backward : Bool) (form : Form) (labels : Labels) :
    (form.prepend gate backward).eval labels = form.eval (gate.evalInt backward labels) := by
  rcases labels with ⟨⟨left, right⟩, control⟩
  cases gate <;> cases backward <;>
    simp [Form.prepend, Form.eval, Gate.evalInt, Finsupp.single_apply,
      add_assoc, add_left_comm, add_comm, eq_comm]
  all_goals split_ifs <;> rfl

noncomputable def normalForm : Word → Form
  | [] => ⟨0, 0, 0, 0, 0⟩
  | (gate, backward) :: rest => (normalForm rest).prepend gate backward

/-- The finite word acts by two translations and two finite upper profiles. -/
theorem normalForm_eval (word : Word) (labels : Labels) :
    (normalForm word).eval labels = word.evalInt labels := by
  induction word generalizing labels with
  | nil => simp [normalForm, Form.eval, Word.evalInt]
  | cons atom rest recursive =>
      rcases atom with ⟨gate, backward⟩
      rw [normalForm, Form.eval_prepend, recursive]
      rfl

/-- The same form describes actual successive path lifting. -/
theorem execute_normalForm (word : Word) (labels : Labels) :
    execute (Word.driver word) (Labels.prepare labels) =
      Labels.prepare ((normalForm word).eval labels) := by
  rw [normalForm_eval]
  exact Word.execute_evalInt word labels

/-- Finite support separates the constant from the two memory profiles. -/
theorem Form.ext_of_eval_eq {first second : Form}
    (same : ∀ labels, first.eval labels = second.eval labels) : first = second := by
  classical
  have leftShift : first.leftShift = second.leftShift := by
    simpa [Form.eval] using congrArg (fun labels : Labels => labels.1.1) (same 0)
  have rightShift : first.rightShift = second.rightShift := by
    simpa [Form.eval] using congrArg (fun labels : Labels => labels.1.2) (same 0)
  have control (left right : ℤ) :
      first.controlShift + first.leftProfile left + first.rightProfile right =
        second.controlShift + second.leftProfile left + second.rightProfile right := by
    simpa [Form.eval] using congrArg (fun labels : Labels => labels.2) (same ((left, right), 0))
  obtain ⟨left, outsideLeft⟩ := (first.leftProfile.support ∪ second.leftProfile.support).exists_notMem
  obtain ⟨right, outsideRight⟩ := (first.rightProfile.support ∪ second.rightProfile.support).exists_notMem
  simp only [Finset.mem_union, not_or] at outsideLeft outsideRight
  have leftFirst : first.leftProfile left = 0 :=
    Finsupp.notMem_support_iff.mp outsideLeft.1
  have leftSecond : second.leftProfile left = 0 :=
    Finsupp.notMem_support_iff.mp outsideLeft.2
  have rightFirst : first.rightProfile right = 0 :=
    Finsupp.notMem_support_iff.mp outsideRight.1
  have rightSecond : second.rightProfile right = 0 :=
    Finsupp.notMem_support_iff.mp outsideRight.2
  have controlShift : first.controlShift = second.controlShift := by
    simpa [leftFirst, leftSecond, rightFirst, rightSecond] using control left right
  have leftProfile : first.leftProfile = second.leftProfile := by
    ext value
    have identity := control value right
    simp only [rightFirst, rightSecond, add_zero, controlShift] at identity
    exact add_left_cancel identity
  have rightProfile : first.rightProfile = second.rightProfile := by
    ext value
    have identity := control left value
    simp only [leftFirst, leftSecond, add_zero, controlShift] at identity
    exact add_left_cancel identity
  cases first
  cases second
  simp only [Form.mk.injEq]
  exact ⟨leftShift, rightShift, controlShift, leftProfile, rightProfile⟩

/-- Equality of fixed-word actions is equality of their finite forms. -/
theorem normalForm_eq_iff (first second : Word) :
    normalForm first = normalForm second ↔ ∀ labels, first.evalInt labels = second.evalInt labels := by
  constructor
  · intro same labels
    rw [← normalForm_eval, ← normalForm_eval, same]
  · intro same
    apply Form.ext_of_eval_eq
    intro labels
    simpa only [normalForm_eval] using same labels

/-- Upper translations commute with every fixed native word. -/
theorem evalInt_control_translation (word : Word) (labels : Labels) (amount : ℤ) :
    word.evalInt (labels.1, labels.2 + amount) =
      ((word.evalInt labels).1, (word.evalInt labels).2 + amount) := by
  rw [← normalForm_eval, ← normalForm_eval]
  simp only [Form.eval]
  congr 1
  omega

/-- A word's lower displacement is fixed independently of all retained roots. -/
theorem evalInt_memories (word : Word) (labels : Labels) :
    (word.evalInt labels).1 =
      (labels.1.1 + (normalForm word).leftShift, labels.1.2 + (normalForm word).rightShift) := by
  rw [← normalForm_eval]
  rfl

theorem normalForm_profiles_probeFree (word : Word) (free : word.ProbeFree) :
    (normalForm word).leftProfile = 0 ∧ (normalForm word).rightProfile = 0 := by
  induction word with
  | nil => exact ⟨rfl, rfl⟩
  | cons atom rest previous =>
      rcases atom with ⟨gate, backward⟩
      change gate.ProbeFree ∧ Word.ProbeFree rest at free
      have profiles := previous free.2
      cases gate <;> simp_all [Gate.ProbeFree, normalForm, Form.prepend]

private theorem natAbs_signed_shift (value : ℤ) (backward : Bool) :
    value.natAbs ≤ (value + if backward then -1 else 1).natAbs + 1 := by
  have bound := Int.natAbs_sub_le (value + if backward then -1 else 1)
    (if backward then -1 else 1)
  cases backward <;> simpa using bound

/-- A word can probe only offsets within its syntactic length. This explicit
radius is independent of the noncomputable finite-form representation. -/
theorem normalForm_profiles_outside (word : Word) (value : ℤ)
    (outside : word.length < value.natAbs) :
    (normalForm word).leftProfile value = 0 ∧
      (normalForm word).rightProfile value = 0 := by
  induction word generalizing value with
  | nil => simp [normalForm]
  | cons atom rest previous =>
      rcases atom with ⟨gate, backward⟩
      have outside_rest : rest.length < value.natAbs := by
        simp only [List.length_cons] at outside
        omega
      have outside_shift : rest.length < (value + if backward then -1 else 1).natAbs := by
        have shift := natAbs_signed_shift value backward
        simp only [List.length_cons] at outside
        omega
      have values := previous value outside_rest
      have shifted := previous (value + if backward then -1 else 1) outside_shift
      have nonzero : value ≠ 0 := by
        intro zero
        subst value
        simp at outside
      cases gate <;>
        simp [normalForm, Form.prepend, values.1, values.2, shifted.1, shifted.2,
          nonzero]

/-- The same syntactic radius bounds each complete lower displacement. -/
theorem normalForm_shift_bound (word : Word) :
    (normalForm word).leftShift.natAbs ≤ word.length ∧
      (normalForm word).rightShift.natAbs ≤ word.length := by
  induction word with
  | nil => simp [normalForm]
  | cons atom rest previous =>
      rcases atom with ⟨gate, backward⟩
      have signed : (if backward then -1 else 1 : ℤ).natAbs = 1 := by
        cases backward <;> decide
      have left := Int.natAbs_add_le (if backward then -1 else 1) (normalForm rest).leftShift
      have right := Int.natAbs_add_le (if backward then -1 else 1) (normalForm rest).rightShift
      rw [signed] at left right
      cases gate <;> simp only [normalForm, Form.prepend, List.length_cons] <;>
        constructor <;> omega

/-- Evaluate beyond both finite probe supports to recover the constant winding. -/
def controlOffset (word : Word) : ℤ :=
  (word.evalInt ((((word.length + 1 : ℕ) : ℤ), ((word.length + 1 : ℕ) : ℤ)), 0)).2

/-- Effective net left dependence of the original word's returned winding. -/
def leftRead (word : Word) (value : ℤ) : ℤ :=
  (word.evalInt ((value, ((word.length + 1 : ℕ) : ℤ)), 0)).2 - controlOffset word

/-- Effective net right dependence of the original word's returned winding. -/
def rightRead (word : Word) (value : ℤ) : ℤ :=
  (word.evalInt ((((word.length + 1 : ℕ) : ℤ), value), 0)).2 - controlOffset word

private theorem profiles_at_far (word : Word) :
    (normalForm word).leftProfile ((word.length + 1 : ℕ) : ℤ) = 0 ∧
      (normalForm word).rightProfile ((word.length + 1 : ℕ) : ℤ) = 0 :=
  normalForm_profiles_outside word _ (by rw [Int.natAbs_natCast]; omega)

theorem controlOffset_eq (word : Word) :
    controlOffset word = (normalForm word).controlShift := by
  rw [controlOffset, ← normalForm_eval]
  simp only [Form.eval, zero_add, (profiles_at_far word).1, (profiles_at_far word).2,
    add_zero]

theorem leftRead_eq (word : Word) (value : ℤ) :
    leftRead word value = (normalForm word).leftProfile value := by
  rw [leftRead, controlOffset_eq, ← normalForm_eval]
  simp only [Form.eval, zero_add, (profiles_at_far word).2, add_zero]
  omega

theorem rightRead_eq (word : Word) (value : ℤ) :
    rightRead word value = (normalForm word).rightProfile value := by
  rw [rightRead, controlOffset_eq, ← normalForm_eval]
  simp only [Form.eval, zero_add, (profiles_at_far word).1, add_zero]
  omega

/-- Exact finite event lines, obtained from word data rather than a new operation. -/
def leftSupport (word : Word) : Finset ℤ :=
  (Finset.Icc (-(word.length : ℤ)) (word.length : ℤ)).filter (leftRead word · ≠ 0)

def rightSupport (word : Word) : Finset ℤ :=
  (Finset.Icc (-(word.length : ℤ)) (word.length : ℤ)).filter (rightRead word · ≠ 0)

theorem leftSupport_eq (word : Word) :
    leftSupport word = (normalForm word).leftProfile.support := by
  ext value
  simp only [leftSupport, Finset.mem_filter, leftRead_eq, Finsupp.mem_support_iff]
  apply and_iff_right_of_imp
  intro probed
  have bound : value.natAbs ≤ word.length := by
    by_contra outside
    exact probed (normalForm_profiles_outside word value (by omega)).1
  have upper := Int.le_natAbs (a := value)
  have lower := Int.le_natAbs (a := -value)
  rw [Int.natAbs_neg] at lower
  simp only [Finset.mem_Icc]
  omega

theorem rightSupport_eq (word : Word) :
    rightSupport word = (normalForm word).rightProfile.support := by
  ext value
  simp only [rightSupport, Finset.mem_filter, rightRead_eq, Finsupp.mem_support_iff]
  apply and_iff_right_of_imp
  intro probed
  have bound : value.natAbs ≤ word.length := by
    by_contra outside
    exact probed (normalForm_profiles_outside word value (by omega)).2
  have upper := Int.le_natAbs (a := value)
  have lower := Int.le_natAbs (a := -value)
  rw [Int.natAbs_neg] at lower
  simp only [Finset.mem_Icc]
  omega

namespace Program

variable {degree : ℕ} [NeZero degree]

/-- Every completed table word restores both lower branch labels. -/
def Balanced (program : CoupledContinuation.Program degree) : Prop :=
  ∀ index, (normalForm (program.table index)).leftShift = 0 ∧
    (normalForm (program.table index)).rightShift = 0

/-- Globally, each memory is restored by every row or read by no row.
The disjunction is outside the row quantifier: separate read and write rows
can interact through the finite router. Reading here means a net dependence
of the returned control label; cancelling internal probes remain allowed.
-/
def Separated (program : CoupledContinuation.Program degree) : Prop :=
  ((∀ index, (normalForm (program.table index)).leftShift = 0) ∨
    (∀ index, (normalForm (program.table index)).leftProfile = 0)) ∧
  ((∀ index, (normalForm (program.table index)).rightShift = 0) ∨
    (∀ index, (normalForm (program.table index)).rightProfile = 0))

omit [NeZero degree] in
theorem balanced_separated (program : CoupledContinuation.Program degree)
    (balanced : Balanced program) : Separated program :=
  ⟨Or.inl (fun index => (balanced index).1), Or.inl (fun index => (balanced index).2)⟩

omit [NeZero degree] in
theorem probeFree_separated (program : CoupledContinuation.Program degree)
    (free : program.ProbeFree) : Separated program :=
  ⟨Or.inr (fun index => (normalForm_profiles_probeFree _ (free index)).1),
    Or.inr (fun index => (normalForm_profiles_probeFree _ (free index)).2)⟩

/-- For fixed memories, the observed control root has finitely many successors. -/
def quotientAt (program : CoupledContinuation.Program degree) (memory : ℤ × ℤ)
    (index : Fin degree) : Fin degree :=
  CoupledContinuation.Program.indexInt degree
    (Word.evalInt (program.table index) (memory, index.val))

theorem quotientAt_closed (program : CoupledContinuation.Program degree) (labels : Labels) :
    CoupledContinuation.Program.indexInt degree (program.nextInt labels) =
      quotientAt program labels.1 (CoupledContinuation.Program.indexInt degree labels) := by
  apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
  unfold CoupledContinuation.Program.nextInt
  rw [← normalForm_eval, ← normalForm_eval]
  change (labels.2 + _ + _ + _) % (degree : ℤ) =
    (((CoupledContinuation.Program.indexInt degree labels).val : ℤ) + _ + _ + _) % (degree : ℤ)
  simp only [Int.add_emod, CoupledContinuation.Program.indexInt_cast, Int.emod_emod]

private theorem fixed_profile_next {S Q : Type*}
    (next : S → S) (route : S → Q) (coordinate : S → ℤ)
    (shift : Q → ℤ) (profile : Q → ℤ →₀ ℤ)
    (step : ∀ state, coordinate (next state) = coordinate state + shift (route state))
    (separated : (∀ index, shift index = 0) ∨ (∀ index, profile index = 0))
    (state : S) (index : Q) :
    profile index (coordinate (next state)) = profile index (coordinate state) := by
  rcases separated with restored | unread
  · rw [step, restored, add_zero]
  · rw [unread]
    rfl

private theorem separated_profiles (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) (index : Fin degree) :
    (normalForm (program.table index)).leftProfile (program.nextInt labels).1.1 =
      (normalForm (program.table index)).leftProfile labels.1.1 ∧
    (normalForm (program.table index)).rightProfile (program.nextInt labels).1.2 =
      (normalForm (program.table index)).rightProfile labels.1.2 := by
  have leftStep (state : Labels) :
      (program.nextInt state).1.1 = state.1.1 +
        (normalForm (program.table (CoupledContinuation.Program.indexInt degree state))).leftShift := by
    unfold CoupledContinuation.Program.nextInt
    rw [evalInt_memories]
  have rightStep (state : Labels) :
      (program.nextInt state).1.2 = state.1.2 +
        (normalForm (program.table (CoupledContinuation.Program.indexInt degree state))).rightShift := by
    unfold CoupledContinuation.Program.nextInt
    rw [evalInt_memories]
  exact ⟨fixed_profile_next program.nextInt (CoupledContinuation.Program.indexInt degree)
    (fun state => state.1.1) (fun index => (normalForm (program.table index)).leftShift)
    (fun index => (normalForm (program.table index)).leftProfile) leftStep separated.1
    labels index,
    fixed_profile_next program.nextInt (CoupledContinuation.Program.indexInt degree)
    (fun state => state.1.2) (fun index => (normalForm (program.table index)).rightShift)
    (fun index => (normalForm (program.table index)).rightProfile) rightStep separated.2
    labels index⟩

theorem quotientAt_memory_eq (program : CoupledContinuation.Program degree)
    (first second : ℤ × ℤ) (index : Fin degree)
    (left : (normalForm (program.table index)).leftProfile first.1 =
      (normalForm (program.table index)).leftProfile second.1)
    (right : (normalForm (program.table index)).rightProfile first.2 =
      (normalForm (program.table index)).rightProfile second.2) :
    quotientAt program first index = quotientAt program second index := by
  apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
  rw [← normalForm_eval, ← normalForm_eval]
  simp only [Form.eval, left, right]

/-- The complete finite successor table, as a proof observation, stays fixed. -/
theorem separated_quotient_invariant (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) :
    quotientAt program (program.nextInt labels).1 = quotientAt program labels.1 := by
  funext index
  have profiles := separated_profiles program separated labels index
  exact quotientAt_memory_eq program _ _ index profiles.1 profiles.2

/-- The invariant table also supplies a finite stopping quotient for all labels. -/
theorem separated_finite_observation (program : CoupledContinuation.Program degree)
    (separated : Separated program) :
    HasFiniteStoppingObservation program.nextInt program.haltInt :=
  finite_observation_of_invariant_control program.nextInt
    (CoupledContinuation.Program.indexInt degree) (fun state => quotientAt program state.1)
    program.stop (quotientAt_closed program) (separated_quotient_invariant program separated)

theorem separated_iterate_index (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) (rounds : ℕ) :
    CoupledContinuation.Program.indexInt degree ((program.nextInt^[rounds]) labels) =
      ((quotientAt program labels.1)^[rounds])
        (CoupledContinuation.Program.indexInt degree labels) :=
  invariant_control_iterate program.nextInt (CoupledContinuation.Program.indexInt degree)
    (fun state => quotientAt program state.1) (quotientAt_closed program)
    (separated_quotient_invariant program separated) labels rounds

/-- A global separation of reads and writes leaves only a finite control orbit. -/
theorem separated_halting_bound (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔ ∃ rounds < degree,
      program.stop (((quotientAt program labels.1)^[rounds])
        (CoupledContinuation.Program.indexInt degree labels)) = true := by
  rw [CoupledContinuation.Program.eval_dom_prepareInt]
  change (StateTransition.eval
    (Observation.stopped program.nextInt
      (fun state => program.stop (CoupledContinuation.Program.indexInt degree state))) labels).Dom ↔ _
  simpa only [Fintype.card_fin] using invariant_control_halting_bound program.nextInt
    (CoupledContinuation.Program.indexInt degree) (fun state => quotientAt program state.1)
    program.stop (quotientAt_closed program) (separated_quotient_invariant program separated) labels

/-- Conditional winding remains allowed, but restored memories give a bounded stop test. -/
theorem balanced_halting_bound (program : CoupledContinuation.Program degree)
    (balanced : Balanced program) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔ ∃ rounds < degree,
      program.stop (((quotientAt program labels.1)^[rounds])
        (CoupledContinuation.Program.indexInt degree labels)) = true :=
  separated_halting_bound program (balanced_separated program balanced) labels

/-- This finite search uses the existing integer interpretation of the geometric words. -/
def separatedHalts (program : CoupledContinuation.Program degree) (labels : Labels) : Bool :=
  Observation.finiteHalts (quotientAt program labels.1) program.stop
    (CoupledContinuation.Program.indexInt degree labels)

theorem separatedHalts_eq_true (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) :
    separatedHalts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  rw [separated_halting_bound program separated]
  simp [separatedHalts, Observation.finiteHalts]

theorem separated_halting_bounded_iterates (program : CoupledContinuation.Program degree)
    (separated : Separated program) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔ ∃ rounds < degree,
      program.haltInt ((program.nextInt^[rounds]) labels) = true := by
  simpa only [CoupledContinuation.Program.haltInt, separated_iterate_index program separated] using
    separated_halting_bound program separated labels

/-- The new fragment has a primitive-recursive native halting predicate. -/
theorem separated_halting_primrec (program : CoupledContinuation.Program degree)
    (separated : Separated program) :
    PrimrecPred (fun labels : Labels => (program.eval (Labels.prepare labels)).Dom) := by
  have decision := halting_primrec_of_bound program.nextInt program.haltInt (fun _ => degree)
    (CoupledContinuation.Program.primrec_nextInt program)
    (CoupledContinuation.Program.primrec_haltInt program) (Primrec.const degree)
    (fun labels => (CoupledContinuation.Program.eval_dom_prepareInt program labels).symm.trans
      (separated_halting_bounded_iterates program separated labels))
  exact decision.of_eq (fun labels =>
    (CoupledContinuation.Program.eval_dom_prepareInt program labels).symm)

theorem balanced_halting_primrec (program : CoupledContinuation.Program degree)
    (balanced : Balanced program) :
    PrimrecPred (fun labels : Labels => (program.eval (Labels.prepare labels)).Dom) :=
  separated_halting_primrec program (balanced_separated program balanced)

/-- The existing zero-reading example belongs to the bounded fragment. -/
theorem zeroTest_balanced : Balanced zeroTest := by
  intro index
  simp [zeroTest, Word.atom, normalForm, Form.prepend]

theorem zeroTest_separated : Separated zeroTest :=
  balanced_separated zeroTest zeroTest_balanced

theorem zeroTest_not_probeFree : ¬ zeroTest.ProbeFree := by
  intro free
  exact no_probeFree_zeroTest zeroTest free (fun _ => Iff.rfl)

/-- Read the fixed left memory, then move the unread right memory. -/
def mixedReadWrite : CoupledContinuation.Program 2 where
  table := fun _ => [(.zeroLeft, false), (.right, false)]
  stop := fun index => index.val == 1

/-- The criterion includes programs outside both earlier sufficient fragments. -/
theorem mixedReadWrite_separation : Separated mixedReadWrite ∧
    ¬ Balanced mixedReadWrite ∧ ¬ mixedReadWrite.ProbeFree := by
  refine ⟨⟨Or.inl ?_, Or.inr ?_⟩, ?_, ?_⟩
  · intro index
    rfl
  · intro index
    simp [mixedReadWrite, normalForm, Form.prepend]
  · intro balanced
    have impossible := (balanced 0).2
    norm_num [mixedReadWrite, normalForm, Form.prepend] at impossible
  · intro free
    have impossible := free 0
    simp [mixedReadWrite, Word.ProbeFree, Gate.ProbeFree] at impossible

end Program

end Monodromy.Research.NativeWords
