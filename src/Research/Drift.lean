module

public import Research.Word

/-!
# Finite transients from uniform drift of observed memory

Every memory coordinate influencing returned control has a row-independent
displacement. It follows an arithmetic progression independently of finite
routing; an unread coordinate may have arbitrary row-dependent drift.
Nonstationary observed coordinates eventually leave every probe support,
while stationary ones supply fixed parameters. The finite control tail gives
a stopping bound computed from word lengths and the initial branch labels.

All maps below describe the existing program and its actual returned roots;
the transient is an analysis bound, not an added execution mechanism.
It bounds completed-word returns in numeric magnitudes, not binary input
length or continuous travel time. Class membership is a semantic condition
on finite forms; an executable membership classifier is not asserted.
-/

@[expose] public section

namespace Monodromy.Research.NativeWords.Program

open CoupledContinuation

variable {degree : ℕ} [NeZero degree]

/-- The two lower displacements are independent of the selected table row. -/
def CommonDrift (program : CoupledContinuation.Program degree) : Prop :=
  ∃ left right : ℤ, ∀ index,
    (normalForm (program.table index)).leftShift = left ∧
      (normalForm (program.table index)).rightShift = right

/-- Every read coordinate has a row-independent drift. Unread coordinates
may change by arbitrary row-dependent translations. -/
def UniformReadDrift (program : CoupledContinuation.Program degree) : Prop :=
  ((∀ index, (normalForm (program.table index)).leftProfile = 0) ∨
    ∃ drift : ℤ, ∀ index, (normalForm (program.table index)).leftShift = drift) ∧
  ((∀ index, (normalForm (program.table index)).rightProfile = 0) ∨
    ∃ drift : ℤ, ∀ index, (normalForm (program.table index)).rightShift = drift)

/-- Outside the criterion, some read coordinate has genuinely row-dependent
displacement. This is potential table-level coupling, not evidence that the
witness rows are reached or essential to a particular computation. -/
theorem not_uniform_iff (program : CoupledContinuation.Program degree) :
    ¬ UniformReadDrift program ↔
      ((∃ index, (normalForm (program.table index)).leftProfile ≠ 0) ∧
        ∃ first second, (normalForm (program.table first)).leftShift ≠
          (normalForm (program.table second)).leftShift) ∨
      ((∃ index, (normalForm (program.table index)).rightProfile ≠ 0) ∧
        ∃ first second, (normalForm (program.table first)).rightShift ≠
          (normalForm (program.table second)).rightShift) := by
  classical
  have not_constant (move : Fin degree → ℤ) :
      (¬ ∃ drift : ℤ, ∀ index, move index = drift) ↔
        ∃ first second, move first ≠ move second := by
    constructor
    · intro varying
      by_contra no_pair
      push Not at no_pair
      exact varying ⟨move 0, fun index => no_pair index 0⟩
    · rintro ⟨first, second, different⟩ ⟨drift, same⟩
      exact different ((same first).trans (same second).symm)
  simp only [UniformReadDrift, not_and_or, not_or, not_forall, not_constant]

omit [NeZero degree] in
theorem commonDrift_uniform (program : CoupledContinuation.Program degree)
    (common : CommonDrift program) : UniformReadDrift program := by
  obtain ⟨left, right, same⟩ := common
  exact ⟨Or.inr ⟨left, fun index => (same index).1⟩,
    Or.inr ⟨right, fun index => (same index).2⟩⟩

omit [NeZero degree] in
theorem constantTable_common (program : CoupledContinuation.Program degree) (word : Word)
    (same : ∀ index, program.table index = word) : CommonDrift program := by
  refine ⟨(normalForm word).leftShift, (normalForm word).rightShift, ?_⟩
  intro index
  rw [same index]
  exact ⟨rfl, rfl⟩

omit [NeZero degree] in
theorem separated_uniform (program : CoupledContinuation.Program degree)
    (separated : Separated program) : UniformReadDrift program := by
  constructor
  · rcases separated.1 with fixed | unread
    · exact Or.inr ⟨0, fixed⟩
    · exact Or.inl unread
  · rcases separated.2 with fixed | unread
    · exact Or.inr ⟨0, fixed⟩
    · exact Or.inl unread

/-- Every probe position lies within this syntactic radius. -/
def radius (program : CoupledContinuation.Program degree) : ℕ :=
  Finset.univ.sup fun index => (program.table index).length

omit [NeZero degree] in
theorem length_le_radius (program : CoupledContinuation.Program degree) (index : Fin degree) :
    (program.table index).length ≤ radius program :=
  Finset.le_sup (f := fun index => (program.table index).length) (by simp)

/-- A single bound suffices for both moving coordinates, in either direction. -/
def transient (program : CoupledContinuation.Program degree) (labels : Labels) : ℕ :=
  labels.1.1.natAbs + labels.1.2.natAbs + radius program + 1

theorem affine_escape (initial drift : ℤ) (bound rounds : ℕ) (moves : drift ≠ 0)
    (later : initial.natAbs + bound + 1 ≤ rounds) :
    bound < (initial + (rounds : ℤ) * drift).natAbs := by
  have positive : 1 ≤ drift.natAbs := Int.natAbs_pos.mpr moves
  have grows : rounds ≤ rounds * drift.natAbs := by
    simpa using Nat.mul_le_mul_left rounds positive
  have triangle := Int.natAbs_sub_le (initial + (rounds : ℤ) * drift) initial
  have subtract : initial + (rounds : ℤ) * drift - initial = (rounds : ℤ) * drift := by ring
  rw [subtract, Int.natAbs_mul, Int.natAbs_natCast] at triangle
  omega

private theorem coordinate_affine {S Q : Type*} (next : S → S) (route : S → Q)
    (coordinate : S → ℤ) (shift : Q → ℤ) (drift : ℤ)
    (step : ∀ state, coordinate (next state) = coordinate state + shift (route state))
    (same : ∀ index, shift index = drift) (state : S) (rounds : ℕ) :
    coordinate ((next^[rounds]) state) = coordinate state + (rounds : ℤ) * drift := by
  induction rounds with
  | zero => simp
  | succ rounds previous =>
      rw [Function.iterate_succ_apply', step, same, previous]
      push_cast
      ring

private theorem coordinate_tail {S Q : Type*} (next : S → S) (route : S → Q)
    (coordinate : S → ℤ) (shift : Q → ℤ) (profile : Q → ℤ →₀ ℤ) (bound : ℕ)
    (step : ∀ state, coordinate (next state) = coordinate state + shift (route state))
    (outside : ∀ index value, bound < value.natAbs → profile index value = 0)
    (uniform : (∀ index, profile index = 0) ∨ ∃ drift, ∀ index, shift index = drift)
    (state : S) (start rounds : ℕ) (after_start : (coordinate state).natAbs + bound + 1 ≤ start)
    (later : start ≤ rounds) (index : Q) :
    profile index (coordinate ((next^[rounds]) state)) =
      profile index (coordinate ((next^[start]) state)) := by
  rcases uniform with unread | ⟨drift, same⟩
  · rw [unread]
    rfl
  · rw [coordinate_affine next route coordinate shift drift step same,
      coordinate_affine next route coordinate shift drift step same]
    by_cases fixed : drift = 0
    · simp [fixed]
    · rw [outside index _ (affine_escape _ drift bound rounds fixed (by omega)),
        outside index _ (affine_escape _ drift bound start fixed after_start)]

theorem quotient_tail (program : CoupledContinuation.Program degree)
    (uniform : UniformReadDrift program) (labels : Labels) (rounds : ℕ)
    (later : transient program labels ≤ rounds) :
    quotientAt program ((program.nextInt^[rounds]) labels).1 =
      quotientAt program ((program.nextInt^[transient program labels]) labels).1 := by
  have leftStep (state : Labels) : (program.nextInt state).1.1 = state.1.1 +
      (normalForm (program.table (CoupledContinuation.Program.indexInt degree state))).leftShift := by
    unfold CoupledContinuation.Program.nextInt
    rw [evalInt_memories]
  have rightStep (state : Labels) : (program.nextInt state).1.2 = state.1.2 +
      (normalForm (program.table (CoupledContinuation.Program.indexInt degree state))).rightShift := by
    unfold CoupledContinuation.Program.nextInt
    rw [evalInt_memories]
  have leftOutside (index : Fin degree) (value : ℤ) (outside : radius program < value.natAbs) :
      (normalForm (program.table index)).leftProfile value = 0 :=
    (normalForm_profiles_outside _ _ (lt_of_le_of_lt (length_le_radius program index) outside)).1
  have rightOutside (index : Fin degree) (value : ℤ) (outside : radius program < value.natAbs) :
      (normalForm (program.table index)).rightProfile value = 0 :=
    (normalForm_profiles_outside _ _ (lt_of_le_of_lt (length_le_radius program index) outside)).2
  funext index
  apply quotientAt_memory_eq program _ _ index
  · exact coordinate_tail program.nextInt (CoupledContinuation.Program.indexInt degree)
      (fun state => state.1.1) (fun index => (normalForm (program.table index)).leftShift)
      (fun index => (normalForm (program.table index)).leftProfile) (radius program)
      leftStep leftOutside uniform.1 labels (transient program labels) rounds
      (by simp only [transient]; omega) later index
  · exact coordinate_tail program.nextInt (CoupledContinuation.Program.indexInt degree)
      (fun state => state.1.2) (fun index => (normalForm (program.table index)).rightShift)
      (fun index => (normalForm (program.table index)).rightProfile) (radius program)
      rightStep rightOutside uniform.2 labels (transient program labels) rounds
      (by simp only [transient]; omega) later index

/-- The actual native stopping search is bounded by a syntactic transient
plus one finite-control orbit. -/
theorem uniform_halting_bound (program : CoupledContinuation.Program degree)
    (uniform : UniformReadDrift program) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔
      ∃ rounds < transient program labels + degree,
        program.haltInt ((program.nextInt^[rounds]) labels) = true := by
  rw [CoupledContinuation.Program.eval_dom_prepareInt]
  change (StateTransition.eval
    (Observation.stopped program.nextInt
      (fun state => program.stop (CoupledContinuation.Program.indexInt degree state))) labels).Dom ↔ _
  simpa only [Fintype.card_fin, CoupledContinuation.Program.haltInt] using
    eventual_control_halting_bound program.nextInt (CoupledContinuation.Program.indexInt degree)
      (fun state => quotientAt program state.1) program.stop (quotientAt_closed program)
      labels (transient program labels)
      (quotientAt program ((program.nextInt^[transient program labels]) labels).1)
      (quotient_tail program uniform labels)

/-- A bounded simulation of the existing return map; no future-state oracle is used. -/
def uniformHalts (program : CoupledContinuation.Program degree) (labels : Labels) : Bool :=
  (List.range (transient program labels + degree)).any
    (fun rounds => program.haltInt ((program.nextInt^[rounds]) labels))

theorem uniformHalts_eq_true (program : CoupledContinuation.Program degree)
    (uniform : UniformReadDrift program) (labels : Labels) :
    uniformHalts program labels = true ↔ (program.eval (Labels.prepare labels)).Dom := by
  rw [uniform_halting_bound program uniform]
  simp [uniformHalts]

theorem natAbs_primrec : Primrec Int.natAbs := by
  have pieces := IntegerPrimrec.cases (α := ℤ) (β := ℕ) Primrec.id
    Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂
  exact pieces.of_eq fun value => by cases value <;> rfl

omit [NeZero degree] in
theorem transient_primrec (program : CoupledContinuation.Program degree) :
    Primrec (transient program) :=
  Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (natAbs_primrec.comp (Primrec.fst.comp Primrec.fst))
      (natAbs_primrec.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const (radius program)))

/-- The full native halting predicate is primitive recursive on branch labels. -/
theorem uniform_halting_primrec (program : CoupledContinuation.Program degree)
    (uniform : UniformReadDrift program) :
    PrimrecPred (fun labels : Labels => (program.eval (Labels.prepare labels)).Dom) := by
  have complete (labels : Labels) :
      (StateTransition.eval (Observation.stopped program.nextInt program.haltInt) labels).Dom ↔
        ∃ rounds < transient program labels + degree,
          program.haltInt ((program.nextInt^[rounds]) labels) = true := by
    exact (CoupledContinuation.Program.eval_dom_prepareInt program labels).symm.trans
      (uniform_halting_bound program uniform labels)
  have decision := halting_primrec_of_bound program.nextInt program.haltInt
    (fun labels => transient program labels + degree)
    (CoupledContinuation.Program.primrec_nextInt program)
    (CoupledContinuation.Program.primrec_haltInt program)
    (Primrec.nat_add.comp (transient_primrec program) (Primrec.const degree)) complete
  exact decision.of_eq (fun labels =>
    (CoupledContinuation.Program.eval_dom_prepareInt program labels).symm)

end Monodromy.Research.NativeWords.Program
