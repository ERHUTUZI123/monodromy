module

public import Research.Drift

/-!
# One observed memory coordinate

When every returned right-memory profile vanishes, the left branch and the
finite control root form an autonomous observation of the existing execution.
The discarded right branch and the unobserved upper quotient may still move.
This is an exact proof quotient, not an additional native execution rule.

The projected transition is evaluated by the existing finite words. Outside
the syntactic probe band its finite control is independent of the left label,
and its lower displacement is bounded by the same word-length radius.
-/

@[expose] public section

namespace Monodromy.Research.OneMemory

open CoupledContinuation NativeWords

variable {degree : ℕ} [NeZero degree]

abbrev State (degree : ℕ) := ℤ × Fin degree

/-- No table word has a net returned-control dependence on right memory. -/
def RightUnread (program : CoupledContinuation.Program degree) : Prop :=
  ∀ index, (normalForm (program.table index)).rightProfile = 0

def observe (labels : Labels) : State degree :=
  (labels.1.1, CoupledContinuation.Program.indexInt degree labels)

/-- Evaluate the original selected word on a representative of the observation. -/
def next (program : CoupledContinuation.Program degree) (state : State degree) : State degree :=
  observe (Word.evalInt (program.table state.2) ((state.1, 0), state.2.val))

def stop (program : CoupledContinuation.Program degree) (state : State degree) : Bool :=
  program.stop state.2

theorem observe_stop (program : CoupledContinuation.Program degree) (labels : Labels) :
    stop program (observe labels) = program.haltInt labels := rfl

def eval (program : CoupledContinuation.Program degree) : State degree → Part (State degree) :=
  StateTransition.eval (Observation.stopped (next program) (stop program))

/-- The unread coordinate is forgotten exactly, including negative branch labels. -/
theorem observe_next (program : CoupledContinuation.Program degree)
    (unread : RightUnread program) (labels : Labels) :
    observe (program.nextInt labels) = next program (observe labels) := by
  apply Prod.ext
  · simp only [observe, next, CoupledContinuation.Program.nextInt, evalInt_memories]
  · apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
    change ((Word.evalInt (program.table (CoupledContinuation.Program.indexInt degree labels))
      labels).2) % (degree : ℤ) =
        ((Word.evalInt (program.table (CoupledContinuation.Program.indexInt degree labels))
          ((labels.1.1, 0), (CoupledContinuation.Program.indexInt degree labels).val)).2) % (degree : ℤ)
    rw [← normalForm_eval, ← normalForm_eval]
    have blind := unread (CoupledContinuation.Program.indexInt degree labels)
    simp only [Form.eval, blind, Finsupp.zero_apply, add_zero,
      Int.add_emod, CoupledContinuation.Program.indexInt_cast, Int.emod_emod]

/-- Complete projected partial execution, not just finite-prefix compatibility. -/
theorem eval_projection (program : CoupledContinuation.Program degree)
    (unread : RightUnread program) (labels : Labels) :
    eval program (observe labels) = observe <$> program.evalInt labels := by
  exact Observation.observed_eval observe program.nextInt (next program) (stop program)
    (observe_next program unread) labels

/-- The quotient preserves stopping of the actual covering-space execution. -/
theorem native_dom (program : CoupledContinuation.Program degree)
    (unread : RightUnread program) (labels : Labels) :
    (program.eval (Labels.prepare labels)).Dom ↔ (eval program (observe labels)).Dom := by
  rw [CoupledContinuation.Program.eval_dom_prepareInt, eval_projection program unread]
  rfl

/-- A computable presentation of each row's lower displacement. -/
def jump (program : CoupledContinuation.Program degree) (index : Fin degree) : ℤ :=
  (Word.evalInt (program.table index) 0).1.1

omit [NeZero degree] in
theorem jump_eq (program : CoupledContinuation.Program degree) (index : Fin degree) :
    jump program index = (normalForm (program.table index)).leftShift := by
  rw [jump, evalInt_memories]
  simp

theorem next_left (program : CoupledContinuation.Program degree) (state : State degree) :
    (next program state).1 = state.1 + jump program state.2 := by
  simp only [next, observe, evalInt_memories, jump_eq]

omit [NeZero degree] in
theorem jump_bound (program : CoupledContinuation.Program degree) (index : Fin degree) :
    (jump program index).natAbs ≤ NativeWords.Program.radius program := by
  rw [jump_eq]
  exact (normalForm_shift_bound (program.table index)).1.trans
    (NativeWords.Program.length_le_radius program index)

/-- The far control table is computed by the original word at a fixed far label. -/
def farTurn (program : CoupledContinuation.Program degree) (index : Fin degree) : Fin degree :=
  (next program ((NativeWords.Program.radius program : ℤ) + 1, index)).2

theorem next_far (program : CoupledContinuation.Program degree) (state : State degree)
    (outside : NativeWords.Program.radius program < state.1.natAbs) :
    next program state = (state.1 + jump program state.2, farTurn program state.2) := by
  apply Prod.ext
  · exact next_left program state
  · apply CoupledContinuation.Program.indexInt_eq_of_mod_eq
    change ((Word.evalInt (program.table state.2) ((state.1, 0), state.2.val)).2) % (degree : ℤ) =
      ((Word.evalInt (program.table state.2)
        ((((NativeWords.Program.radius program : ℤ) + 1), 0), state.2.val)).2) % (degree : ℤ)
    have here := (normalForm_profiles_outside (program.table state.2) state.1
      (lt_of_le_of_lt (NativeWords.Program.length_le_radius program state.2) outside)).1
    have far : (program.table state.2).length <
        ((NativeWords.Program.radius program : ℤ) + 1).natAbs := by
      have bound := NativeWords.Program.length_le_radius program state.2
      have cast : (NativeWords.Program.radius program : ℤ) + 1 =
          ((NativeWords.Program.radius program + 1 : ℕ) : ℤ) := by
        push_cast
        rfl
      rw [cast, Int.natAbs_natCast]
      omega
    have there := (normalForm_profiles_outside (program.table state.2)
      ((NativeWords.Program.radius program : ℤ) + 1) far).1
    rw [← normalForm_eval, ← normalForm_eval]
    simp only [Form.eval, here, there]

theorem observe_primrec : Primrec (observe (degree := degree)) :=
  (Primrec.fst.comp Primrec.fst).pair CoupledContinuation.Program.primrec_indexInt

/-- The quotient evaluates the original finite word table effectively. -/
theorem next_primrec (program : CoupledContinuation.Program degree) : Primrec (next program) := by
  have representative : Primrec (fun state : State degree =>
      ((state.1, (0 : ℤ)), (state.2.val : ℤ))) :=
    (Primrec.fst.pair (Primrec.const 0)).pair
      (IntegerPrimrec.ofNat.comp (Primrec.fin_val.comp Primrec.snd))
  have words : Primrec₂ (fun index : Fin degree => Word.evalInt (program.table index)) :=
    Primrec.fin_curry₁.mpr (fun index => Word.primrec_evalInt (program.table index))
  exact observe_primrec.comp (words.comp Primrec.snd representative)

omit [NeZero degree] in
theorem stop_primrec (program : CoupledContinuation.Program degree) : Primrec (stop program) :=
  (Primrec.dom_finite program.stop).comp Primrec.snd

/-- The interval radius used by the first-stopping-prefix height argument. -/
def heightBound (program : CoupledContinuation.Program degree) (state : State degree) : ℕ :=
  max state.1.natAbs (NativeWords.Program.radius program) +
    (degree + 1) * NativeWords.Program.radius program

/-- The number of projected states in the corresponding finite interval. -/
def returnBound (program : CoupledContinuation.Program degree) (state : State degree) : ℕ :=
  degree * (2 * heightBound program state + 1)

omit [NeZero degree] in
theorem heightBound_primrec (program : CoupledContinuation.Program degree) :
    Primrec (heightBound program) :=
  Primrec.nat_add.comp
    (Primrec.nat_max.comp (NativeWords.Program.natAbs_primrec.comp Primrec.fst)
      (Primrec.const (NativeWords.Program.radius program)))
    (Primrec.const ((degree + 1) * NativeWords.Program.radius program))

omit [NeZero degree] in
theorem returnBound_primrec (program : CoupledContinuation.Program degree) :
    Primrec (returnBound program) :=
  Primrec.nat_mul.comp (Primrec.const degree)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (heightBound_primrec program)))

end Monodromy.Research.OneMemory
