module

public import Research.Drift

/-!
# A translated zero probe distinguishes infinitely many branches

The negative left-memory loop and the positive left zero probe already prevent
a finite autonomous observation from retaining the control root of degree two.
Translate the first of two branches to zero; the same translation followed by
the probe distinguishes the second branch unless it was the same branch.

The arithmetic statement is transferred to actual native lifts below. Its
conclusion concerns finite action-compatible observations. Computational
universality requires the separate execution and compilation theorems.
-/

@[expose] public section

namespace Monodromy.Research.Separation

open CoupledContinuation

private theorem left_backward_iterate (count : ℕ) (left right control : ℤ) :
    (Gate.evalInt .left true)^[count] ((left, right), control) =
      ((left - (count : ℤ), right), control) := by
  induction count generalizing left with
  | zero => simp
  | succ count previous =>
      rw [Function.iterate_succ_apply]
      change (Gate.evalInt .left true)^[count] ((left + -1, right), control) = _
      rw [previous]
      push_cast
      congr 2
      omega

/-- Every autonomous observation of these two gates that retains control parity
separates all nonnegative left-memory branches. -/
theorem left_branches_injective {F : Type*} (observe : Labels → F)
    (shift probe : F → F) (read : F → Fin 2)
    (shift_closed : ∀ labels,
      observe (Gate.evalInt .left true labels) = shift (observe labels))
    (probe_closed : ∀ labels,
      observe (Gate.evalInt .zeroLeft false labels) = probe (observe labels))
    (read_control : ∀ labels, read (observe labels) = Program.indexInt 2 labels) :
    Function.Injective (fun branch : ℕ => observe (((branch : ℤ), 0), 0)) := by
  intro first second same
  have shifted : observe ((0, 0), 0) =
      observe (((second : ℤ) - (first : ℤ), 0), 0) := by
    have iterate_closed : Function.Semiconj observe (Gate.evalInt .left true) shift :=
      shift_closed
    have first_closed := iterate_closed.iterate_right first (((first : ℤ), 0), 0)
    have second_closed := iterate_closed.iterate_right first (((second : ℤ), 0), 0)
    rw [left_backward_iterate, sub_self] at first_closed
    rw [left_backward_iterate] at second_closed
    exact first_closed.trans ((congrArg (shift^[first]) same).trans second_closed.symm)
  have probed : observe (Gate.evalInt .zeroLeft false (((0, 0), 0) : Labels)) =
      observe (Gate.evalInt .zeroLeft false
        ((((second : ℤ) - (first : ℤ), 0), 0) : Labels)) :=
    (probe_closed _).trans ((congrArg probe shifted).trans (probe_closed _).symm)
  have distinguished := congrArg read probed
  rw [read_control, read_control] at distinguished
  by_contra different
  have nonzero : (second : ℤ) - (first : ℤ) ≠ 0 := by
    intro zero
    have equal : second = first := by exact_mod_cast sub_eq_zero.mp zero
    exact different equal.symm
  norm_num [Gate.evalInt, Program.indexInt, nonzero] at distinguished

/-- A finite quotient closed under the negative memory shift and the zero probe
cannot retain even the degree-two control observation. -/
theorem no_finite_label_observation {F : Type*} [Fintype F]
    (observe : Labels → F) (shift probe : F → F) (read : F → Fin 2)
    (shift_closed : ∀ labels,
      observe (Gate.evalInt .left true labels) = shift (observe labels))
    (probe_closed : ∀ labels,
      observe (Gate.evalInt .zeroLeft false labels) = probe (observe labels)) :
    ¬ ∀ labels, read (observe labels) = Program.indexInt 2 labels := by
  intro read_control
  have injective := left_branches_injective observe shift probe read
    shift_closed probe_closed read_control
  have too_many := Fintype.card_le_of_injective
    (fun index : Fin (Fintype.card F + 1) => observe (((index.val : ℤ), 0), 0))
    (fun first second same => Fin.ext (injective same))
  simp only [Fintype.card_fin] at too_many
  omega

/-- The same obstruction holds for the actual lifted operations on the coupled
covering fiber; integer labels enter only through the proved coordinate map. -/
theorem no_finite_native_observation {F : Type*} [Fintype F]
    (observe : Memory → F) (shift probe : F → F) (read : F → Fin 2)
    (shift_closed : ∀ state,
      observe (execute A_left.reverse state) = shift (observe state))
    (probe_closed : ∀ state,
      observe (execute B_left state) = probe (observe state)) :
    ¬ ∀ labels, read (observe (Labels.prepare labels)) = Program.indexInt 2 labels := by
  apply no_finite_label_observation (fun labels => observe (Labels.prepare labels))
    shift probe read
  · intro labels
    rw [← Gate.execute_evalInt .left true labels]
    exact shift_closed _
  · intro labels
    rw [← Gate.execute_evalInt .zeroLeft false labels]
    exact probe_closed _

end Monodromy.Research.Separation

/-!
## Opposite signed drifts can revisit a probe indefinitely

Equal nonzero speeds do not imply escape from finite probe supports. The
example below tests that weakening of the drift hypothesis, not decidability
of a larger language: its stopping bits are all false.
-/

namespace Monodromy.Research.Oscillation

open CoupledContinuation NativeWords

def alternating : Program 2 where
  table := fun index => if index.val = 0 then
    [(.zeroLeft, false), (.left, false)] else [(.left, true), (.control, false)]
  stop := fun _ => false

private theorem first_return (control : ℤ) :
    alternating.nextInt (((0, 0), 2 * control) : Labels) = ((1, 0), 2 * control + 1) := by
  simp [alternating, Program.nextInt, Program.indexInt, Word.evalInt, Gate.evalInt]

private theorem second_return (control : ℤ) :
    alternating.nextInt (((1, 0), 2 * control + 1) : Labels) = ((0, 0), 2 * control + 2) := by
  simp [alternating, Program.nextInt, Program.indexInt, Word.evalInt, Gate.evalInt,
    Int.add_emod]
  ring

private theorem two_returns (control : ℤ) :
    (alternating.nextInt^[2]) (((0, 0), 2 * control) : Labels) =
      ((0, 0), 2 * control + 2) := by
  change alternating.nextInt (alternating.nextInt (((0, 0), 2 * control) : Labels)) = _
  rw [first_return, second_return]

private theorem even_returns (rounds : ℕ) (control : ℤ) :
    (alternating.nextInt^[2 * rounds]) (((0, 0), 2 * control) : Labels) =
      ((0, 0), 2 * (control + rounds)) := by
  induction rounds generalizing control with
  | zero => simp
  | succ rounds previous =>
      rw [show 2 * (rounds + 1) = 2 + 2 * rounds by omega,
        Function.iterate_add_apply, previous]
      rw [two_returns]
      push_cast
      congr 2
      ring

theorem equal_speed : ∀ index : Fin 2,
    (normalForm (alternating.table index)).leftShift.natAbs = 1 := by
  intro index
  fin_cases index <;> norm_num [alternating, normalForm, Form.prepend]

/-- Actual lifts restore the lower memories and control residue, while moving
the retained upper branch by two. This is not a full-state cycle. -/
theorem native_two_returns (control : ℤ) :
    alternating.advance (alternating.advance (prepare 0 0 (2 * control))) =
      prepare 0 0 (2 * control + 2) := by
  change alternating.advance
    (alternating.advance (Labels.prepare (((0, 0), 2 * control) : Labels))) = _
  rw [Program.advance_prepareInt, first_return, Program.advance_prepareInt, second_return]
  rfl

/-- The nonzero probe profile is encountered after arbitrarily many returns. -/
theorem probe_repeats (rounds : ℕ) :
    (normalForm (alternating.table 0)).leftProfile
      (((alternating.nextInt^[2 * rounds]) (((0, 0), 0) : Labels)).1.1) = 1 := by
  have repeats := even_returns rounds 0
  norm_num at repeats
  rw [repeats]
  norm_num [alternating, normalForm, Form.prepend, Finsupp.single_apply]

/-- The example has read feedback and different signed row displacements. -/
theorem not_uniform : ¬ NativeWords.Program.UniformReadDrift alternating := by
  intro uniform
  rcases uniform.1 with unread | ⟨drift, same⟩
  · have value := congrArg (fun profile : ℤ →₀ ℤ => profile 0) (unread 0)
    norm_num [alternating, normalForm, Form.prepend, Finsupp.single_apply] at value
  · have different := (same 0).trans (same 1).symm
    norm_num [alternating, normalForm, Form.prepend] at different

/-- Stopping is nevertheless trivial: the example has no stopping rows. -/
theorem never_halts (labels : Labels) :
    ¬ (alternating.eval (Labels.prepare labels)).Dom := by
  rw [Program.eval_dom_prepareInt]
  change ¬ (StateTransition.eval
    (Observation.stopped alternating.nextInt alternating.haltInt) labels).Dom
  rw [Observation.stopped_dom_iff]
  simp [Program.haltInt, alternating]

/-- Nonuniform read feedback alone does not force an undecidable domain. -/
theorem halting_primrec :
    PrimrecPred (fun labels : Labels => (alternating.eval (Labels.prepare labels)).Dom) := by
  have constant : PrimrecPred (fun _ : Labels => False) :=
    Primrec.primrecPred (Primrec.const false)
  exact constant.of_eq (fun labels => ⟨False.elim, never_halts labels⟩)

end Monodromy.Research.Oscillation
