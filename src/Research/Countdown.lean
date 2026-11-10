module

public import Research.Drift

/-!
# Native countdown without a finite stopping quotient

The same two geometric operations are repeated at every return: conditional
winding, then a reverse memory shift. Their actual lifts stop after exactly
n+1 returns on the natural input n. These unbounded first stopping times
exclude any finite autonomous observation of the program that preserves its
native stopping signal.

On the complete integer branch presentation, halting is exactly the condition
that the control label is odd or the left memory is nonnegative. This yields
a primitive-recursive stopping predicate beyond the finite-observation method.
-/

@[expose] public section

namespace Monodromy.Research.Countdown

open CoupledContinuation

noncomputable section

def program : Program 2 where
  table := fun _ => [(.zeroLeft, false), (.left, true)]
  stop := fun index => index.val == 1

def initial (input : ℕ) : Memory := prepare (input : ℤ) 0 0

/-- The new finite-transient criterion includes this unbounded countdown. -/
theorem uniform_drift : NativeWords.Program.UniformReadDrift program :=
  NativeWords.Program.commonDrift_uniform program
    (NativeWords.Program.constantTable_common program
      [(.zeroLeft, false), (.left, true)] (fun _ => rfl))

private theorem haltInt_iff (labels : Labels) :
    program.haltInt labels = true ↔ labels.2 % 2 = 1 := by
  change ((Program.indexInt 2 labels).val == 1) = true ↔ _
  rw [beq_iff_eq]
  have casts := Program.indexInt_cast (degree := 2) labels
  norm_num at casts
  constructor
  · intro equal
    simpa only [equal, Nat.cast_one] using casts.symm
  · intro equal
    rw [equal] at casts
    exact_mod_cast casts

private theorem halt_prepare_iff (left right control : ℤ) :
    program.haltSignal (prepare left right control) = 1 ↔ control % 2 = 1 := by
  change program.haltSignal (Labels.prepare (((left, right), control) : Labels)) = 1 ↔ _
  rw [Program.haltSignal_prepareInt]
  by_cases done : program.haltInt (((left, right), control) : Labels) = true
  · rw [ite_eq_left done]
    exact ⟨fun _ => (haltInt_iff _).mp done, fun _ => rfl⟩
  · rw [ite_eq_right done]
    exact ⟨fun impossible => False.elim (zero_ne_one impossible),
      fun odd => False.elim (done ((haltInt_iff _).mpr odd))⟩

/-- The returned action is derived from the existing path-lifting semantics. -/
theorem advance_prepare (left right control : ℤ) :
    program.advance (prepare left right control) =
      prepare (left - 1) right (control + if left = 0 then 1 else 0) := by
  change program.advance (Labels.prepare (((left, right), control) : Labels)) = _
  rw [Program.advance_prepareInt]
  simp [program, Program.nextInt, Word.evalInt, Gate.evalInt, Labels.prepare,
    sub_eq_add_neg]

private theorem halt_zero (left : ℤ) : program.haltSignal (prepare left 0 0) = 0 := by
  change program.haltSignal (Labels.prepare (((left, 0), 0) : Labels)) = 0
  rw [Program.haltSignal_prepareInt]
  norm_num [program, Program.haltInt, Program.indexInt]

private theorem halt_one : program.haltSignal (prepare (-1) 0 1) = 1 := by
  change program.haltSignal (Labels.prepare (((-1, 0), 1) : Labels)) = 1
  rw [Program.haltSignal_prepareInt]
  norm_num [program, Program.haltInt, Program.indexInt]

private theorem before_zero (input rounds : ℕ) (right control : ℤ) : rounds ≤ input →
    (program.advance^[rounds]) (prepare (input : ℤ) right control) =
      prepare ((input : ℤ) - rounds) right control := by
  induction rounds with
  | zero => intro _; simp
  | succ rounds previous =>
      intro bounded
      rw [Function.iterate_succ_apply', previous (by omega), advance_prepare]
      have nonzero : (input : ℤ) - rounds ≠ 0 := by omega
      simp only [nonzero, ite_false, add_zero]
      congr 1
      push_cast
      ring

/-- Every prefix before the zero test keeps the control root unmarked. -/
theorem advance_before_stop (input rounds : ℕ) (bounded : rounds ≤ input) :
    (program.advance^[rounds]) (initial input) =
      prepare ((input : ℤ) - rounds) 0 0 := before_zero input rounds 0 0 bounded

private theorem crosses_zero (input : ℕ) (right control : ℤ) :
    (program.advance^[input + 1]) (prepare (input : ℤ) right control) =
      prepare (-1) right (control + 1) := by
  rw [Function.iterate_succ_apply', before_zero input input right control le_rfl,
    sub_self, advance_prepare]
  norm_num

theorem endpoint (input : ℕ) :
    (program.advance^[input + 1]) (initial input) = prepare (-1) 0 1 := by
  simpa only [initial, zero_add] using crosses_zero input 0 0

/-- The first native stopping return is exactly input+1. -/
theorem first_stop (input : ℕ) :
    program.haltSignal ((program.advance^[input + 1]) (initial input)) = 1 ∧
    ∀ rounds : ℕ, rounds < input + 1 →
      program.haltSignal ((program.advance^[rounds]) (initial input)) = 0 := by
  refine ⟨by rw [endpoint]; exact halt_one, ?_⟩
  intro rounds bounded
  rw [advance_before_stop input rounds (by omega)]
  exact halt_zero _

private theorem halts_iff (state : Memory) : (program.eval state).Dom ↔
    ∃ rounds : ℕ, program.haltSignal ((program.advance^[rounds]) state) = 1 := by
  classical
  have same_step : program.step = Observation.stopped program.advance
      (fun state => decide (program.haltSignal state = 1)) := by
    funext state
    simp [Program.step, Observation.stopped]
  change (StateTransition.eval program.step state).Dom ↔ _
  rw [same_step, Observation.stopped_dom_iff]
  simp only [decide_eq_true_eq]

private theorem stays_negative (left right control : ℤ) (rounds : ℕ) (negative : left < 0) :
    (program.advance^[rounds]) (prepare left right control) =
      prepare (left - rounds) right control := by
  induction rounds with
  | zero => simp
  | succ rounds previous =>
      rw [Function.iterate_succ_apply', previous, advance_prepare]
      have nonzero : left - rounds ≠ 0 := by omega
      simp only [nonzero, ite_false, add_zero]
      congr 1
      push_cast
      ring

/-- The complete stopping domain on every integer branch presentation. -/
theorem halting_domain (left right control : ℤ) :
    (program.eval (prepare left right control)).Dom ↔ control % 2 = 1 ∨ 0 ≤ left := by
  rw [halts_iff]
  constructor
  · rintro ⟨rounds, stopped⟩
    by_cases nonnegative : 0 ≤ left
    · exact Or.inr nonnegative
    · rw [stays_negative left right control rounds (by omega)] at stopped
      exact Or.inl ((halt_prepare_iff _ _ _).mp stopped)
  · rintro (marked | nonnegative)
    · exact ⟨0, (halt_prepare_iff _ _ _).mpr marked⟩
    · by_cases marked : control % 2 = 1
      · exact ⟨0, (halt_prepare_iff _ _ _).mpr marked⟩
      · have even : control % 2 = 0 := by
          have lower := Int.emod_nonneg control (by decide : (2 : ℤ) ≠ 0)
          have upper := Int.emod_lt_of_pos control (by decide : (0 : ℤ) < 2)
          omega
        let input := left.toNat
        have cast : (input : ℤ) = left := Int.toNat_of_nonneg nonnegative
        refine ⟨input + 1, ?_⟩
        rw [← cast, crosses_zero]
        apply (halt_prepare_iff _ _ _).mpr
        omega

theorem halts (input : ℕ) : (program.eval (initial input)).Dom :=
  (halting_domain (input : ℤ) 0 0).mpr (Or.inr (Int.natCast_nonneg input))

/-- The stopping predicate on natural encoded inputs has a constant true decider. -/
theorem halting_primrec : PrimrecPred (fun input : ℕ => (program.eval (initial input)).Dom) := by
  have constant : PrimrecPred (fun _ : ℕ => True) :=
    Primrec.primrecPred (Primrec.const true)
  exact constant.of_eq fun input => ⟨fun _ => halts input, fun _ => trivial⟩

/-- The complete branch-label stopping predicate is primitive recursive. -/
theorem label_halting_primrec :
    PrimrecPred (fun labels : Labels => (program.eval (Labels.prepare labels)).Dom) := by
  have sign : Primrec (fun value : ℤ => decide (0 ≤ value)) := by
    have split := IntegerPrimrec.cases Primrec.id
      (Primrec.const true).to₂ (Primrec.const false).to₂
    exact split.of_eq fun value => by cases value <;> rfl
  have nonnegative : PrimrecPred (fun labels : Labels => 0 ≤ labels.1.1) :=
    sign.primrecPred.comp (Primrec.fst.comp Primrec.fst)
  have marked : PrimrecPred (fun labels : Labels => program.haltInt labels = true) :=
    Primrec.eq.comp (Program.primrec_haltInt program) (Primrec.const true)
  exact (marked.or nonnegative).of_eq fun labels => by
    rw [haltInt_iff]
    exact (halting_domain labels.1.1 labels.1.2 labels.2).symm

/-- Read/write separation is sufficient for decidability, but not necessary. -/
theorem not_separated : ¬ NativeWords.Program.Separated program := by
  intro separated
  obtain ⟨rounds, bounded, stopped⟩ :=
    (NativeWords.Program.separated_halting_bounded_iterates program separated
      (((2, 0), 0) : Labels)).mp (halts 2)
  have choices : rounds = 0 ∨ rounds = 1 := by omega
  rcases choices with rfl | rfl <;>
    norm_num [program, Program.haltInt, Program.indexInt, Program.nextInt,
      Word.evalInt, Gate.evalInt] at stopped

/-- No finite observation of the whole native state space can evolve autonomously
and preserve this program's existing stopping signal. -/
theorem no_finite_closed_observation {F : Type*} [Fintype F]
    (observe : Memory → F) (advance : F → F) (halt : F → Bool)
    (closed : ∀ state, observe (program.advance state) = advance (observe state))
    (stopping : ∀ state, halt (observe state) = true ↔ program.haltSignal state = 1) : False := by
  let input := Fintype.card F
  have transport (rounds : ℕ) : observe ((program.advance^[rounds]) (initial input)) =
      (advance^[rounds]) (observe (initial input)) :=
    (Function.Semiconj.iterate_right closed rounds) (initial input)
  have observed : ∃ rounds, halt ((advance^[rounds]) (observe (initial input))) = true := by
    refine ⟨input + 1, ?_⟩
    rw [← transport]
    exact (stopping _).mpr (first_stop input).1
  obtain ⟨rounds, bounded, finished⟩ :=
    Observation.exists_bounded_visit advance halt (observe (initial input)) observed
  rw [← transport] at finished
  have stops := (stopping _).mp finished
  rw [(first_stop input).2 rounds (by omega)] at stops
  exact zero_ne_one stops

end

end Monodromy.Research.Countdown
