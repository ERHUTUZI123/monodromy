module

public import Research.Affine
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Affine holonomy and integer return bounds

Finite coefficient identities derive a single exponent coordinate from the
original priority table. Integer-lattice restrictions and the original guards
remain part of execution. These are analysis coordinates, not new native state.
-/

@[expose] public section


namespace Monodromy.Research.AffineHolonomy

/-- In one dimension only the constant coefficients can obstruct commutation. -/
theorem commute_iff (a b c d : ℚ) :
    Function.Commute (fun x : ℚ => a * x + b) (fun x : ℚ => c * x + d) ↔
      a * d + b = c * b + d := by
  constructor
  · intro commuting
    simpa only [mul_zero, zero_add] using commuting 0
  · intro coefficients x
    dsimp only
    nlinarith [coefficients]

/-- A nonunit multiplier determines its only possible fixed point. -/
theorem fixed_point_iff (a b x : ℚ) (nonunit : a ≠ 1) :
    a * x + b = x ↔ x = b / (1 - a) := by
  have denominator : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm nonunit)
  rw [eq_div_iff denominator]
  constructor <;> intro fixed <;> nlinarith

/-- A commuting affine family has a common centre exactly when its translation
members are identities. This also includes the empty and all-identity families. -/
theorem common_fixed_point_iff {I : Type*} (slope offset : I → ℚ) :
    (∃ center : ℚ, ∀ index, slope index * center + offset index = center) ↔
      (∀ first second, Function.Commute
        (fun x : ℚ => slope first * x + offset first)
        (fun x : ℚ => slope second * x + offset second)) ∧
      (∀ index, slope index = 1 → offset index = 0) := by
  classical
  constructor
  · rintro ⟨center, fixed⟩
    have offsets (index : I) : offset index = (1 - slope index) * center := by
      nlinarith [fixed index]
    constructor
    · intro first second
      apply (commute_iff _ _ _ _).mpr
      rw [offsets first, offsets second]
      ring
    · intro index unit
      rw [offsets index, unit]
      ring
  · rintro ⟨commuting, translations⟩
    by_cases moving : ∃ index, slope index ≠ 1
    · obtain ⟨chosen, nonunit⟩ := moving
      refine ⟨offset chosen / (1 - slope chosen), ?_⟩
      intro index
      have coefficients := (commute_iff _ _ _ _).mp (commuting chosen index)
      have denominator : 1 - slope chosen ≠ 0 := sub_ne_zero.mpr (Ne.symm nonunit)
      field_simp [denominator]
      nlinarith [coefficients]
    · refine ⟨0, ?_⟩
      intro index
      have unit : slope index = 1 := by
        by_contra different
        exact moving ⟨index, different⟩
      simp only [mul_zero, zero_add, translations index unit]

/-- The formal commutator f ∘ g ∘ f⁻¹ ∘ g⁻¹ is a translation. -/
theorem commutator_translation (a b c d : ℚ) (first_ne : a ≠ 0) (second_ne : c ≠ 0)
    (x : ℚ) :
    a * (c * (((x - d) / c - b) / a) + d) + b =
      x + ((a - 1) * d - (c - 1) * b) := by
  field_simp [first_ne, second_ne]
  ring

/-- A failure of commutation is precisely a nonzero formal commutator displacement. -/
theorem commutator_nonzero_iff (a b c d : ℚ) :
    (a - 1) * d - (c - 1) * b ≠ 0 ↔
      ¬ Function.Commute (fun x : ℚ => a * x + b) (fun x : ℚ => c * x + d) := by
  rw [commute_iff]
  constructor <;> intro nonzero equal <;> apply nonzero <;> nlinarith

end Monodromy.Research.AffineHolonomy



namespace Monodromy.Research.PowerSampling

/-- Multiplication on the finite residue set used by the guard. -/
def turn (base modulus : ℕ) (positive : 0 < modulus) (state : Fin modulus) : Fin modulus :=
  ⟨(base * state.val) % modulus, Nat.mod_lt _ positive⟩

def initial (modulus : ℕ) (positive : 0 < modulus) : Fin modulus :=
  ⟨1 % modulus, Nat.mod_lt _ positive⟩

/-- Bounded finite search, independent of any sampled input. -/
def lasso (base modulus : ℕ) (positive : 0 < modulus) : ℕ × ℕ :=
  FiniteDrift.orbitLasso (turn base modulus positive) (initial modulus positive)

private theorem residue_iterate (base modulus : ℕ) (positive : 0 < modulus) (time : ℕ) :
    (((turn base modulus positive)^[time]) (initial modulus positive)).val =
      base ^ time % modulus := by
  induction time with
  | zero => simp [initial]
  | succ time previous =>
    rw [Function.iterate_succ_apply']
    change (base * (((turn base modulus positive)^[time]) (initial modulus positive)).val) % modulus = _
    rw [previous, Nat.pow_succ]
    simp only [Nat.mul_mod, Nat.mod_mod]
    rw [Nat.mul_comm]

theorem lasso_period_pos (base modulus : ℕ) (positive : 0 < modulus) :
    0 < (lasso base modulus positive).2 :=
  (FiniteDrift.orbitLasso_spec (turn base modulus positive) (initial modulus positive)).2.1

/-- The computed residue lasso gives eventual periodicity of powers. -/
theorem residue_periodic (base modulus : ℕ) (positive : 0 < modulus) (time : ℕ)
    (beyond : (lasso base modulus positive).1 ≤ time) :
    base ^ time % modulus = base ^ (time + (lasso base modulus positive).2) % modulus := by
  let start := (lasso base modulus positive).1
  let period := (lasso base modulus positive).2
  have repeated :=
    (FiniteDrift.orbitLasso_spec (turn base modulus positive) (initial modulus positive)).2.2.2
  change ((turn base modulus positive)^[start + period]) (initial modulus positive) =
    ((turn base modulus positive)^[start]) (initial modulus positive) at repeated
  have shifted := congrArg (fun state => ((turn base modulus positive)^[time - start]) state) repeated
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at shifted
  have first : time - start + (start + period) = time + period := by omega
  have second : time - start + start = time := by omega
  rw [first, second] at shifted
  have values := congrArg Fin.val shifted
  rw [residue_iterate, residue_iterate] at values
  exact values.symm

end Monodromy.Research.PowerSampling

namespace Monodromy.Research.Symbolic

/-- A period computed by finite residue multiplication. -/
def Guard.powerPeriod (term : Guard) (base : ℕ) : ℕ :=
  (PowerSampling.lasso base term.tailPeriod term.tailPeriod_pos).2

/-- Above this exponent the power is beyond the guard's finite exceptional region. -/
def Guard.powerThreshold (term : Guard) (base : ℕ) : ℕ :=
  max (PowerSampling.lasso base term.tailPeriod term.tailPeriod_pos).1 term.tailBound

theorem Guard.powerPeriod_pos (term : Guard) (base : ℕ) : 0 < term.powerPeriod base :=
  PowerSampling.lasso_period_pos base term.tailPeriod term.tailPeriod_pos

/-- Integer-power sampling of any existing guard is effectively ultimately periodic. -/
theorem Guard.power_periodic (term : Guard) (base : ℕ) (expanding : 2 ≤ base) (time : ℕ)
    (beyond : term.powerThreshold base ≤ time) :
    term.eval ((base : ℤ) ^ time) =
      term.eval ((base : ℤ) ^ (time + term.powerPeriod base)) := by
  have entry : (PowerSampling.lasso base term.tailPeriod term.tailPeriod_pos).1 ≤ time :=
    (Nat.le_max_left _ _).trans beyond
  have bound : term.tailBound ≤ time := (Nat.le_max_right _ _).trans beyond
  have growth (count : ℕ) : count < base ^ count := Nat.lt_pow_self (by omega)
  have right : (term.tailBound : ℤ) < (base : ℤ) ^ time := by
    exact_mod_cast lt_of_le_of_lt bound (growth time)
  have next : (term.tailBound : ℤ) < (base : ℤ) ^ (time + term.powerPeriod base) := by
    exact_mod_cast lt_of_le_of_lt (show term.tailBound ≤ time + term.powerPeriod base by omega)
      (growth (time + term.powerPeriod base))
  have residue := PowerSampling.residue_periodic base term.tailPeriod term.tailPeriod_pos time entry
  have integerResidue := (Int.natCast_modEq_iff
    (a := base ^ time) (b := base ^ (time + term.powerPeriod base)) (n := term.tailPeriod)).mpr residue
  have divisible : (term.tailPeriod : ℤ) ∣
      (base : ℤ) ^ time - (base : ℤ) ^ (time + term.powerPeriod base) := by
    simpa only [Nat.cast_pow] using integerResidue.symm.dvd
  exact term.tail_periodic _ _ (Or.inl ⟨right, next⟩) divisible

end Monodromy.Research.Symbolic


namespace Monodromy.Research.RationalLattice

/-- Integrality forces the full reduced denominator power into the fixed coefficient. -/
theorem denominator_pow_dvd (a b u v d x : ℤ) (n : ℕ) (coprime : IsCoprime a b)
    (identity : d * b ^ n * x = u * a ^ n + v * b ^ n) : b ^ n ∣ u := by
  have left : b ^ n ∣ d * b ^ n * x := ⟨d * x, by ring⟩
  have center : b ^ n ∣ v * b ^ n := ⟨v, by ring⟩
  have isolated : b ^ n ∣ u * a ^ n := by
    simpa only [identity, add_sub_cancel_right] using dvd_sub left center
  exact coprime.symm.pow.dvd_of_dvd_mul_right isolated

/-- A genuine denominator gives a computable finite exponent interval off the fixed orbit. -/
theorem exponent_bound (a b u v d x : ℤ) (n : ℕ) (coprime : IsCoprime a b)
    (nonunit : 2 ≤ b.natAbs) (nonzero : u ≠ 0)
    (identity : d * b ^ n * x = u * a ^ n + v * b ^ n) :
    b.natAbs ^ n ≤ u.natAbs ∧ n ≤ u.natAbs := by
  have bound := Int.natAbs_le_of_dvd_ne_zero
    (denominator_pow_dvd a b u v d x n coprime identity) nonzero
  rw [Int.natAbs_pow] at bound
  exact ⟨bound, (Nat.lt_pow_self (lt_of_lt_of_le (by decide : 1 < 2) nonunit)).le.trans bound⟩


/-- A fixed, explicitly computed radius from the canonical rational coefficients. -/
def radius (center coefficient : ℚ) : ℕ :=
  (coefficient.num * (center.den : ℤ)).natAbs

private theorem rational_nat_bound (a b : ℤ) (coprime : IsCoprime a b)
    (nonunit : 2 ≤ b.natAbs) (center coefficient : ℚ) (moving : coefficient ≠ 0)
    (n : ℕ) (integral : ∃ x : ℤ,
      center + coefficient * ((a : ℚ) / (b : ℚ)) ^ n = x) :
    n ≤ radius center coefficient := by
  obtain ⟨x, equation⟩ := integral
  have b_nonzero : b ≠ 0 := by
    intro zero
    simp [zero] at nonunit
  have b_rat : (b : ℚ) ≠ 0 := by exact_mod_cast b_nonzero
  have center_den : (center.den : ℚ) ≠ 0 := by exact_mod_cast center.den_ne_zero
  have coefficient_den : (coefficient.den : ℚ) ≠ 0 := by exact_mod_cast coefficient.den_ne_zero
  have fractions : (center.num : ℚ) / center.den +
      (coefficient.num : ℚ) / coefficient.den * ((a : ℚ) / (b : ℚ)) ^ n = x := by
    simpa only [Rat.num_div_den] using equation
  rw [div_pow] at fractions
  field_simp at fractions
  have cleared : (coefficient.den : ℤ) * center.den * b ^ n * x =
      coefficient.num * (center.den : ℤ) * a ^ n + center.num * (coefficient.den : ℤ) * b ^ n := by
    apply Rat.intCast_injective
    push_cast
    linear_combination -fractions
  have numerator : coefficient.num * (center.den : ℤ) ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr moving) (by exact_mod_cast center.den_ne_zero)
  exact (exponent_bound a b (coefficient.num * center.den)
    (center.num * coefficient.den) ((coefficient.den : ℤ) * center.den) x n
    coprime nonunit numerator cleared).2

/-- A reduced rational multiplier with nonunit numerator and denominator has only finitely
many integer points on any nonfixed rational orbit, in both exponent directions. -/
theorem integral_zpow_bound (a b : ℤ) (coprime : IsCoprime a b)
    (a_nonunit : 2 ≤ a.natAbs) (b_nonunit : 2 ≤ b.natAbs)
    (center coefficient : ℚ) (moving : coefficient ≠ 0) (power : ℤ)
    (integral : ∃ x : ℤ, center + coefficient * ((a : ℚ) / (b : ℚ)) ^ power = x) :
    power.natAbs ≤ radius center coefficient := by
  cases power with
  | ofNat n =>
    apply rational_nat_bound a b coprime b_nonunit center coefficient moving n
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using integral
  | negSucc n =>
    apply rational_nat_bound b a coprime.symm a_nonunit center coefficient moving (n + 1)
    simpa only [zpow_negSucc, ← inv_pow, inv_div] using integral

end Monodromy.Research.RationalLattice



namespace Monodromy.Research.PrimeBudget

/-- Weighted prime exponents in the finite multiplicative support. -/
def budget (primes : Finset ℕ) (weight : ℕ → ℕ) (value : ℕ) : ℕ :=
  ∑ prime ∈ primes, weight prime * value.factorization prime

/-- A computable common multiple of every integer with the same positive budget
and the same prime factors outside the finite support. -/
def bound (primes : Finset ℕ) (weight : ℕ → ℕ) (initial : ℕ) : ℕ :=
  initial * (primes.prod id) ^ budget primes weight initial

/-- Finiteness is derived from prime exponents; it is not an assumption on the path. -/
theorem dvd_bound (primes : Finset ℕ) (prime : ∀ p ∈ primes, Nat.Prime p)
    (weight : ℕ → ℕ) (positive : ∀ p ∈ primes, 0 < weight p)
    (initial value : ℕ) (initial_nonzero : initial ≠ 0) (value_nonzero : value ≠ 0)
    (conserved : budget primes weight value = budget primes weight initial)
    (outside : ∀ p ∉ primes, value.factorization p = initial.factorization p) :
    value ∣ bound primes weight initial := by
  have product_nonzero : primes.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p present => (prime p present).ne_zero
  have bound_nonzero : bound primes weight initial ≠ 0 :=
    mul_ne_zero initial_nonzero (pow_ne_zero _ product_nonzero)
  apply (Nat.factorization_le_iff_dvd value_nonzero bound_nonzero).mp
  intro p
  by_cases present : p ∈ primes
  · have term_bound : weight p * value.factorization p ≤ budget primes weight value :=
      Finset.single_le_sum (fun q _ => Nat.zero_le (weight q * value.factorization q)) present
    have exponent_bound : value.factorization p ≤ budget primes weight initial := by
      have scaled : value.factorization p ≤ weight p * value.factorization p :=
        Nat.le_mul_of_pos_left _ (positive p present)
      rw [conserved] at term_bound
      exact scaled.trans term_bound
    have divides_product : p ∣ primes.prod id := Finset.dvd_prod_of_mem id present
    have divides_power : p ^ budget primes weight initial ∣ bound primes weight initial :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd divides_product _) initial
    exact exponent_bound.trans (((prime p present).pow_dvd_iff_le_factorization bound_nonzero).mp divides_power)
  · have initial_bound : initial.factorization ≤ (bound primes weight initial).factorization :=
      (Nat.factorization_le_iff_dvd initial_nonzero bound_nonzero).mpr ⟨_, rfl⟩
    rw [outside p present]
    exact initial_bound p

/-- The divisor certificate gives an explicit numerical search bound. -/
theorem le_bound (primes : Finset ℕ) (prime : ∀ p ∈ primes, Nat.Prime p)
    (weight : ℕ → ℕ) (positive : ∀ p ∈ primes, 0 < weight p)
    (initial value : ℕ) (initial_nonzero : initial ≠ 0) (value_nonzero : value ≠ 0)
    (conserved : budget primes weight value = budget primes weight initial)
    (outside : ∀ p ∉ primes, value.factorization p = initial.factorization p) :
    value ≤ bound primes weight initial := by
  have product_nonzero : primes.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p present => (prime p present).ne_zero
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero initial_nonzero (pow_ne_zero _ product_nonzero)))
  exact dvd_bound primes prime weight positive initial value initial_nonzero value_nonzero conserved outside

/-- A nonzero rational multiplier presented by a supported, balanced fraction.
Reduction is unnecessary: exact execution cancels any common factors. -/
structure Balanced (primes : Finset ℕ) (weight : ℕ → ℕ) (numerator denominator : ℕ) : Prop where
  numerator_nonzero : numerator ≠ 0
  denominator_nonzero : denominator ≠ 0
  numerator_supported : numerator.primeFactors ⊆ primes
  denominator_supported : denominator.primeFactors ⊆ primes
  conserved : budget primes weight numerator = budget primes weight denominator

private theorem budget_mul (primes : Finset ℕ) (weight : ℕ → ℕ)
    (a b : ℕ) (a_nonzero : a ≠ 0) (b_nonzero : b ≠ 0) :
    budget primes weight (a * b) = budget primes weight a + budget primes weight b := by
  simp [budget, Nat.factorization_mul a_nonzero b_nonzero, Nat.mul_add, Finset.sum_add_distrib]

private theorem supported_zero (primes : Finset ℕ) (value p : ℕ)
    (supported : value.primeFactors ⊆ primes) (outside : p ∉ primes) :
    value.factorization p = 0 := by
  apply Finsupp.notMem_support_iff.mp
  intro present
  exact outside (supported (by simpa only [Nat.support_factorization] using present))

/-- A genuine exact fractional update preserves the resource invariant. -/
private theorem balanced_step (primes : Finset ℕ) (weight : ℕ → ℕ)
    (numerator denominator source target : ℕ)
    (balanced : Balanced primes weight numerator denominator) (source_nonzero : source ≠ 0)
    (execution : denominator * target = numerator * source) :
    target ≠ 0 ∧ budget primes weight target = budget primes weight source ∧
      ∀ p ∉ primes, target.factorization p = source.factorization p := by
  have target_nonzero : target ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at execution
    exact (mul_ne_zero balanced.numerator_nonzero source_nonzero) execution.symm
  refine ⟨target_nonzero, ?_, ?_⟩
  · have costs : budget primes weight denominator + budget primes weight target =
        budget primes weight numerator + budget primes weight source := by
      rw [← budget_mul primes weight denominator target balanced.denominator_nonzero target_nonzero,
        ← budget_mul primes weight numerator source balanced.numerator_nonzero source_nonzero, execution]
    rw [balanced.conserved] at costs
    exact Nat.add_left_cancel costs
  · intro p outside
    have factors := congrArg (fun value : ℕ => value.factorization p) execution
    simp only [Nat.factorization_mul balanced.denominator_nonzero target_nonzero,
      Nat.factorization_mul balanced.numerator_nonzero source_nonzero, Finsupp.add_apply,
      supported_zero primes denominator p balanced.denominator_supported outside,
      supported_zero primes numerator p balanced.numerator_supported outside, zero_add] at factors
    exact factors

/-- Legality means exact multiplication by a balanced fraction, with either sign. -/
def ExactStep (primes : Finset ℕ) (weight : ℕ → ℕ) (source target : ℤ) : Prop :=
  ∃ numerator denominator : ℤ,
    Balanced primes weight numerator.natAbs denominator.natAbs ∧
      denominator * target = numerator * source


/-- Exact signed multiplication preserves zero, the weighted prime budget,
and every exponent outside the finite multiplicative support. -/
theorem ExactStep.invariants {primes : Finset ℕ} {weight : ℕ → ℕ} {source target : ℤ}
    (step : ExactStep primes weight source target) :
    (target = 0 ↔ source = 0) ∧
      budget primes weight target.natAbs = budget primes weight source.natAbs ∧
      ∀ p ∉ primes, target.natAbs.factorization p = source.natAbs.factorization p := by
  obtain ⟨numerator, denominator, balanced, execution⟩ := step
  have numerator_nonzero : numerator ≠ 0 := Int.natAbs_ne_zero.mp balanced.numerator_nonzero
  have denominator_nonzero : denominator ≠ 0 := Int.natAbs_ne_zero.mp balanced.denominator_nonzero
  have zero_iff : target = 0 ↔ source = 0 := by
    constructor
    · intro zero
      rw [zero, mul_zero] at execution
      exact (mul_eq_zero.mp execution.symm).resolve_left numerator_nonzero
    · intro zero
      rw [zero, mul_zero] at execution
      exact (mul_eq_zero.mp execution).resolve_left denominator_nonzero
  by_cases zero : source = 0
  · subst source
    have target_zero : target = 0 := zero_iff.mpr rfl
    subst target
    exact ⟨Iff.rfl, rfl, fun _ _ => rfl⟩
  · have absolute : denominator.natAbs * target.natAbs = numerator.natAbs * source.natAbs := by
      simpa only [Int.natAbs_mul] using congrArg Int.natAbs execution
    have invariant := balanced_step primes weight numerator.natAbs denominator.natAbs
      source.natAbs target.natAbs balanced (Int.natAbs_ne_zero.mpr zero) absolute
    exact ⟨zero_iff, invariant.2.1, invariant.2.2⟩


/-- Every finite legal multiplication path has an input-computable absolute bound.
The finite candidate interval follows from conservation, not from an assumed finite orbit. -/
theorem integer_sequence_bound (primes : Finset ℕ) (prime : ∀ p ∈ primes, Nat.Prime p)
    (weight : ℕ → ℕ) (positive : ∀ p ∈ primes, 0 < weight p)
    (state : ℕ → ℤ) (initial_nonzero : state 0 ≠ 0) (count : ℕ)
    (legal : ∀ time < count, ExactStep primes weight (state time) (state (time + 1))) :
    (state count).natAbs ≤ bound primes weight (state 0).natAbs := by
  have invariant (time : ℕ) (before : time ≤ count) :
      (state time).natAbs ≠ 0 ∧
      budget primes weight (state time).natAbs = budget primes weight (state 0).natAbs ∧
      ∀ p ∉ primes, (state time).natAbs.factorization p = (state 0).natAbs.factorization p := by
    induction time with
    | zero => exact ⟨Int.natAbs_ne_zero.mpr initial_nonzero, rfl, fun _ _ => rfl⟩
    | succ time previous =>
      obtain ⟨old_nonzero, old_budget, old_outside⟩ := previous (by omega)
      obtain ⟨numerator, denominator, balanced, execution⟩ := legal time (by omega)
      have absolute : denominator.natAbs * (state (time + 1)).natAbs =
          numerator.natAbs * (state time).natAbs := by
        simpa only [Int.natAbs_mul] using congrArg Int.natAbs execution
      obtain ⟨new_nonzero, new_budget, new_outside⟩ :=
        balanced_step primes weight numerator.natAbs denominator.natAbs
          (state time).natAbs (state (time + 1)).natAbs balanced old_nonzero absolute
      exact ⟨new_nonzero, new_budget.trans old_budget,
        fun p outside => (new_outside p outside).trans (old_outside p outside)⟩
  obtain ⟨nonzero, conserved, outside⟩ := invariant count le_rfl
  exact le_bound primes prime weight positive (state 0).natAbs (state count).natAbs
    (Int.natAbs_ne_zero.mpr initial_nonzero) nonzero conserved outside

private theorem prime_fraction_balanced (primes : Finset ℕ) (numerator denominator : ℕ)
    (numerator_prime : Nat.Prime numerator) (denominator_prime : Nat.Prime denominator)
    (numerator_present : numerator ∈ primes) (denominator_present : denominator ∈ primes) :
    Balanced primes (fun _ => 1) numerator denominator := by
  refine ⟨numerator_prime.ne_zero, denominator_prime.ne_zero, ?_, ?_, ?_⟩
  · simpa only [numerator_prime.primeFactors, Finset.singleton_subset_iff] using numerator_present
  · simpa only [denominator_prime.primeFactors, Finset.singleton_subset_iff] using denominator_present
  · simp [budget, numerator_prime.factorization, denominator_prime.factorization,
      Finsupp.single_apply, numerator_present, denominator_present]

/-- Joint use of the two independent prime exchanges and their inverses.
They share one three-prime invariant; no separate cyclic bounds are used. -/
theorem two_generator_bound (state : ℕ → ℤ) (initial_nonzero : state 0 ≠ 0) (count : ℕ)
    (legal : ∀ time < count,
      3 * state (time + 1) = 2 * state time ∨
      3 * state (time + 1) = 5 * state time ∨
      2 * state (time + 1) = 3 * state time ∨
      5 * state (time + 1) = 3 * state time) :
    (state count).natAbs ≤ (state 0).natAbs * 30 ^
      ((state 0).natAbs.factorization 2 + (state 0).natAbs.factorization 3 +
        (state 0).natAbs.factorization 5) := by
  suffices (state count).natAbs ≤ bound {2, 3, 5} (fun _ => 1) (state 0).natAbs by
    simpa [bound, budget, add_assoc] using this
  apply integer_sequence_bound {2, 3, 5} (by decide) (fun _ => 1) (by decide)
    state initial_nonzero count
  intro time before
  rcases legal time before with first | second | third | fourth
  · exact ⟨2, 3, prime_fraction_balanced _ _ _ (by decide) (by decide) (by decide) (by decide), first⟩
  · exact ⟨5, 3, prime_fraction_balanced _ _ _ (by decide) (by decide) (by decide) (by decide), second⟩
  · exact ⟨3, 2, prime_fraction_balanced _ _ _ (by decide) (by decide) (by decide) (by decide), third⟩
  · exact ⟨3, 5, prime_fraction_balanced _ _ _ (by decide) (by decide) (by decide) (by decide), fourth⟩

/-- Failed candidate: unit weights conserve the exponent sum, not a product
whose factors use their original, unequal prime bases. -/
theorem unequal_bases_counterexample :
    ExactStep {2, 3, 5} (fun _ => 1) 3 5 ∧
    budget {2, 3, 5} (fun _ => 1) 3 = budget {2, 3, 5} (fun _ => 1) 5 ∧
      3 * (∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ ((1 - 1) * (3 : ℕ).factorization p)) < 5 := by
  refine ⟨⟨5, 3, prime_fraction_balanced _ _ _ (by decide) (by decide) (by decide) (by decide), by decide⟩, ?_⟩
  have three : Nat.Prime 3 := by decide
  have five : Nat.Prime 5 := by decide
  norm_num [budget, three.factorization, five.factorization, Finsupp.single_apply]

end Monodromy.Research.PrimeBudget



namespace Monodromy.Research.PowerPresentation

open Symbolic AffineDecision
variable {Q : Type*}

/-- Finite chart data and one integer exponent for every occurrence in the given rows. -/
structure Certificate (table : Q → List (Entry Q)) where
  terminal : Q → Bool
  terminal_empty : ∀ root, terminal root = true → table root = []
  ratio : ℚ
  ratio_ne : ratio ≠ 0
  scale : Q → ℚ
  scale_ne : ∀ root, scale root ≠ 0
  center : Q → ℚ
  jump : ∀ root, Fin (table root).length → ℤ
  linear : ∀ root index, terminal ((table root).get index).target = false →
    ((table root).get index).update.slope ≠ 0 →
    (((table root).get index).update.slope : ℚ) * scale root =
      (((table root).get index).update.denominator : ℚ) *
        scale ((table root).get index).target * ratio ^ jump root index
  constant : ∀ root index, terminal ((table root).get index).target = false →
    ((table root).get index).update.slope ≠ 0 →
    (((table root).get index).update.slope : ℚ) * center root +
      (((table root).get index).update.offset : ℚ) =
        (((table root).get index).update.denominator : ℚ) * center ((table root).get index).target

variable {table : Q → List (Entry Q)}

def coordinate (certificate : Certificate table) (seed : ℚ) (exponent : ℤ) (root : Q) : ℚ :=
  certificate.scale root * (seed * certificate.ratio ^ exponent) + certificate.center root

def initialSeed (certificate : Certificate table) (input : ℤ) (root : Q) : ℚ :=
  ((input : ℚ) - certificate.center root) / certificate.scale root

theorem initial_coordinate (certificate : Certificate table) (input : ℤ) (root : Q) :
    coordinate certificate (initialSeed certificate input root) 0 root = input := by
  simp only [coordinate, initialSeed, zpow_zero, mul_one]
  rw [mul_div_cancel₀ _ (certificate.scale_ne root)]
  ring

/-- The coefficient certificate implies transport for every rational chart parameter. -/
theorem transport (certificate : Certificate table) (seed : ℚ) (exponent : ℤ)
    (root : Q) (index : Fin (table root).length)
    (live : certificate.terminal ((table root).get index).target = false)
    (nonzero_slope : ((table root).get index).update.slope ≠ 0) :
    (((table root).get index).update.denominator : ℚ) *
        coordinate certificate seed (exponent + certificate.jump root index) ((table root).get index).target =
      (((table root).get index).update.slope : ℚ) * coordinate certificate seed exponent root +
        (((table root).get index).update.offset : ℚ) := by
  simp only [coordinate, zpow_add₀ certificate.ratio_ne]
  rw [mul_add]
  calc
    _ = ((((table root).get index).update.denominator : ℚ) * certificate.scale ((table root).get index).target *
        certificate.ratio ^ certificate.jump root index) * (seed * certificate.ratio ^ exponent) +
        (((table root).get index).update.denominator : ℚ) * certificate.center ((table root).get index).target := by ring
    _ = ((((table root).get index).update.slope : ℚ) * certificate.scale root) *
        (seed * certificate.ratio ^ exponent) +
        ((((table root).get index).update.slope : ℚ) * certificate.center root +
          (((table root).get index).update.offset : ℚ)) := by
      rw [← certificate.linear root index live nonzero_slope, ← certificate.constant root index live nonzero_slope]
    _ = _ := by ring

theorem transport_integer (certificate : Certificate table) (seed : ℚ) (exponent : ℤ)
    (root : Q) (index : Fin (table root).length) (input : ℤ)
    (represented : coordinate certificate seed exponent root = input)
    (exact : ((table root).get index).update.exact.eval input = true)
    (live : certificate.terminal ((table root).get index).target = false)
    (nonzero_slope : ((table root).get index).update.slope ≠ 0) :
    coordinate certificate seed (exponent + certificate.jump root index) ((table root).get index).target =
      ((table root).get index).update.eval input := by
  have old := ((table root).get index).update.eval_mul input exact
  have cast_old : (((table root).get index).update.denominator : ℚ) *
      (((table root).get index).update.eval input : ℚ) =
        (((table root).get index).update.slope : ℚ) * input +
          (((table root).get index).update.offset : ℚ) := by
    exact_mod_cast (by simpa only [Affine.numerator, mul_comm] using old)
  have new := transport certificate seed exponent root index live nonzero_slope
  rw [represented] at new
  have nonzero : (((table root).get index).update.denominator : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt ((table root).get index).update.positive
  exact mul_left_cancel₀ nonzero (new.trans cast_old.symm)


variable [Fintype Q]

/-- The seed introduced by each constant live return is computed from its original integer update. -/
def resetSeeds (certificate : Certificate table) : Finset ℚ :=
  Finset.univ.biUnion fun root : Q =>
    (((Finset.univ : Finset (Fin (table root).length)).filter fun index =>
      ((table root).get index).update.slope = 0 ∧
        certificate.terminal ((table root).get index).target = false).image fun index =>
          initialSeed certificate (((table root).get index).update.eval 0) ((table root).get index).target)

/-- An input seed together with the fixed finite collection of reset seeds. -/
def seedSet (certificate : Certificate table) (input : ℤ) (root : Q) : Finset ℚ :=
  insert (initialSeed certificate input root) (resetSeeds certificate)

/-- A live state lies on the power orbit of one of these finitely many seeds. -/
def Represented (certificate : Certificate table) (seeds : Finset ℚ) (state : ℤ × Q) : Prop :=
  ∃ seed ∈ seeds, ∃ exponent : ℤ, coordinate certificate seed exponent state.2 = state.1

theorem initial_represented (certificate : Certificate table) (input : ℤ) (root : Q) :
    Represented certificate (seedSet certificate input root) (input, root) :=
  ⟨initialSeed certificate input root, Finset.mem_insert_self _ _, 0,
    initial_coordinate certificate input root⟩

private theorem reset_mem (certificate : Certificate table) (root : Q)
    (index : Fin (table root).length)
    (zero : ((table root).get index).update.slope = 0)
    (live : certificate.terminal ((table root).get index).target = false) :
    initialSeed certificate (((table root).get index).update.eval 0) ((table root).get index).target ∈
      resetSeeds certificate := by
  apply Finset.mem_biUnion.mpr
  refine ⟨root, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  exact ⟨index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero, live⟩, rfl⟩

/-- Each original selected transition either reaches a terminal or preserves the finite-seed invariant.
Zero-slope live updates restart at their actual constant output, without changing the machine. -/
theorem step_represented (certificate : Certificate table) (escape : Q)
    (escape_terminal : certificate.terminal escape = true) (seeds : Finset ℚ)
    (resets : resetSeeds certificate ⊆ seeds) (state : ℤ × Q)
    (represented : certificate.terminal state.2 = true ∨ Represented certificate seeds state) :
    certificate.terminal (step table escape state).2 = true ∨
      Represented certificate seeds (step table escape state) := by
  rcases state with ⟨input, root⟩
  rcases represented with terminal | ⟨seed, present, exponent, image⟩
  · have empty := certificate.terminal_empty root terminal
    simp only [step, selected, empty, List.find?_nil]
    exact Or.inl escape_terminal
  · cases chosen : selected table (input, root) with
    | none =>
      simp only [step, chosen]
      exact Or.inl escape_terminal
    | some entry =>
      simp only [step, chosen]
      by_cases terminal : certificate.terminal entry.target = true
      · exact Or.inl terminal
      · right
        have live : certificate.terminal entry.target = false := Bool.eq_false_iff.mpr terminal
        obtain ⟨index, same⟩ := List.mem_iff_get.mp (List.mem_of_find?_eq_some chosen)
        cases same
        by_cases zero : ((table root).get index).update.slope = 0
        · refine ⟨initialSeed certificate (((table root).get index).update.eval 0)
            ((table root).get index).target, resets (reset_mem certificate root index zero live), 0, ?_⟩
          rw [initial_coordinate]
          simp only [Affine.eval, Affine.numerator, zero, zero_mul, zero_add]
        · have enabled := List.find?_some chosen
          have exact : ((table root).get index).update.exact.eval input = true :=
            (Bool.and_eq_true_iff.mp enabled).2
          exact ⟨seed, present, exponent + certificate.jump root index,
            transport_integer certificate seed exponent root index input image exact live zero⟩

/-- The finite-seed power structure is derived for every actual iterate, not assumed of a path. -/
theorem iterate_represented (certificate : Certificate table) (escape : Q)
    (escape_terminal : certificate.terminal escape = true) (input : ℤ) (root : Q) (time : ℕ) :
    certificate.terminal (((step table escape)^[time]) (input, root)).2 = true ∨
      Represented certificate (seedSet certificate input root) (((step table escape)^[time]) (input, root)) := by
  induction time with
  | zero => exact Or.inr (initial_represented certificate input root)
  | succ time previous =>
    simpa only [Function.iterate_succ_apply'] using step_represented certificate escape escape_terminal
      (seedSet certificate input root) (fun seed present => Finset.mem_insert_of_mem present) _ previous

end Monodromy.Research.PowerPresentation


namespace Monodromy.Research.RationalLattice
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A computed finite superset of the integer points in finitely many mixed-ratio chart orbits. -/
def samples (ratio : ℚ) (scale center : Q → ℚ) (seeds : Finset ℚ) : Finset (ℤ × Q) :=
  seeds.biUnion fun seed => Finset.univ.biUnion fun root : Q =>
    let bound := radius (center root) (scale root * seed)
    (Finset.Icc (-(bound : ℤ)) (bound : ℤ)).image fun exponent =>
      ((center root + (scale root * seed) * ratio ^ exponent).num, root)

/-- The finite set is derived from integrality, including the fixed-orbit case. -/
theorem integral_mem_samples (ratio : ℚ) (scale center : Q → ℚ) (seeds : Finset ℚ)
    (numerator : 2 ≤ ratio.num.natAbs) (denominator : 2 ≤ ratio.den)
    (seed : ℚ) (member : seed ∈ seeds) (root : Q) (exponent input : ℤ)
    (integral : center root + (scale root * seed) * ratio ^ exponent = input) :
    (input, root) ∈ samples ratio scale center seeds := by
  apply Finset.mem_biUnion.mpr
  refine ⟨seed, member, Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _, ?_⟩⟩
  by_cases stationary : scale root * seed = 0
  · apply Finset.mem_image.mpr
    refine ⟨0, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      constructor <;> omega
    · have zero : center root + (scale root * seed) * ratio ^ (0 : ℤ) = input := by
        simpa only [stationary, zero_mul, add_zero] using integral
      rw [zero]
      simp
  · have bound := integral_zpow_bound ratio.num (ratio.den : ℤ) ratio.isCoprime_num_den numerator
      (by simpa only [Int.natAbs_natCast] using denominator) (center root) (scale root * seed)
      stationary exponent ⟨input, by simpa only [Int.cast_natCast, Rat.num_div_den] using integral⟩
    apply Finset.mem_image.mpr
    refine ⟨exponent, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      have upper := Int.le_natAbs (a := exponent)
      have lower := Int.le_natAbs (a := -exponent)
      rw [Int.natAbs_neg] at lower
      have cast_bound : (exponent.natAbs : ℤ) ≤ (radius (center root) (scale root * seed) : ℤ) := by
        exact_mod_cast bound
      constructor <;> omega
    · rw [integral]
      simp

end Monodromy.Research.RationalLattice
namespace Monodromy.Research.PowerPresentation
open Symbolic AffineDecision
variable {Q : Type*} [Fintype Q] [DecidableEq Q] {table : Q → List (Entry Q)}

/-- All possible live integer chart points, derived from the input and finite reset seeds. -/
def latticeCore (certificate : Certificate table) (input : ℤ) (root : Q) : Finset (ℤ × Q) :=
  RationalLattice.samples certificate.ratio certificate.scale certificate.center (seedSet certificate input root)

private theorem represented_mem_core (certificate : Certificate table)
    (numerator : 2 ≤ certificate.ratio.num.natAbs) (denominator : 2 ≤ certificate.ratio.den)
    (input : ℤ) (root : Q) (state : ℤ × Q)
    (represented : Represented certificate (seedSet certificate input root) state) :
    state ∈ latticeCore certificate input root := by
  obtain ⟨seed, member, exponent, image⟩ := represented
  apply RationalLattice.integral_mem_samples certificate.ratio certificate.scale certificate.center
    (seedSet certificate input root) numerator denominator seed member state.2 exponent state.1
  calc
    _ = coordinate certificate seed exponent state.2 := by simp only [coordinate]; ring
    _ = _ := image

/-- Include the original input and one original transition after each live lattice point.
This also covers a final return whose terminal integer is discarded by the certificate. -/
def searchStates (certificate : Certificate table) (escape : Q) (state : ℤ × Q) : Finset (ℤ × Q) :=
  let core := latticeCore certificate state.1 state.2
  insert state (core ∪ core.image (step table escape))

omit [Fintype Q] [DecidableEq Q] in
private theorem live_before_halt (certificate : Certificate table) (escape : Q)
    (escape_terminal : certificate.terminal escape = true) (halt : Q → Bool)
    (escape_stop : halt escape = false) (state : ℤ × Q) (last time : ℕ)
    (finished : halt (((step table escape)^[last]) state).2 = true) (before : time < last) :
    certificate.terminal (((step table escape)^[time]) state).2 = false := by
  by_contra not_live
  have terminal : certificate.terminal (((step table escape)^[time]) state).2 = true :=
    Bool.eq_true_of_not_eq_false not_live
  let here := ((step table escape)^[time]) state
  have next_here : step table escape here = (here.1, escape) := by
    simp only [step, selected, certificate.terminal_empty here.2 terminal, List.find?_nil]
  have fixed : step table escape (here.1, escape) = (here.1, escape) := by
    simp only [step, selected, certificate.terminal_empty escape escape_terminal, List.find?_nil]
  have endpoint : ((step table escape)^[last]) state = (here.1, escape) := by
    have stamp : last = (last - (time + 1)) + (time + 1) := by omega
    rw [stamp, Function.iterate_add_apply, Function.iterate_succ_apply', next_here,
      Function.iterate_fixed fixed]
  rw [endpoint, escape_stop] at finished
  contradiction

/-- Mixed numerator and denominator force every first-halting prefix into a computed finite set.
Neither a finite state space nor bounded native memory is assumed. -/
theorem mixed_halting_bound (certificate : Certificate table) (escape : Q)
    (escape_terminal : certificate.terminal escape = true)
    (numerator : 2 ≤ certificate.ratio.num.natAbs) (denominator : 2 ≤ certificate.ratio.den)
    (halt : Q → Bool) (escape_stop : halt escape = false) (state : ℤ × Q) :
    (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom ↔
      ∃ time < (searchStates certificate escape state).card,
        halt (((step table escape)^[time]) state).2 = true := by
  apply first_visit_finite_bound (step table escape) (fun current => halt current.2) state
    (searchStates certificate escape state)
  intro last finished _ time within
  have core_before (index : ℕ) (before : index < last) :
      ((step table escape)^[index]) state ∈ latticeCore certificate state.1 state.2 := by
    have live := live_before_halt certificate escape escape_terminal halt escape_stop state last index finished before
    have invariant := iterate_represented certificate escape escape_terminal state.1 state.2 index
    have represented := invariant.resolve_left (by rw [live]; decide)
    exact represented_mem_core certificate numerator denominator state.1 state.2 _ represented
  by_cases earlier : time < last
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (core_before time earlier))
  · have same : time = last := by omega
    subst time
    by_cases zero : last = 0
    · subst last
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨((step table escape)^[last - 1]) state, core_before (last - 1) (by omega), ?_⟩
      have stamp : last = (last - 1) + 1 := by omega
      conv_rhs => rw [stamp, Function.iterate_succ_apply']

/-- Bounded search in the original priority table, with no supplied execution oracle. -/
def halts (certificate : Certificate table) (escape : Q) (halt : Q → Bool) (state : ℤ × Q) : Bool :=
  (List.range (searchStates certificate escape state).card).any fun time =>
    halt (((step table escape)^[time]) state).2

/-- The finite coefficient certificate decides pointwise halting for a mixed rational generator. -/
theorem mixed_halting_correct (certificate : Certificate table) (escape : Q)
    (escape_terminal : certificate.terminal escape = true)
    (numerator : 2 ≤ certificate.ratio.num.natAbs) (denominator : 2 ≤ certificate.ratio.den)
    (halt : Q → Bool) (escape_stop : halt escape = false) (state : ℤ × Q) :
    halts certificate escape halt state = true ↔
      (StateTransition.eval (Observation.stopped (step table escape) (fun current => halt current.2)) state).Dom := by
  simpa only [halts, List.any_eq_true, List.mem_range] using
    (mixed_halting_bound certificate escape escape_terminal numerator denominator halt escape_stop state).symm

end Monodromy.Research.PowerPresentation



namespace Monodromy.Research.AffineDecision
variable {Q : Type*}

/-- Rows after a halt are never executed under the original stopping rule. -/
def haltTrim (table : Q → List (Entry Q)) (halt : Q → Bool) : Q → List (Entry Q) :=
  fun root => if halt root then [] else table root

theorem haltTrim_stopped (table : Q → List (Entry Q)) (escape : Q) (halt : Q → Bool) :
    Observation.stopped (step (haltTrim table halt) escape) (fun state => halt state.2) =
      Observation.stopped (step table escape) (fun state => halt state.2) := by
  funext state
  cases stopped : halt state.2 <;> simp [Observation.stopped, step, selected, haltTrim, stopped]

end Monodromy.Research.AffineDecision




namespace Monodromy.Research.MixedCenterCounterexample

open Symbolic AffineDecision

def first : Affine := ⟨2, 6, 3, by decide⟩

def second : Affine := ⟨3, 0, 2, by decide⟩

def table : Bool → List (Entry Bool)
  | false => [⟨.divides 3 1 0, first, true⟩]
  | true => [⟨.divides 2 1 0, second, false⟩]

def transition : ℤ × Bool → ℤ × Bool := step table false

theorem first_step (n : ℤ) :
    transition (3 * n, false) = (2 * n + 2, true) := by
  have value : first.eval (3 * n) = 2 * n + 2 := by
    apply Affine.eval_eq_of_mul
    dsimp [first, Affine.numerator]
    ring
  have enabled :
      (Entry.enabled (⟨.divides 3 1 0, first, true⟩ : Entry Bool)).eval (3 * n) = true := by
    simp [Entry.enabled, Guard.eval, Affine.exact, first]
    omega
  simp [transition, step, selected, table, enabled, value]

theorem second_step (n : ℤ) :
    transition (2 * n + 2, true) = (3 * n + 3, false) := by
  have value : second.eval (2 * n + 2) = 3 * n + 3 := by
    apply Affine.eval_eq_of_mul
    dsimp [second, Affine.numerator]
    ring
  have enabled :
      (Entry.enabled (⟨.divides 2 1 0, second, false⟩ : Entry Bool)).eval (2 * n + 2) = true := by
    simp [Entry.enabled, Guard.eval, Affine.exact, second]
    omega
  simp [transition, step, selected, table, enabled, value]

theorem round_step (n : ℤ) :
    transition (transition (3 * n, false)) = (3 * (n + 1), false) := by
  rw [first_step, second_step]
  congr 1
  ring

theorem orbit (n : ℤ) (k : ℕ) :
    (transition^[2 * k]) (3 * n, false) = (3 * (n + k), false) := by
  induction k with
  | zero => simp
  | succ k previous =>
    rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, Function.iterate_add_apply, previous]
    simpa [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_add,
      Nat.cast_one, add_assoc] using round_step (n + k)

theorem orbit_injective (n : ℤ) :
    Function.Injective (fun k : ℕ => (transition^[2 * k]) (3 * n, false)) := by
  intro k l same
  dsimp only at same
  rw [orbit, orbit] at same
  have equal := congrArg Prod.fst same
  simpa using (show (k : ℤ) = l by linarith)

/-- The two gains belong to the same mixed cyclic group. -/
theorem reciprocal_gains :
    (2 / 3 : ℚ) ≠ 0 ∧ (3 / 2 : ℚ) = (2 / 3 : ℚ) ^ (-1 : ℤ) := by
  norm_num

/-- Even control-dependent affine centres cannot conjugate these edges to
multiplication: their round trip has gain one and nonzero displacement. -/
theorem no_centres :
    ¬ ∃ c₀ c₁ : ℚ,
      (2 / 3 : ℚ) * c₀ + 2 = c₁ ∧ (3 / 2 : ℚ) * c₁ = c₀ := by
  rintro ⟨c₀, c₁, one, two⟩
  linarith

end Monodromy.Research.MixedCenterCounterexample



namespace Monodromy.Research.ParityCenters
open Symbolic AffineDecision

def evenUpdate : Affine := ⟨3, 0, 2, by decide⟩
def oddUpdate : Affine := ⟨3, -3, 2, by decide⟩

def table : Unit → List (Entry Unit) := fun _ =>
  [⟨.divides 2 1 0, evenUpdate, ()⟩, ⟨.divides 2 1 (-1), oddUpdate, ()⟩]

def transition (input : ℤ) : ℤ := (step table () (input, ())).1

theorem even_step (n : ℤ) : transition (2 * n) = 3 * n := by
  have value : evenUpdate.eval (2 * n) = 3 * n := by
    apply Affine.eval_eq_of_mul
    dsimp [evenUpdate, Affine.numerator]
    ring
  have enabled :
      (Entry.enabled (⟨.divides 2 1 0, evenUpdate, ()⟩ : Entry Unit)).eval (2 * n) = true := by
    simp [Entry.enabled, Guard.eval, Affine.exact, evenUpdate]
    omega
  simp [transition, step, selected, table, enabled, value]

theorem odd_step (n : ℤ) : transition (2 * n + 1) = 3 * n := by
  have value : oddUpdate.eval (2 * n + 1) = 3 * n := by
    apply Affine.eval_eq_of_mul
    dsimp [oddUpdate, Affine.numerator]
    ring
  have first_disabled :
      (Entry.enabled (⟨.divides 2 1 0, evenUpdate, ()⟩ : Entry Unit)).eval (2 * n + 1) = false := by
    simp [Entry.enabled, Guard.eval, Affine.exact, evenUpdate]
  have enabled :
      (Entry.enabled (⟨.divides 2 1 (-1), oddUpdate, ()⟩ : Entry Unit)).eval (2 * n + 1) = true := by
    simp [Entry.enabled, Guard.eval, Affine.exact, oddUpdate]
    omega
  simp [transition, step, selected, table, first_disabled, enabled, value]

theorem transition_eq (input : ℤ) : transition input = 3 * (input / 2) := by
  have parity : input = 2 * (input / 2) ∨ input = 2 * (input / 2) + 1 := by omega
  rcases parity with even | odd
  · conv_lhs => rw [even]
    exact even_step (input / 2)
  · conv_lhs => rw [odd]
    exact odd_step (input / 2)

theorem step_strict (input : ℤ) (large : 4 ≤ input) : input < transition input := by
  rw [transition_eq]
  omega

private theorem orbit_large (time : ℕ) : 4 ≤ (transition^[time]) 4 := by
  induction time with
  | zero => rfl
  | succ time previous =>
    rw [Function.iterate_succ_apply']
    exact le_trans previous (le_of_lt (step_strict _ previous))

/-- Every step of this actual exact guarded integer orbit is strictly increasing. -/
theorem orbit_strictMono : StrictMono (fun time : ℕ => (transition^[time]) 4) := by
  apply strictMono_nat_of_lt_succ
  intro time
  rw [Function.iterate_succ_apply']
  exact step_strict _ (orbit_large time)

/-- The same mixed gain, with different fixed points, does not force a finite integer orbit. -/
theorem incompatible_centers :
    (3 / 2 : ℚ) * 0 = 0 ∧ (3 / 2 : ℚ) * 3 - 3/2 = 3 ∧
      ¬ ∃ center : ℚ, (3/2 : ℚ) * center = center ∧
        (3/2 : ℚ) * center - 3/2 = center := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨center, one, two⟩
  linarith

/-- Formal inverse composition exhibits the missing translation obstruction.
This rational identity supplies no integer-domain or executable-macro claim. -/
theorem rational_commutator (input : ℚ) :
    (3/2 : ℚ) * ((3/2 : ℚ) * ((2/3 : ℚ) * ((2/3 : ℚ) * input + 1)) - 3/2) =
      input - 3/4 := by ring

end Monodromy.Research.ParityCenters



namespace Monodromy.Research.PrimeBudget

/-- Total multiplicity of the prime factors of a nonzero natural number. -/
def primeCount (value : ℕ) : ℕ :=
  ∑ p ∈ value.primeFactors, value.factorization p

private theorem primeCount_pos (value : ℕ) (nonunit : 2 ≤ value) : 0 < primeCount value := by
  obtain ⟨p, present⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < value)
  have nonzero : value.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by simpa only [Nat.support_factorization] using present)
  exact (Nat.pos_of_ne_zero nonzero).trans_le
    (Finset.single_le_sum (fun q _ => Nat.zero_le (value.factorization q)) present)

/-- The canonical reduced fraction supplies its finite multiplicative support. -/
def cyclicPrimes (ratio : ℚ) : Finset ℕ :=
  ratio.num.natAbs.primeFactors ∪ ratio.den.primeFactors

/-- Opposite total multiplicities balance all prime factors of the numerator and denominator. -/
def cyclicWeight (ratio : ℚ) (p : ℕ) : ℕ :=
  if p ∈ ratio.num.natAbs.primeFactors then primeCount ratio.den else primeCount ratio.num.natAbs

theorem cyclicPrimes_prime (ratio : ℚ) (p : ℕ) (present : p ∈ cyclicPrimes ratio) : Nat.Prime p := by
  rcases Finset.mem_union.mp present with numerator | denominator
  · exact Nat.prime_of_mem_primeFactors numerator
  · exact Nat.prime_of_mem_primeFactors denominator

theorem cyclicWeight_pos (ratio : ℚ) (numerator : 2 ≤ ratio.num.natAbs) (denominator : 2 ≤ ratio.den)
    (p : ℕ) : 0 < cyclicWeight ratio p := by
  unfold cyclicWeight
  split_ifs
  · exact primeCount_pos ratio.den denominator
  · exact primeCount_pos ratio.num.natAbs numerator

private theorem cyclic_balanced (ratio : ℚ) (numerator : 2 ≤ ratio.num.natAbs)
    (denominator : 2 ≤ ratio.den) :
    Balanced (cyclicPrimes ratio) (cyclicWeight ratio) ratio.num.natAbs ratio.den := by
  let a := ratio.num.natAbs
  let b := ratio.den
  have apart : Disjoint a.primeFactors b.primeFactors := ratio.reduced.disjoint_primeFactors
  have numerator_budget : budget (cyclicPrimes ratio) (cyclicWeight ratio) a = primeCount b * primeCount a := by
    unfold budget
    have trim : (∑ p ∈ a.primeFactors, cyclicWeight ratio p * a.factorization p) =
        ∑ p ∈ cyclicPrimes ratio, cyclicWeight ratio p * a.factorization p := by
      apply Finset.sum_subset Finset.subset_union_left
      intro p _ absent
      rw [supported_zero a.primeFactors a p (fun _ present => present) absent, mul_zero]
    rw [← trim]
    calc
      _ = ∑ p ∈ a.primeFactors, primeCount b * a.factorization p := by
        apply Finset.sum_congr rfl
        intro p present
        have weight : cyclicWeight ratio p = primeCount b := by
          change (if p ∈ a.primeFactors then primeCount b else primeCount a) = primeCount b
          rw [ite_eq_left present]
        rw [weight]
      _ = primeCount b * primeCount a := by rw [← Finset.mul_sum]; rfl
  have denominator_budget : budget (cyclicPrimes ratio) (cyclicWeight ratio) b = primeCount a * primeCount b := by
    unfold budget
    have trim : (∑ p ∈ b.primeFactors, cyclicWeight ratio p * b.factorization p) =
        ∑ p ∈ cyclicPrimes ratio, cyclicWeight ratio p * b.factorization p := by
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ absent
      rw [supported_zero b.primeFactors b p (fun _ present => present) absent, mul_zero]
    rw [← trim]
    calc
      _ = ∑ p ∈ b.primeFactors, primeCount a * b.factorization p := by
        apply Finset.sum_congr rfl
        intro p present
        have absent : p ∉ a.primeFactors := fun both => Finset.disjoint_left.mp apart both present
        have weight : cyclicWeight ratio p = primeCount a := by
          change (if p ∈ a.primeFactors then primeCount b else primeCount a) = primeCount a
          rw [ite_eq_right absent]
        rw [weight]
      _ = primeCount a * primeCount b := by rw [← Finset.mul_sum]; rfl
  refine ⟨by omega, by omega, Finset.subset_union_left, Finset.subset_union_right, ?_⟩
  exact numerator_budget.trans (by rw [denominator_budget]; exact Nat.mul_comm _ _)

private theorem budget_pow (primes : Finset ℕ) (weight : ℕ → ℕ) (value exponent : ℕ) :
    budget primes weight (value ^ exponent) = exponent * budget primes weight value := by
  simp [budget, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_left_comm, Finset.mul_sum]

private theorem balanced_pow {primes : Finset ℕ} {weight : ℕ → ℕ} {numerator denominator : ℕ}
    (balanced : Balanced primes weight numerator denominator) (exponent : ℕ) :
    Balanced primes weight (numerator ^ exponent) (denominator ^ exponent) := by
  refine ⟨pow_ne_zero _ balanced.numerator_nonzero, pow_ne_zero _ balanced.denominator_nonzero, ?_, ?_, ?_⟩
  · cases exponent with
    | zero => simp
    | succ exponent => simpa only [Nat.primeFactors_pow_succ] using balanced.numerator_supported
  · cases exponent with
    | zero => simp
    | succ exponent => simpa only [Nat.primeFactors_pow_succ] using balanced.denominator_supported
  · rw [budget_pow, budget_pow, balanced.conserved]

private theorem balanced_swap {primes : Finset ℕ} {weight : ℕ → ℕ} {numerator denominator : ℕ}
    (balanced : Balanced primes weight numerator denominator) : Balanced primes weight denominator numerator :=
  ⟨balanced.denominator_nonzero, balanced.numerator_nonzero,
    balanced.denominator_supported, balanced.numerator_supported, balanced.conserved.symm⟩

private theorem natPower_exactStep (primes : Finset ℕ) (weight : ℕ → ℕ)
    (numerator denominator source target : ℤ)
    (balanced : Balanced primes weight numerator.natAbs denominator.natAbs) (exponent : ℕ)
    (execution : (target : ℚ) = (source : ℚ) * ((numerator : ℚ) / (denominator : ℚ)) ^ exponent) :
    ExactStep primes weight source target := by
  have denominator_nonzero : (denominator : ℚ) ≠ 0 := by
    exact_mod_cast (Int.natAbs_ne_zero.mp balanced.denominator_nonzero)
  have fractions := execution
  rw [div_pow, ← mul_div_assoc] at fractions
  have cleared := (eq_div_iff (pow_ne_zero exponent denominator_nonzero)).mp fractions
  have integral : target * denominator ^ exponent = source * numerator ^ exponent := by
    exact_mod_cast cleared
  refine ⟨numerator ^ exponent, denominator ^ exponent, ?_, ?_⟩
  · simpa only [Int.natAbs_pow] using balanced_pow balanced exponent
  · nlinarith [integral]

/-- Every integer step from the old mixed cyclic character satisfies the positive
prime-budget condition. Negative exponents and negative multipliers are retained. -/
theorem zpow_exactStep (ratio : ℚ) (numerator : 2 ≤ ratio.num.natAbs) (denominator : 2 ≤ ratio.den)
    (source target : ℤ) (exponent : ℤ)
    (execution : (target : ℚ) = (source : ℚ) * ratio ^ exponent) :
    ExactStep (cyclicPrimes ratio) (cyclicWeight ratio) source target := by
  have base := cyclic_balanced ratio numerator denominator
  cases exponent with
  | ofNat count =>
    apply natPower_exactStep (cyclicPrimes ratio) (cyclicWeight ratio) ratio.num (ratio.den : ℤ)
      source target (by simpa only [Int.natAbs_natCast] using base) count
    simpa only [Int.cast_natCast, Rat.num_div_den, Int.ofNat_eq_natCast, zpow_natCast] using execution
  | negSucc count =>
    apply natPower_exactStep (cyclicPrimes ratio) (cyclicWeight ratio) (ratio.den : ℤ) ratio.num
      source target (by simpa only [Int.natAbs_natCast] using balanced_swap base) (count + 1)
    have reciprocal : (ratio.den : ℚ) / (ratio.num : ℚ) = ratio⁻¹ := by
      rw [← inv_div, Rat.num_div_den]
    simpa only [Int.cast_natCast, reciprocal, zpow_negSucc, ← inv_pow] using execution

end Monodromy.Research.PrimeBudget

