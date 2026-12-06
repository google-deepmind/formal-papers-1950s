/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

public section

namespace Papers.goldman_zeros_certain_polynomials_1959

open Set Filter Topology

/-!
# Zeros of Certain Polynomials (A. J. Goldman, 1959)

Formalization of A. J. Goldman, *Zeros of Certain Polynomials*,
Journal of Research of the National Bureau of Standards — B. Mathematics
and Mathematical Physics, Vol. 63B, No. 1 (1959), pp. 21–22.

For any non-negative integer `n`, we characterize the set `S n` of real
parameters `P` for which all complex roots of `z ^ (n + 1) - z ^ n + P = 0`
lie in the open unit disk `‖z‖ < 1`:
`S n = {P : ℝ | 0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * n + 2))}`.
-/

/-! ### Core Definitions (Sections 1 and 2) -/

/-- The set `S_n` of real parameters `P` for which all complex roots of
equation (1), `z ^ (n + 1) - z ^ n + P = 0`, lie in the open unit disk `‖z‖ < 1`
(Section 1, Problem). -/
@[nolint defsWithUnderscore]
def S (n : ℕ) : Set ℝ :=
  {P : ℝ | ∀ z : ℂ, z ^ (n + 1) - z ^ n + (P : ℂ) = 0 → ‖z‖ < 1}

/-- Membership characterization for `S n`. -/
theorem mem_S_iff {n : ℕ} {P : ℝ} :
    P ∈ S n ↔ ∀ z : ℂ, z ^ (n + 1) - z ^ n + (P : ℂ) = 0 → ‖z‖ < 1 := by
  unfold S; rfl

/-- The trigonometric function `f(θ) = sin^n(nθ) sin(θ) / sin^{n+1}((n+1)θ)`
defined in Section 2. -/
@[nolint defsWithUnderscore]
noncomputable def f (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ / Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1)

/-- Defining formula for `f n θ`. -/
theorem f_eq (n : ℕ) (θ : ℝ) :
    f n θ = Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ / Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1) := by
  unfold f; rfl

/-- The set `A = {x^n - x^{n+1} | |x| ≥ 1}` of real parameters admitting a real root
outside the open unit disk (Section 2). -/
@[nolint defsWithUnderscore]
def A (n : ℕ) : Set ℝ :=
  {P : ℝ | ∃ x : ℝ, 1 ≤ |x| ∧ P = x ^ n - x ^ (n + 1)}

/-- Membership characterization for `A n`. -/
theorem mem_A_iff {n : ℕ} {P : ℝ} :
    P ∈ A n ↔ ∃ x : ℝ, 1 ≤ |x| ∧ P = x ^ n - x ^ (n + 1) := by
  unfold A; rfl

/-- The domain `B = {θ | 0 < θ < π, sin(nθ) ≥ sin((n+1)θ) > 0}` (Section 2). -/
@[nolint defsWithUnderscore]
def B (n : ℕ) : Set ℝ :=
  {θ : ℝ | 0 < θ ∧ θ < Real.pi ∧
    Real.sin (((n : ℝ) + 1) * θ) ≤ Real.sin ((n : ℝ) * θ) ∧
    0 < Real.sin (((n : ℝ) + 1) * θ)}

/-- Membership characterization for `B n`. -/
theorem mem_B_iff {n : ℕ} {θ : ℝ} :
    θ ∈ B n ↔ 0 < θ ∧ θ < Real.pi ∧
      Real.sin (((n : ℝ) + 1) * θ) ≤ Real.sin ((n : ℝ) * θ) ∧
      0 < Real.sin (((n : ℝ) + 1) * θ) := by
  unfold B; rfl

/-- The image set `G = {f(θ) | θ ∈ B}` (Section 2). -/
@[nolint defsWithUnderscore]
noncomputable def G (n : ℕ) : Set ℝ :=
  f n '' B n

/-- Membership characterization for `G n`. -/
theorem mem_G_iff {n : ℕ} {P : ℝ} :
    P ∈ G n ↔ ∃ θ ∈ B n, f n θ = P := by
  unfold G; rfl

/-- The `j`-th left endpoint `θ_j = (4j + 1)π / (2n + 1)` of a maximal subinterval
of `B` (Section 2, Proof of Lemma 2(c), eq. (8)). -/
@[nolint defsWithUnderscore]
noncomputable def leftEndpoint (n j : ℕ) : ℝ :=
  (4 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)

/-- Defining formula for `leftEndpoint n j`. -/
theorem leftEndpoint_eq (n j : ℕ) :
    leftEndpoint n j = (4 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1) := by
  unfold leftEndpoint; rfl

/-- The `j`-th right endpoint `(2j + 1)π / (n + 1)` of a maximal subinterval of `B`
(Section 2, Proof of Lemma 2(d), with `j = 0` giving `θ' = π / (n + 1)`). -/
@[nolint defsWithUnderscore]
noncomputable def rightEndpoint (n j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)

/-- Defining formula for `rightEndpoint n j`. -/
theorem rightEndpoint_eq (n j : ℕ) :
    rightEndpoint n j = (2 * (j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
  unfold rightEndpoint; rfl

/-- The `j`-th maximal half-open subinterval `[θ_j, (2j + 1)π / (n + 1))` of `B`
for `2 * j < n` (Section 2, Proof of Lemma 2(c)–(d)). -/
@[nolint defsWithUnderscore]
noncomputable def subinterval (n j : ℕ) : Set ℝ :=
  Ico (leftEndpoint n j) (rightEndpoint n j)

/-- Defining formula for `subinterval n j`. -/
theorem subinterval_eq (n j : ℕ) :
    subinterval n j = Ico (leftEndpoint n j) (rightEndpoint n j) := by
  unfold subinterval; rfl

/-! ### Base Case `n = 0` (Section 2, introductory remark) -/

/-- Base case `n = 0` of the main Theorem (Section 2, opening remark):
`z - 1 + P = 0` has unique root `z = 1 - P`, which satisfies `‖z‖ < 1` iff `0 < P < 2`. -/
theorem main_theorem_zero :
    S 0 = {P : ℝ | 0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * (0 : ℝ) + 2))} := by
  ext P
  simp only [S, mem_ofPred_eq, zero_add, pow_one, pow_zero, mul_zero]
  rw [Real.sin_pi_div_two, mul_one]
  constructor
  · intro h
    have h1 : ‖((1 - P : ℝ) : ℂ)‖ < 1 := by
      apply h
      push_cast
      ring
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    constructor <;> linarith
  · rintro ⟨h0, h2⟩ z hz
    have hz' : z = ((1 - P : ℝ) : ℂ) := by
      push_cast
      linear_combination hz
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-! ### Lemma 1: Characterization of `A` -/

private lemma mem_A_of_nonpos {n : ℕ} (_hn : 0 < n) {P : ℝ} (hP : P ≤ 0) : P ∈ A n := by
  let g : ℝ → ℝ := fun x => x ^ (n + 1) - x ^ n
  have hcont : ContinuousOn g (Ici 1) :=
    ((continuous_pow (n + 1)).sub (continuous_pow n)).continuousOn
  have htop : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 (b + 1), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_of_max_le_left hx
    have hxb : b + 1 ≤ x := le_of_max_le_right hx
    have hxn : 1 ≤ x ^ n := one_le_pow₀ hx1
    have hgx : g x = x ^ n * (x - 1) := by dsimp [g]; ring
    nlinarith
  have hmem : -P ∈ g '' Ici 1 :=
    intermediate_value_Ici hcont htop (by simp [g]; linarith)
  rcases hmem with ⟨x, hx, hgx⟩
  refine ⟨x, le_trans hx (le_abs_self x), ?_⟩
  dsimp [g] at hgx
  linarith

private lemma mem_A_of_ge_two_of_even {n : ℕ} (_hn : 0 < n) (heven : Even n) {P : ℝ}
    (hP : 2 ≤ P) : P ∈ A n := by
  let g : ℝ → ℝ := fun t => t ^ n * (1 + t)
  have hg_cont : ContinuousOn g (Ici 1) := by
    unfold g
    fun_prop
  have hg_top : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1 : (1 : ℝ) ≤ t ^ n := one_le_pow₀ ht
    dsimp [g]
    nlinarith
  have hmem : P ∈ g '' Ici 1 := by
    apply intermediate_value_Ici hg_cont hg_top
    simp [g]
    linarith
  rcases hmem with ⟨t, ht, hgt⟩
  refine ⟨-t, ?_, ?_⟩
  · rw [abs_neg, abs_of_nonneg (by linarith [mem_Ici.mp ht])]
    exact ht
  · rw [← hgt, pow_succ, heven.neg_pow]
    dsimp [g]
    ring

private lemma le_zero_or_ge_two_of_mem_A_of_even {n : ℕ} (heven : Even n) {P : ℝ}
    (hP : P ∈ A n) : P ≤ 0 ∨ 2 ≤ P := by
  rcases hP with ⟨x, hx, rfl⟩
  rw [pow_succ]
  rcases le_abs.mp hx with hx1 | hx2
  · left
    have hxn : 0 ≤ x ^ n := pow_nonneg (by linarith) n
    nlinarith
  · right
    have hxn : 1 ≤ x ^ n := by
      rw [← heven.neg_pow x]
      exact one_le_pow₀ hx2
    nlinarith

private lemma le_zero_of_mem_A_of_odd {n : ℕ} (hodd : Odd n) {P : ℝ} (hP : P ∈ A n) :
    P ≤ 0 := by
  rcases hP with ⟨x, hx, rfl⟩
  have hfac : x ^ n - x ^ (n + 1) = x ^ n * (1 - x) := by ring
  rw [hfac]
  rcases le_abs.mp hx with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) n) (by linarith)
  · rcases hodd with ⟨k, rfl⟩
    have hpow : x ^ (2 * k + 1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg x) k) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hpow (by linarith)

private lemma nonpos_subset_A {n : ℕ} (hn : 0 < n) : {P : ℝ | P ≤ 0} ⊆ A n :=
  fun _ hP => mem_A_of_nonpos hn hP

/-- Lemma 1 (even case): For `n > 0` even, `A = {P | P ≤ 0 ∨ P ≥ 2}`. -/
theorem lemma_1_even (n : ℕ) (hn : 0 < n) (heven : Even n) :
    A n = {P : ℝ | P ≤ 0 ∨ 2 ≤ P} := by
  ext P
  exact ⟨le_zero_or_ge_two_of_mem_A_of_even heven, fun h =>
    h.elim (mem_A_of_nonpos hn) (mem_A_of_ge_two_of_even hn heven)⟩

/-- Lemma 1 (odd case): For `n > 0` odd, `A = {P | P ≤ 0}`. -/
theorem lemma_1_odd (n : ℕ) (hn : 0 < n) (hodd : Odd n) :
    A n = {P : ℝ | P ≤ 0} := by
  ext P
  exact ⟨le_zero_of_mem_A_of_odd hodd, mem_A_of_nonpos hn⟩

/-! ### Lemma 2: Derivative, Subinterval Structure of `B`, and Characterization of `G` -/

private lemma trig_deriv_num_eq (n α β : ℝ) :
    (n ^ 2 * Real.cos α * Real.sin β + Real.sin α * Real.cos β) * Real.sin (α + β) -
      (n + 1) ^ 2 * Real.sin α * Real.sin β * Real.cos (α + β) =
    (n * Real.sin β - Real.sin α) ^ 2 +
      2 * n * Real.sin β * Real.sin α * (1 - Real.cos (α + β)) := by
  rw [Real.sin_add, Real.cos_add]
  linear_combination
    n ^ 2 * Real.sin β ^ 2 * Real.sin_sq_add_cos_sq α +
    Real.sin α ^ 2 * Real.sin_sq_add_cos_sq β


private lemma hasDerivAt_pow_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    ∀ k : ℕ, HasDerivAt (fun y => g y ^ k) ((k : ℝ) * g x ^ (k - 1) * g') x
  | 0 => by simpa using hasDerivAt_const x (1 : ℝ)
  | k + 1 => by
    have ih := hasDerivAt_pow_comp hg k
    have hmul := ih.mul hg
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [pow_succ])).congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show g x ^ (m + 1) = g x ^ m * g x by rw [pow_succ]]
      ring

/-- Derivative formula for `f` from Proof of Lemma 2(a). -/
theorem hasDerivAt_f (n : ℕ) (hn : 0 < n) (θ : ℝ)
    (hsin : Real.sin (((n : ℝ) + 1) * θ) ≠ 0) :
    HasDerivAt (f n)
      (Real.sin ((n : ℝ) * θ) ^ (n - 1) *
        (((n : ℝ) * Real.sin θ - Real.sin ((n : ℝ) * θ)) ^ 2 +
          2 * (n : ℝ) * Real.sin θ * Real.sin ((n : ℝ) * θ) *
            (1 - Real.cos (((n : ℝ) + 1) * θ))) /
        Real.sin (((n : ℝ) + 1) * θ) ^ (n + 2)) θ := by
  have h1 : HasDerivAt (fun x => Real.sin ((n : ℝ) * x)) (Real.cos ((n : ℝ) * θ) * (n : ℝ)) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (n : ℝ)).sin
  have h2 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h3 : HasDerivAt (fun x => Real.sin (((n : ℝ) + 1) * x))
      (Real.cos (((n : ℝ) + 1) * θ) * ((n : ℝ) + 1)) θ := by
    simpa using ((hasDerivAt_id θ).const_mul ((n : ℝ) + 1)).sin
  have hdiv := ((hasDerivAt_pow_comp h1 n).mul h2).div (hasDerivAt_pow_comp h3 (n + 1))
    (pow_ne_zero (n + 1) hsin)
  refine hdiv.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have htrig := trig_deriv_num_eq (n : ℝ) ((n : ℝ) * θ) θ
  have hangle : (n : ℝ) * θ + θ = ((n : ℝ) + 1) * θ := by ring
  rw [hangle] at htrig
  have hpow : Real.sin ((n : ℝ) * θ) ^ n =
      Real.sin ((n : ℝ) * θ) ^ (n - 1) * Real.sin ((n : ℝ) * θ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [Nat.add_sub_cancel]
  rw [← htrig, hpow]
  push_cast
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (n + 1) hsin)) (pow_ne_zero (n + 2) hsin)]
  simp only [pow_add, pow_one]
  ring

private lemma deriv_f_pos_of_mem_B {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ B n) :
    0 < deriv (f n) θ := by
  obtain ⟨hθ0, hθπ, hle, hsin_pos⟩ := hθ
  rw [(hasDerivAt_f n hn θ (ne_of_gt hsin_pos)).deriv]
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin_n : 0 < Real.sin ((n : ℝ) * θ) := lt_of_lt_of_le hsin_pos hle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcos : 0 < 1 - Real.cos (((n : ℝ) + 1) * θ) := by
    nlinarith [Real.sin_sq_add_cos_sq (((n : ℝ) + 1) * θ)]
  positivity

private lemma sin_sub_sin_succ (n : ℕ) (θ : ℝ) :
    Real.sin ((n : ℝ) * θ) - Real.sin (((n : ℝ) + 1) * θ) =
      -2 * Real.sin (θ / 2) * Real.cos ((2 * (n : ℝ) + 1) * θ / 2) := by
  rw [Real.sin_sub_sin]
  have h1 : ((n : ℝ) * θ - ((n : ℝ) + 1) * θ) / 2 = -(θ / 2) := by ring
  have h2 : ((n : ℝ) * θ + ((n : ℝ) + 1) * θ) / 2 = (2 * (n : ℝ) + 1) * θ / 2 := by ring
  rw [h1, h2, Real.sin_neg]
  ring

private lemma mem_B_iff_cos_nonpos {n : ℕ} {θ : ℝ} :
    θ ∈ B n ↔ 0 < θ ∧ θ < Real.pi ∧
      Real.cos ((2 * (n : ℝ) + 1) * θ / 2) ≤ 0 ∧
      0 < Real.sin (((n : ℝ) + 1) * θ) := by
  simp only [B, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hpi, hle, hpos⟩
    refine ⟨h0, hpi, ?_, hpos⟩
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsub := sin_sub_sin_succ n θ
    nlinarith
  · rintro ⟨h0, hpi, hcos, hpos⟩
    refine ⟨h0, hpi, ?_, hpos⟩
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsub := sin_sub_sin_succ n θ
    nlinarith

private lemma subinterval_bounds {n j : ℕ} (hj : 2 * j < n) :
    0 < leftEndpoint n j ∧ leftEndpoint n j < rightEndpoint n j ∧
      rightEndpoint n j < Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhj : 2 * (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_⟩
  · unfold leftEndpoint
    positivity
  · unfold leftEndpoint rightEndpoint
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold rightEndpoint
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

private lemma subinterval_subset_B {n j : ℕ} (hj : 2 * j < n) :
    subinterval n j ⊆ B n := by
  intro θ hθ
  rw [mem_B_iff_cos_nonpos]
  obtain ⟨hlo, hhi⟩ := hθ
  obtain ⟨h1, _, h3⟩ := subinterval_bounds hj
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hmul_lo : (4 * (j : ℝ) + 1) * Real.pi ≤ (2 * (n : ℝ) + 1) * θ := by
    have := (div_le_iff₀ h2n1).mp hlo
    linarith
  have hmul_hi : ((n : ℝ) + 1) * θ < (2 * (j : ℝ) + 1) * Real.pi := by
    have := (lt_div_iff₀ hn1).mp hhi
    linarith
  refine ⟨lt_of_lt_of_le h1 hlo, lt_trans hhi h3, ?_, ?_⟩
  · set x : ℝ := (2 * (n : ℝ) + 1) * θ / 2 - (j : ℝ) * (2 * Real.pi)
    have hcos : Real.cos ((2 * (n : ℝ) + 1) * θ / 2) = Real.cos x := by
      have : (2 * (n : ℝ) + 1) * θ / 2 = x + (j : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_periodic.nat_mul j x]
    rw [hcos]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · dsimp only [x]
      linarith
    · have hle : (2 * (n : ℝ) + 1) * θ ≤ (4 * (j : ℝ) + 3) * Real.pi := by
        refine le_of_mul_le_mul_left ?_ hn1
        have hstep : (2 * (n : ℝ) + 1) * (((n : ℝ) + 1) * θ) ≤
            (2 * (n : ℝ) + 1) * ((2 * (j : ℝ) + 1) * Real.pi) :=
          mul_le_mul_of_nonneg_left hmul_hi.le h2n1.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
      dsimp only [x]
      linarith
  · set y : ℝ := ((n : ℝ) + 1) * θ - (j : ℝ) * (2 * Real.pi)
    have hsin : Real.sin (((n : ℝ) + 1) * θ) = Real.sin y := by
      have : ((n : ℝ) + 1) * θ = y + (j : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_periodic.nat_mul j y]
    rw [hsin]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hgt : 2 * (j : ℝ) * Real.pi < ((n : ℝ) + 1) * θ := by
        refine lt_of_mul_lt_mul_left ?_ h2n1.le
        have hstep : ((n : ℝ) + 1) * ((4 * (j : ℝ) + 1) * Real.pi) ≤
            ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) * θ) :=
          mul_le_mul_of_nonneg_left hmul_lo hn1.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
      dsimp only [y]
      linarith
    · dsimp only [y]
      linarith

private lemma mem_B_exists_subinterval {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ B n) :
    ∃ j : ℕ, 2 * j < n ∧ θ ∈ subinterval n j := by
  rw [mem_B_iff_cos_nonpos] at hθ
  rcases hθ with ⟨hθ0, hθpi, hcos, hsin⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  set u := (2 * (n : ℝ) + 1) * θ / 2 with hu_def
  have hu_pos : 0 < u := by positivity
  have hu_ge : Real.pi / 2 ≤ u := by
    by_contra hlt
    push Not at hlt
    have : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    linarith
  set q := (u - Real.pi / 2) / (2 * Real.pi)
  have hq_nonneg : 0 ≤ q := by positivity
  set j : ℕ := ⌊q⌋.toNat
  have hj_cast : (j : ℝ) = (⌊q⌋ : ℝ) := by
    have hfl : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq_nonneg
    exact_mod_cast Int.toNat_of_nonneg hfl
  have hq_lo : (j : ℝ) ≤ q := hj_cast ▸ Int.floor_le q
  have hq_hi : q < (j : ℝ) + 1 := hj_cast ▸ Int.lt_floor_add_one q
  have hu_lo : 2 * (j : ℝ) * Real.pi + Real.pi / 2 ≤ u := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hq_lo
    linarith
  have hu_hi_weak : u < 2 * (j : ℝ) * Real.pi + 5 * Real.pi / 2 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hq_hi
    linarith
  have hu_hi : u ≤ 2 * (j : ℝ) * Real.pi + 3 * Real.pi / 2 := by
    by_contra hlt
    push Not at hlt
    set v := u - ((j + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hv_lo : -(Real.pi / 2) < v := by
      simp only [v, Nat.cast_add, Nat.cast_one]
      linarith
    have hv_hi : v < Real.pi / 2 := by
      simp only [v, Nat.cast_add, Nat.cast_one]
      linarith
    have hcos_v : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨hv_lo, hv_hi⟩
    have hcos_eq : Real.cos u = Real.cos v := by
      have : u = v + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp only [v]; ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    linarith
  have hj_lt : 2 * j < n := by
    have hu_lt : u < (2 * (n : ℝ) + 1) * Real.pi / 2 := by
      rw [hu_def]
      nlinarith
    have hreal : 2 * (j : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hreal
  refine ⟨j, hj_lt, ?_, ?_⟩
  · simp only [leftEndpoint]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
    linarith [hu_lo, hu_def]
  · simp only [rightEndpoint]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h2j1 : 2 * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    have hw_hi : ((n : ℝ) + 1) * θ ≤ (2 * (j : ℝ) + 2) * Real.pi := by
      have h1 : (2 * (n : ℝ) + 1) * θ ≤ (4 * (j : ℝ) + 3) * Real.pi := by linarith [hu_hi, hu_def]
      have h2 : (2 * (n : ℝ) + 1) * (((n : ℝ) + 1) * θ) ≤
          (2 * (n : ℝ) + 1) * ((2 * (j : ℝ) + 2) * Real.pi) := by nlinarith
      nlinarith
    by_contra hge
    push Not at hge
    set t := ((n : ℝ) + 1) * θ - Real.pi - (j : ℝ) * (2 * Real.pi)
    have ht_lo : 0 ≤ t := by linarith
    have ht_hi : t ≤ Real.pi := by linarith
    have hsin_t : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_lo ht_hi
    have hsin_eq : Real.sin (((n : ℝ) + 1) * θ) = -Real.sin t := by
      have : ((n : ℝ) + 1) * θ = (t + Real.pi) + (j : ℝ) * (2 * Real.pi) := by simp only [t]; ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    linarith

/-- Exact decomposition of `B n` into the maximal subintervals
`[θ_j, (2j + 1)π / (n + 1))` for `2j < n` (Proof of Lemma 2(b)–(d)). -/
theorem B_eq_iUnion_subinterval (n : ℕ) (hn : 0 < n) :
    B n = ⋃ (j : ℕ) (_ : 2 * j < n), subinterval n j := by
  ext θ
  simp only [mem_iUnion, exists_prop]
  exact ⟨mem_B_exists_subinterval hn, fun ⟨j, hj, hθ⟩ => subinterval_subset_B hj hθ⟩

private lemma continuousOn_f_subinterval {n j : ℕ} (hj : 2 * j < n) :
    ContinuousOn (f n) (subinterval n j) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (by fun_prop :
      Continuous fun θ : ℝ => Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ).continuousOn
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.sin (((n : ℝ) + 1) * θ) ^ (n
      + 1)).continuousOn
  · intro θ hθ
    exact ne_of_gt (pow_pos (subinterval_subset_B hj hθ).2.2.2 (n + 1))

private lemma strictMonoOn_f_subinterval {n j : ℕ} (hn : 0 < n) (hj : 2 * j < n) :
    StrictMonoOn (f n) (subinterval n j) :=
  strictMonoOn_of_deriv_pos (convex_Ico _ _) (continuousOn_f_subinterval hj)
    fun _ hθ => deriv_f_pos_of_mem_B hn (subinterval_subset_B hj (interior_subset hθ))

private lemma f_leftEndpoint {n j : ℕ} (hj : 2 * j < n) :
    f n (leftEndpoint n j) =
      2 * Real.sin ((4 * (j : ℝ) + 1) * Real.pi / (4 * (n : ℝ) + 2)) := by
  set α : ℝ := (4 * (j : ℝ) + 1) * Real.pi / (4 * (n : ℝ) + 2)
  have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hmem : leftEndpoint n j ∈ B n :=
    subinterval_subset_B hj (left_mem_Ico.mpr (subinterval_bounds hj).2.1)
  have hsin_ne : Real.sin (((n : ℝ) + 1) * leftEndpoint n j) ≠ 0 := hmem.2.2.2.ne'
  have hcos_arg : (2 * (n : ℝ) + 1) * leftEndpoint n j / 2 =
      Real.pi / 2 + (j : ℝ) * (2 * Real.pi) := by
    unfold leftEndpoint
    field_simp [hn1]
    ring
  have hsin_eq : Real.sin ((n : ℝ) * leftEndpoint n j) =
      Real.sin (((n : ℝ) + 1) * leftEndpoint n j) := by
    have hsub := sin_sub_sin_succ n (leftEndpoint n j)
    rw [hcos_arg, (Real.cos_periodic.nat_mul j) (Real.pi / 2), Real.cos_pi_div_two,
        mul_zero] at hsub
    linarith
  have hsucc_arg : ((n : ℝ) + 1) * leftEndpoint n j =
      α + Real.pi / 2 + (j : ℝ) * (2 * Real.pi) := by
    unfold leftEndpoint
    dsimp only [α]
    field_simp [hn1, hn2]
    ring
  have hsin_succ : Real.sin (((n : ℝ) + 1) * leftEndpoint n j) = Real.cos α := by
    rw [hsucc_arg, (Real.sin_periodic.nat_mul j) (α + Real.pi / 2), Real.sin_add_pi_div_two]
  have hcos_ne : Real.cos α ≠ 0 := by rwa [← hsin_succ]
  have htheta_eq : leftEndpoint n j = 2 * α := by
    unfold leftEndpoint
    dsimp only [α]
    field_simp [hn1, hn2]
    ring
  have hsin_theta : Real.sin (leftEndpoint n j) = 2 * Real.sin α * Real.cos α := by
    rw [htheta_eq, Real.sin_two_mul]
  unfold f
  rw [hsin_eq, pow_succ, mul_div_mul_left _ _ (pow_ne_zero n hsin_ne), hsin_theta, hsin_succ,
    mul_div_cancel_right₀ _ hcos_ne]

private lemma f_leftEndpoint_ge {n j : ℕ} (hj : 2 * j < n) :
    2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) ≤ f n (leftEndpoint n j) := by
  rw [f_leftEndpoint hj]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj' : 2 * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hle : Real.pi / (4 * (n : ℝ) + 2) ≤ (4 * (j : ℝ) + 1) * Real.pi / (4 * (n : ℝ) + 2) := by
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith
  have hhi : (4 * (j : ℝ) + 1) * Real.pi / (4 * (n : ℝ) + 2) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith
  have hlo : 0 ≤ Real.pi / (4 * (n : ℝ) + 2) := by positivity
  have hsin : Real.sin (Real.pi / (4 * (n : ℝ) + 2)) ≤
      Real.sin ((4 * (j : ℝ) + 1) * Real.pi / (4 * (n : ℝ) + 2)) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hhi⟩ hle
  linarith

private lemma f_ge_min_of_mem_B {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ B n) :
    2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) ≤ f n θ := by
  obtain ⟨j, hj, hθj⟩ := mem_B_exists_subinterval hn hθ
  have hleft : leftEndpoint n j ∈ subinterval n j := ⟨le_rfl, (subinterval_bounds hj).2.1⟩
  exact (f_leftEndpoint_ge hj).trans
    ((strictMonoOn_f_subinterval hn hj).monotoneOn hleft hθj hθj.1)

private lemma tendsto_f_rightEndpoint_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (f n) (𝓝[<] (rightEndpoint n 0)) atTop := by
  have hθ₀ : rightEndpoint n 0 = Real.pi / ((n : ℝ) + 1) := by
    unfold rightEndpoint
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hθ₀_pos : 0 < rightEndpoint n 0 := by
    rw [hθ₀]
    positivity
  have hθ₀_lt_pi : rightEndpoint n 0 < Real.pi := by
    rw [hθ₀]
    exact div_lt_self Real.pi_pos (by linarith)
  have h_nθ₀_pos : 0 < (n : ℝ) * rightEndpoint n 0 := mul_pos hn_pos hθ₀_pos
  have h_nθ₀_lt_pi : (n : ℝ) * rightEndpoint n 0 < Real.pi := by
    rw [hθ₀, mul_div_assoc', div_lt_iff₀ hn1_pos]
    nlinarith [Real.pi_pos]
  have hnum_pos :
      0 < Real.sin ((n : ℝ) * rightEndpoint n 0) ^ n * Real.sin (rightEndpoint n 0) :=
    mul_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi h_nθ₀_pos h_nθ₀_lt_pi) n)
      (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi)
  have hnum : Tendsto (fun θ => Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ)
      (𝓝[<] rightEndpoint n 0)
      (𝓝 (Real.sin ((n : ℝ) * rightEndpoint n 0) ^ n * Real.sin (rightEndpoint n 0))) :=
    (Continuous.tendsto (by fun_prop) (rightEndpoint n 0)).mono_left nhdsWithin_le_nhds
  have hden_zero : Real.sin (((n : ℝ) + 1) * rightEndpoint n 0) ^ (n + 1) = 0 := by
    rw [hθ₀, mul_div_cancel₀ _ hn1_pos.ne', Real.sin_pi, zero_pow (Nat.succ_ne_zero n)]
  have hden_tendsto : Tendsto (fun θ => Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1))
      (𝓝[<] rightEndpoint n 0) (𝓝 0) := by
    rw [← hden_zero]
    exact (Continuous.tendsto (by fun_prop) (rightEndpoint n 0)).mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ θ in 𝓝[<] rightEndpoint n 0,
      0 < Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with θ ⟨hθ_pos, hθ_lt⟩
    have h1 : 0 < ((n : ℝ) + 1) * θ := mul_pos hn1_pos hθ_pos
    have h2 : ((n : ℝ) + 1) * θ < Real.pi := by
      rw [hθ₀] at hθ_lt
      exact (lt_div_iff₀' hn1_pos).mp hθ_lt
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2) (n + 1)
  have hden : Tendsto (fun θ => Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1))
      (𝓝[<] rightEndpoint n 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden_tendsto, hden_pos⟩
  have hmul := Tendsto.pos_mul_atTop hnum_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
  refine hmul.congr fun θ => ?_
  simp [f, div_eq_mul_inv]

private lemma Ici_subset_G {n : ℕ} (hn : 0 < n) :
    Ici (2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2))) ⊆ G n := by
  have hj : 2 * 0 < n := by omega
  have hab : leftEndpoint n 0 < rightEndpoint n 0 := (subinterval_bounds hj).2.1
  have hfa : f n (leftEndpoint n 0) = 2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) := by
    simpa using f_leftEndpoint hj
  intro y hy
  rw [mem_Ici, ← hfa] at hy
  have h_ev1 : ∀ᶠ θ in 𝓝[<] (rightEndpoint n 0), y ≤ f n θ :=
    (tendsto_f_rightEndpoint_zero hn).eventually (eventually_ge_atTop y)
  have h_ev2 : ∀ᶠ θ in 𝓝[<] (rightEndpoint n 0),
      θ ∈ Ico (leftEndpoint n 0) (rightEndpoint n 0) :=
    Ico_mem_nhdsLT hab
  obtain ⟨c, hc_mem, hcy⟩ := (h_ev2.and h_ev1).exists
  have h_sub : Icc (leftEndpoint n 0) c ⊆ subinterval n 0 :=
    Icc_subset_Ico_right hc_mem.2
  have h_cont : ContinuousOn (f n) (Icc (leftEndpoint n 0) c) :=
    (continuousOn_f_subinterval hj).mono h_sub
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hc_mem.1 h_cont ⟨hy, hcy⟩
  exact ⟨θ, subinterval_subset_B hj (h_sub hθ_mem), hθ_eq⟩

/-- Lemma 2: For `n > 0`, `G = {P | P ≥ 2 sin(π / (4n + 2))}`. -/
theorem lemma_2 (n : ℕ) (hn : 0 < n) :
    G n = {P : ℝ | 2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) ≤ P} := by
  ext P
  refine ⟨?_, fun hP => Ici_subset_G hn hP⟩
  rintro ⟨θ, hθ, rfl⟩
  exact f_ge_min_of_mem_B hn hθ

/-! ### Lemma 3: `S n` is the Complement of `A n ∪ G n` -/

private lemma real_root_outside_iff {n : ℕ} {P : ℝ} :
    (∃ z : ℂ, z.im = 0 ∧ z ^ (n + 1) - z ^ n + (P : ℂ) = 0 ∧ 1 ≤ ‖z‖) ↔ P ∈ A n := by
  constructor
  · rintro ⟨z, him, hroot, hnorm⟩
    have hz : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hz] at hroot hnorm
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hreal : z.re ^ (n + 1) - z.re ^ n + P = 0 := by
      exact_mod_cast hroot
    exact ⟨z.re, hnorm, by linarith⟩
  · rintro ⟨x, hx, hP⟩
    refine ⟨(x : ℂ), Complex.ofReal_im x, ?_, ?_⟩
    · rw [hP]
      push_cast
      ring
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hx

private lemma polar_root_iff {n : ℕ} {P r θ : ℝ} :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) -
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n + (P : ℂ) = 0 ↔
    r ^ n * Real.sin ((n : ℝ) * θ) - r ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) = 0 ∧
    r ^ n * Real.cos ((n : ℝ) * θ) - r ^ (n + 1) * Real.cos (((n : ℝ) + 1) * θ) = P := by
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : ((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
      ((((n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.zero_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨him, hre⟩
    exact ⟨by linarith, by linarith⟩

private lemma polar_eq_iff_f {n : ℕ} {P r θ : ℝ} (hr : 0 < r) (hsin : Real.sin θ ≠ 0) :
    (r ^ n * Real.sin ((n : ℝ) * θ) - r ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) = 0 ∧
      r ^ n * Real.cos ((n : ℝ) * θ) - r ^ (n + 1) * Real.cos (((n : ℝ) + 1) * θ) = P) ↔
    Real.sin (((n : ℝ) + 1) * θ) ≠ 0 ∧
      r = Real.sin ((n : ℝ) * θ) / Real.sin (((n : ℝ) + 1) * θ) ∧
      f n θ = P := by
  have h_trig : Real.sin (((n : ℝ) + 1) * θ) * Real.cos ((n : ℝ) * θ) -
      Real.cos (((n : ℝ) + 1) * θ) * Real.sin ((n : ℝ) * θ) = Real.sin θ := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have h_calc (hsin1 : Real.sin (((n : ℝ) + 1) * θ) ≠ 0)
      (hr_eq : r = Real.sin ((n : ℝ) * θ) / Real.sin (((n : ℝ) + 1) * θ)) :
      r ^ n * Real.cos ((n : ℝ) * θ) - r ^ (n + 1) * Real.cos (((n : ℝ) + 1) * θ) = f n θ := by
    rw [hr_eq, f, ← h_trig]
    set s1 := Real.sin (((n : ℝ) + 1) * θ)
    set s0 := Real.sin ((n : ℝ) * θ)
    set c1 := Real.cos (((n : ℝ) + 1) * θ)
    set c0 := Real.cos ((n : ℝ) * θ)
    have hpow : s1 ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hsin1
    have hpow' : s1 ^ n ≠ 0 := pow_ne_zero n hsin1
    rw [div_pow, div_pow, eq_div_iff hpow]
    have h1 : s0 ^ n / s1 ^ n * c0 * s1 ^ (n + 1) = s0 ^ n * s1 * c0 := by
      rw [pow_succ s1 n]
      calc
        s0 ^ n / s1 ^ n * c0 * (s1 ^ n * s1) = (s0 ^ n / s1 ^ n * s1 ^ n) * s1 * c0 := by ring
        _ = s0 ^ n * s1 * c0 := by rw [div_mul_cancel₀ _ hpow']
    have h2 : s0 ^ (n + 1) / s1 ^ (n + 1) * c1 * s1 ^ (n + 1) = s0 ^ (n + 1) * c1 := by
      calc
        s0 ^ (n + 1) / s1 ^ (n + 1) * c1 * s1 ^ (n + 1) =
            (s0 ^ (n + 1) / s1 ^ (n + 1) * s1 ^ (n + 1)) * c1 := by ring
        _ = s0 ^ (n + 1) * c1 := by rw [div_mul_cancel₀ _ hpow]
    rw [sub_mul, h1, h2, pow_succ s0 n]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    have h1' : Real.sin ((n : ℝ) * θ) = r * Real.sin (((n : ℝ) + 1) * θ) := by
      have : r ^ n * (Real.sin ((n : ℝ) * θ) - r * Real.sin (((n : ℝ) + 1) * θ)) = 0 := by
        rw [pow_succ] at h1
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hrn
      · linarith
    have hsin1 : Real.sin (((n : ℝ) + 1) * θ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1'
      rw [h0, h1', zero_mul, mul_zero, sub_self] at h_trig
      exact hsin h_trig.symm
    have hr_eq : r = Real.sin ((n : ℝ) * θ) / Real.sin (((n : ℝ) + 1) * θ) :=
      eq_div_of_mul_eq hsin1 h1'.symm
    exact ⟨hsin1, hr_eq, by rw [← h_calc hsin1 hr_eq, h2]⟩
  · rintro ⟨hsin1, hr_eq, hf⟩
    refine ⟨?_, by rw [h_calc hsin1 hr_eq, hf]⟩
    have h1 : r * Real.sin (((n : ℝ) + 1) * θ) = Real.sin ((n : ℝ) * θ) := by
      rw [hr_eq, div_mul_cancel₀ _ hsin1]
    rw [pow_succ, mul_assoc, h1, sub_self]

private lemma f_two_pi_sub (n : ℕ) (θ : ℝ) : f n (2 * Real.pi - θ) = f n θ := by
  have hsin_mul : ∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi - θ)) = -Real.sin ((k : ℝ) * θ) := by
    intro k
    have h1 : (k : ℝ) * (2 * Real.pi - θ) = -((k : ℝ) * θ) + (k : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  unfold f
  have h1 := hsin_mul n
  have h2 := hsin_mul (n + 1)
  push_cast at h2
  rw [h1, h2, Real.sin_two_pi_sub, neg_pow (Real.sin ((n : ℝ) * θ)),
    neg_pow (Real.sin (((n : ℝ) + 1) * θ))]
  have hne : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (-1) ^ n * Real.sin ((n : ℝ) * θ) ^ n * -Real.sin θ /
        ((-1) ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1))
      = ((-1) ^ (n + 1) * (Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ)) /
        ((-1) ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1)) := by
          congr 1
          rw [pow_succ]
          ring
    _ = Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ / Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1) :=
          mul_div_mul_left _ _ hne

private lemma nonreal_root_outside_mem_A_or_G {n : ℕ} (hn : 0 < n) {P : ℝ} {z : ℂ}
    (him : z.im ≠ 0) (hroot : z ^ (n + 1) - z ^ n + (P : ℂ) = 0) (hnorm : 1 ≤ ‖z‖) :
    P ∈ A n ∨ P ∈ G n := by
  have hr : 0 < ‖z‖ := by linarith
  have hsin_arg : Real.sin z.arg ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero him (ne_of_gt hr)
  set θ' : ℝ := if 0 < z.arg then z.arg else z.arg + 2 * Real.pi with hθ'_def
  have hθ'_bounds : 0 < θ' ∧ θ' < 2 * Real.pi ∧ θ' ≠ Real.pi := by
    have hlt := Complex.neg_pi_lt_arg z
    have hle := Complex.arg_le_pi z
    by_cases hpos : 0 < z.arg
    · simp only [hθ'_def, ite_eq_left hpos]
      have hne_pi : z.arg ≠ Real.pi := by
        intro h
        rw [h, Real.sin_pi] at hsin_arg
        exact hsin_arg rfl
      exact ⟨hpos, by linarith [Real.pi_pos], hne_pi⟩
    · simp only [hθ'_def, ite_eq_right hpos]
      have hne_zero : z.arg ≠ 0 := by
        intro h
        rw [h, Real.sin_zero] at hsin_arg
        exact hsin_arg rfl
      have hneg : z.arg < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne_zero
      exact ⟨by linarith [Real.pi_pos], by linarith, by linarith⟩
  have hsin_θ' : Real.sin θ' ≠ 0 := by
    by_cases hpos : 0 < z.arg
    · simpa only [hθ'_def, ite_eq_left hpos] using hsin_arg
    · simpa only [hθ'_def, ite_eq_right hpos, Real.sin_add_two_pi] using hsin_arg
  have hz_eq : (‖z‖ : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) = z := by
    have hexp : Complex.exp ((θ' : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
      by_cases hpos : 0 < z.arg
      · simp only [hθ'_def, ite_eq_left hpos]
      · simp only [hθ'_def, ite_eq_right hpos, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I]
  rw [← hz_eq] at hroot
  have hpolar := (polar_eq_iff_f hr hsin_θ').mp (polar_root_iff.mp hroot)
  rcases hpolar with ⟨hsin_succ', hr_eq', hf'⟩
  have hsin_two_pi_sub : ∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi - θ')) =
      -Real.sin ((k : ℝ) * θ') := by
    intro k
    have h1 : (k : ℝ) * (2 * Real.pi - θ') = ((2 * k : ℕ) : ℝ) * Real.pi - (k : ℝ) * θ' := by
      push_cast; ring
    rw [h1, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    ring
  set θ : ℝ := if 0 < Real.sin (((n : ℝ) + 1) * θ') then θ' else 2 * Real.pi - θ' with hθ_def
  have hθ_bounds : 0 < θ ∧ θ < 2 * Real.pi ∧ θ ≠ Real.pi := by
    by_cases hpos : 0 < Real.sin (((n : ℝ) + 1) * θ')
    · simpa only [hθ_def, ite_eq_left hpos] using hθ'_bounds
    · simp only [hθ_def, ite_eq_right hpos]
      exact ⟨by linarith [hθ'_bounds.2.1], by linarith [hθ'_bounds.1],
        fun h => hθ'_bounds.2.2 (by linarith)⟩
  have hsin_succ_pos : 0 < Real.sin (((n : ℝ) + 1) * θ) := by
    by_cases hpos : 0 < Real.sin (((n : ℝ) + 1) * θ')
    · simpa only [hθ_def, ite_eq_left hpos] using hpos
    · simp only [hθ_def, ite_eq_right hpos]
      have hneg : Real.sin (((n : ℝ) + 1) * θ') < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hsin_succ'
      have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hsin_two_pi_sub (n + 1), ← hcast]
      linarith
  have hr_eq : ‖z‖ = Real.sin ((n : ℝ) * θ) / Real.sin (((n : ℝ) + 1) * θ) := by
    by_cases hpos : 0 < Real.sin (((n : ℝ) + 1) * θ')
    · simpa only [hθ_def, ite_eq_left hpos] using hr_eq'
    · simp only [hθ_def, ite_eq_right hpos]
      have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsin_two_pi_sub n, hcast, hsin_two_pi_sub (n + 1), ← hcast, neg_div_neg_eq]
      exact hr_eq'
  have hf : f n θ = P := by
    by_cases hpos : 0 < Real.sin (((n : ℝ) + 1) * θ')
    · simpa only [hθ_def, ite_eq_left hpos] using hf'
    · simp only [hθ_def, ite_eq_right hpos, f_two_pi_sub]
      exact hf'
  have hsin_le : Real.sin (((n : ℝ) + 1) * θ) ≤ Real.sin ((n : ℝ) * θ) := by
    rw [hr_eq, one_le_div hsin_succ_pos] at hnorm
    exact hnorm
  rcases lt_or_gt_of_ne hθ_bounds.2.2 with hlt | hgt
  · exact Or.inr ⟨θ, ⟨hθ_bounds.1, hlt, hsin_le, hsin_succ_pos⟩, hf⟩
  · left
    apply nonpos_subset_A hn
    rw [← hf, f]
    have hsin_θ_neg : Real.sin θ < 0 := by
      have hpos : 0 < Real.sin (θ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_bounds.2.1])
      rw [Real.sin_sub_pi] at hpos
      linarith
    have hsin_n_pos : 0 < Real.sin ((n : ℝ) * θ) := lt_of_lt_of_le hsin_succ_pos hsin_le
    have hnum_neg : Real.sin ((n : ℝ) * θ) ^ n * Real.sin θ < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hsin_n_pos n) hsin_θ_neg
    have hden_pos : 0 < Real.sin (((n : ℝ) + 1) * θ) ^ (n + 1) :=
      pow_pos hsin_succ_pos (n + 1)
    exact le_of_lt (div_neg_of_neg_of_pos hnum_neg hden_pos)

private lemma exists_root_outside_of_mem_G {n : ℕ} {P : ℝ} (hP : P ∈ G n) :
    ∃ z : ℂ, z ^ (n + 1) - z ^ n + (P : ℂ) = 0 ∧ 1 ≤ ‖z‖ := by
  rcases hP with ⟨θ, ⟨hθ0, hθpi, hle, hpos⟩, hf⟩
  set r : ℝ := Real.sin ((n : ℝ) * θ) / Real.sin (((n : ℝ) + 1) * θ)
  have hr1 : 1 ≤ r := (one_le_div hpos).mpr hle
  have hr0 : 0 < r := by linarith
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
  refine ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
  · rw [polar_root_iff, polar_eq_iff_f hr0 hsin]
    exact ⟨hpos.ne', rfl, hf⟩
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hr0]
    exact hr1

/-- Lemma 3: For `n > 0`, `S_n` is the complement of `A ∪ G`. -/
theorem lemma_3 (n : ℕ) (hn : 0 < n) : S n = (A n ∪ G n)ᶜ := by
  ext P
  simp only [mem_compl_iff, mem_union]
  rw [← not_iff_not, not_not]
  simp only [S, mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨z, hroot, hnorm⟩
    by_cases him : z.im = 0
    · exact Or.inl (real_root_outside_iff.mp ⟨z, him, hroot, hnorm⟩)
    · exact nonreal_root_outside_mem_A_or_G hn him hroot hnorm
  · rintro (hA | hG)
    · obtain ⟨z, _, hroot, hnorm⟩ := real_root_outside_iff.mpr hA
      exact ⟨z, hroot, hnorm⟩
    · obtain ⟨z, hroot, hnorm⟩ := exists_root_outside_of_mem_G hG
      exact ⟨z, hroot, hnorm⟩

/-! ### Main Theorem and Introduction Remark -/

/-- Theorem (Section 1): For every non-negative integer `n`,
`S_n = {P | 0 < P < 2 sin(π / (4n + 2))}`. -/
theorem main_theorem (n : ℕ) :
    S n = {P : ℝ | 0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2))} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using main_theorem_zero
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [lemma_3 n hn, lemma_2 n hn]
    rcases Nat.even_or_odd n with heven | hodd
    · rw [lemma_1_even n hn heven]
      have hsin : Real.sin (Real.pi / (4 * (n : ℝ) + 2)) ≤ 1 := Real.sin_le_one _
      ext P
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith⟩, h2⟩⟩
    · rw [lemma_1_odd n hn hodd]
      ext P
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le]

/-- Pointwise form of the Main Theorem (Abstract / Section 1): all complex roots of
`z ^ (n + 1) - z ^ n + P = 0` lie in the open unit disk `‖z‖ < 1` if and only if
`0 < P < 2 sin(π / (4n + 2))`. -/
theorem roots_in_open_unit_disk_iff (n : ℕ) (P : ℝ) :
    (∀ z : ℂ, z ^ (n + 1) - z ^ n + (P : ℂ) = 0 → ‖z‖ < 1) ↔
      0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) := by
  have h := Set.ext_iff.mp (main_theorem n) P
  exact h

private lemma bernoulli_bound_lt_two_sin {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) <
      2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ]
    gcongr
    linarith
  have h2 : 1 / ((n : ℝ) + 1) < 2 / (2 * (n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsin : 2 / Real.pi * (Real.pi / (4 * (n : ℝ) + 2)) ≤
      Real.sin (Real.pi / (4 * (n : ℝ) + 2)) :=
    Real.mul_le_sin (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos])
  have h3 : 2 / (2 * (n : ℝ) + 1) =
      2 * (2 / Real.pi * (Real.pi / (4 * (n : ℝ) + 2))) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith

/-- Introduction remark (Section 1): For every `n > 0`, `S_n` strictly contains the
Bernoulli-runs interval `{P | 0 < P < n^n / (n + 1)^{n+1}}`. -/
theorem strict_superset_bernoulli_interval (n : ℕ) (hn : 0 < n) :
    {P : ℝ | 0 < P ∧ P < (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)} ⊂ S n := by
  rw [main_theorem]
  have hlt := bernoulli_bound_lt_two_sin hn
  refine ⟨fun P hP => ⟨hP.1, hP.2.trans hlt⟩, fun h => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) ∈
      {P : ℝ | 0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2))} :=
    ⟨by positivity, hlt⟩
  exact lt_irrefl _ (h hmem).2

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness showing that `S`, `B`, `G`, and `A` are all
nontrivially inhabited at small parameters (`n = 1` and `n = 2`). -/
theorem nonvacuity_witness :
    (1 / 2 : ℝ) ∈ S 1 ∧ (Real.pi / 3) ∈ B 1 ∧ (1 : ℝ) ∈ G 1 ∧
      (0 : ℝ) ∈ A 1 ∧ (2 : ℝ) ∈ A 2 := by
  have hsin6 : 2 * Real.sin (Real.pi / (4 * ((1 : ℕ) : ℝ) + 2)) = 1 := by
    have h1 : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
    rw [h1, Real.sin_pi_div_six]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [main_theorem 1]
    simp only [mem_ofPred_eq, hsin6]
    norm_num
  · have h23 : (((1 : ℕ) : ℝ) + 1) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    have h13 : ((1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 := by
      push_cast; ring
    refine ⟨by positivity, by linarith [Real.pi_pos], ?_, ?_⟩
    · rw [h23, h13, Real.sin_pi_sub]
    · rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]
      positivity
  · rw [lemma_2 1 (by norm_num)]
    simp only [mem_ofPred_eq, hsin6, le_refl]
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨-1, by norm_num, by norm_num⟩

/-! ### Bernoulli Runs Generating Function and Asymptotic Ratio (Section 1) -/

private lemma bernoulli_poly_recip (n : ℕ) (P u v : ℂ) (huv : u * v = 1) :
    u ^ (n + 1) * (1 - v + P * v ^ (n + 1)) = u ^ (n + 1) - u ^ n + P := by
  calc
    u ^ (n + 1) * (1 - v + P * v ^ (n + 1))
      = u ^ (n + 1) - u ^ n * (u * v) + P * (u * v) ^ (n + 1) := by
        rw [pow_succ u n, mul_pow]; ring
    _ = u ^ (n + 1) - u ^ n + P := by
        rw [huv, mul_one, one_pow, mul_one]

/-- Introduction remark (Section 1): via `z = 1 / s`, the denominator
`1 - s + (1 - p) * p ^ n * s ^ (n + 1)` of `F(s)` has no zeros in `‖s‖ ≤ 1` if and only if
`(1 - p) * p ^ n ∈ S n`. -/
theorem bernoulli_denom_ne_zero_iff (n : ℕ) (p : ℝ) :
    (∀ s : ℂ, ‖s‖ ≤ 1 → 1 - s + (((1 - p) * p ^ n : ℝ) : ℂ) * s ^ (n + 1) ≠ 0) ↔
      (1 - p) * p ^ n ∈ S n := by
  constructor
  · intro hs z hz
    by_contra! hnorm
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hnorm
      norm_num at hnorm
    have hs1 : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hnorm
    apply hs z⁻¹ hs1
    have hmul := bernoulli_poly_recip n (((1 - p) * p ^ n : ℝ) : ℂ) z z⁻¹
      (mul_inv_cancel₀ hz0)
    rw [hz] at hmul
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h (pow_ne_zero (n + 1) hz0)
    · exact h
  · intro hP s hs hzero
    by_cases hs0 : s = 0
    · rw [hs0] at hzero
      norm_num at hzero
    · have hz_norm : 1 ≤ ‖s⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr hs0)).mpr hs
      have hmul := bernoulli_poly_recip n (((1 - p) * p ^ n : ℝ) : ℂ) s⁻¹ s
        (inv_mul_cancel₀ hs0)
      rw [hzero, mul_zero] at hmul
      exact not_lt_of_ge hz_norm (hP s⁻¹ hmul.symm)

/-- Introduction remark (Section 1): for `0 < p < 1`, `(1 - p) * p ^ n ∈ S n`. -/
theorem bernoulli_param_mem_S (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * p ^ n ∈ S n := by
  rw [main_theorem]
  refine ⟨mul_pos (sub_pos.mpr hp1) (pow_pos hp0 n), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, zero_add, Real.sin_pi_div_two, mul_one, pow_zero]
    linarith
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set a : ℝ := ((n : ℝ) + 1) * (1 - p)
    set b : ℝ := ((n : ℝ) + 1) / (n : ℝ) * p
    have ha_le : a ≤ Real.exp (a - 1) := by simpa using Real.add_one_le_exp (a - 1)
    have hb_le : b ≤ Real.exp (b - 1) := by simpa using Real.add_one_le_exp (b - 1)
    have hb_nonneg : 0 ≤ b := by positivity
    have hbn_le : b ^ n ≤ Real.exp ((n : ℝ) * (b - 1)) := by
      calc
        b ^ n ≤ Real.exp (b - 1) ^ n := pow_le_pow_left₀ hb_nonneg hb_le n
        _ = Real.exp ((n : ℝ) * (b - 1)) := by rw [← Real.exp_nat_mul]
    have hab_exp : a - 1 + (n : ℝ) * (b - 1) = 0 := by
      dsimp only [a, b]
      field_simp [hn_pos.ne']
      ring
    have hab_le : a * b ^ n ≤ 1 := by
      calc
        a * b ^ n ≤ Real.exp (a - 1) * Real.exp ((n : ℝ) * (b - 1)) :=
          mul_le_mul ha_le hbn_le (pow_nonneg hb_nonneg n) (Real.exp_pos _).le
        _ = Real.exp (a - 1 + (n : ℝ) * (b - 1)) := by rw [← Real.exp_add]
        _ = 1 := by rw [hab_exp, Real.exp_zero]
    have h_id : (1 - p) * p ^ n =
        ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) * (a * b ^ n) := by
      dsimp only [a, b]
      rw [mul_pow, div_pow, pow_succ ((n : ℝ) + 1) n]
      field_simp [hn_pos.ne', hn1_pos.ne']
    have hle_bernoulli : (1 - p) * p ^ n ≤ (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) := by
      rw [h_id]
      exact mul_le_of_le_one_right (by positivity) hab_le
    exact hle_bernoulli.trans_lt (bernoulli_bound_lt_two_sin hn)

/-- Introduction remark (Section 1): for `0 < p < 1`, the Bernoulli-runs generating function
denominator `1 - s + (1 - p) * p ^ n * s ^ (n + 1)` has no zeros for `‖s‖ ≤ 1`. -/
theorem bernoulli_denom_ne_zero (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (s : ℂ) (hs : ‖s‖ ≤ 1) :
    1 - s + (((1 - p) * p ^ n : ℝ) : ℂ) * s ^ (n + 1) ≠ 0 :=
  (bernoulli_denom_ne_zero_iff n p).mpr (bernoulli_param_mem_S n hp0 hp1) s hs

private lemma tendsto_one_add_inv_pow_exp :
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) := by
  have h_inv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_lower_arg : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h_inv_nat) (by norm_num)
    rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  have h_lower : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (Real.exp 1)) :=
    Real.continuous_exp.continuousAt.tendsto.comp h_lower_arg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 1 - 1 / ((n : ℝ) + 1) ≤ Real.exp (-1 / ((n : ℝ) + 1)) := by
      rw [neg_div]
      linarith [Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))]
    have h2 : Real.exp (1 / ((n : ℝ) + 1)) ≤ 1 + 1 / (n : ℝ) := by
      have hsub : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      have hpos : 0 < (n : ℝ) / ((n : ℝ) + 1) := by positivity
      have hexp_inv : (Real.exp (-1 / ((n : ℝ) + 1)))⁻¹ = Real.exp (1 / ((n : ℝ) + 1)) := by
        rw [← Real.exp_neg]
        congr 1
        ring
      have hinv : (Real.exp (-1 / ((n : ℝ) + 1)))⁻¹ ≤ ((n : ℝ) / ((n : ℝ) + 1))⁻¹ :=
        inv_anti₀ hpos (hsub ▸ h1)
      rw [hexp_inv, inv_div] at hinv
      have hdiv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      exact hdiv ▸ hinv
    calc
      Real.exp ((n : ℝ) / ((n : ℝ) + 1))
        = Real.exp (1 / ((n : ℝ) + 1)) ^ n := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ (1 + 1 / (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (n : ℝ))
    calc
      (1 + 1 / (n : ℝ)) ^ n
        ≤ Real.exp (1 / (n : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne']

/-- Introduction remark (Section 1): as `n → ∞`, the ratio of the length of `S_n` to the
length of `{P | 0 < P < n^n / (n + 1)^{n+1}}` converges to `π * exp 1 / 2` (`≈ 4.27`). -/
theorem length_ratio_tendsto :
    Tendsto
      (fun n : ℕ =>
        (2 * Real.sin (Real.pi / (4 * (n : ℝ) + 2))) /
          ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)))
      atTop (𝓝 (Real.pi * Real.exp 1 / 2)) := by
  have h_sin_slope : Tendsto (fun t : ℝ => t⁻¹ * Real.sin t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.sin_zero, Real.cos_zero] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have h_arg : Tendsto (fun n : ℕ => Real.pi / (4 * (n : ℝ) + 2)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hden : Tendsto (fun n : ℕ => 4 * (n : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hden
    · exact Eventually.of_forall fun n => div_ne_zero Real.pi_ne_zero (by positivity)
  have h_sinc :
      Tendsto (fun n : ℕ => Real.sin (Real.pi / (4 * (n : ℝ) + 2)) /
        (Real.pi / (4 * (n : ℝ) + 2))) atTop (𝓝 1) := by
    refine (h_sin_slope.comp h_arg).congr fun n => ?_
    simp [div_eq_inv_mul]
  have h_inv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_lin :
      Tendsto (fun n : ℕ => Real.pi * ((n : ℝ) + 1) / (4 * (n : ℝ) + 2))
        atTop (𝓝 (Real.pi / 4)) := by
    have h1 : Tendsto (fun n : ℕ => Real.pi * (1 + 1 / (n : ℝ)) / (4 + 2 * (1 / (n : ℝ))))
        atTop (𝓝 (Real.pi * (1 + 0) / (4 + 2 * 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add h_inv_nat)).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv_nat)) (by norm_num)
    rw [show Real.pi * (1 + 0) / (4 + 2 * 0) = Real.pi / 4 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  have h_prod :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul h_sinc).mul (h_lin.mul tendsto_one_add_inv_pow_exp)
  have h_lim : 2 * 1 * (Real.pi / 4 * Real.exp 1) = Real.pi * Real.exp 1 / 2 := by ring
  rw [h_lim] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1n : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [h1n, div_pow, pow_succ ((n : ℝ) + 1) n]
  field_simp [hn_pos.ne', hpi]

/-- Boundary counterexample for the printed range `0 ≤ 2j < 2n` in Section 2,
Proof of Lemma 2(c), eq. (8): at `n = 2, j = 1`, `2 * j < 2 * n` holds yet
`leftEndpoint 2 1 = π ∉ B 2`. -/
theorem leftEndpoint_two_one_not_mem_B : leftEndpoint 2 1 ∉ B 2 := by
  intro h
  have hpi : leftEndpoint 2 1 = Real.pi := by
    unfold leftEndpoint
    norm_num
  exact lt_irrefl Real.pi (hpi ▸ h.2.1)

end Papers.goldman_zeros_certain_polynomials_1959
