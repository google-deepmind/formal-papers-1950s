/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Complex.Basic

public section

namespace Papers.hoffman_taussky_normal_matrices_1954

open Matrix Polynomial Finset
open scoped Matrix ComplexOrder

/-!
# A Characterization of Normal Matrices (Hoffman & Taussky, 1954)

We formalize Theorems 1, 2, 3, and 4 and the accompanying counterexamples from
Alan J. Hoffman and Olga Taussky, *A Characterization of Normal Matrices*,
Journal of Research of the National Bureau of Standards, Vol. 52, No. 1,
January 1954, Research Paper 2467.
-/

/-! ## Section 1: Basic Normal Matrix & Unitary Invariance Properties -/

/-- A complex square matrix is normal (`IsStarNormal`) iff `A * Aᴴ = Aᴴ * A`. -/
public lemma isStarNormal_iff_mul_conjTranspose_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStarNormal A ↔ A * Aᴴ = Aᴴ * A := by
  constructor
  · intro h
    exact h.star_comm_self.symm
  · intro h
    exact ⟨h.symm⟩

/-- Every diagonal complex matrix is normal. -/
public lemma isStarNormal_of_isDiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsDiag) : IsStarNormal A := by
  rw [isStarNormal_iff_mul_conjTranspose_eq, ← hA.diagonal_diag,
    diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- Unitary similarity preserves normality of a complex matrix. -/
public lemma isStarNormal_iff_unitary_conj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    IsStarNormal (U.1ᴴ * A * U.1) ↔ IsStarNormal A := by
  rw [isStarNormal_iff_mul_conjTranspose_eq, isStarNormal_iff_mul_conjTranspose_eq]
  have hU1 : U.1 * U.1ᴴ = 1 := U.2.2
  have hconj : (U.1ᴴ * A * U.1)ᴴ = U.1ᴴ * Aᴴ * U.1 := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj]
  have hlhs : U.1ᴴ * A * U.1 * (U.1ᴴ * Aᴴ * U.1) = U.1ᴴ * (A * Aᴴ) * U.1 := by
    calc U.1ᴴ * A * U.1 * (U.1ᴴ * Aᴴ * U.1)
        = U.1ᴴ * A * (U.1 * U.1ᴴ) * Aᴴ * U.1 := by simp [Matrix.mul_assoc]
      _ = U.1ᴴ * (A * Aᴴ) * U.1 := by rw [hU1]; simp [Matrix.mul_assoc]
  have hrhs : U.1ᴴ * Aᴴ * U.1 * (U.1ᴴ * A * U.1) = U.1ᴴ * (Aᴴ * A) * U.1 := by
    calc U.1ᴴ * Aᴴ * U.1 * (U.1ᴴ * A * U.1)
        = U.1ᴴ * Aᴴ * (U.1 * U.1ᴴ) * A * U.1 := by simp [Matrix.mul_assoc]
      _ = U.1ᴴ * (Aᴴ * A) * U.1 := by rw [hU1]; simp [Matrix.mul_assoc]
  rw [hlhs, hrhs]
  constructor
  · intro h
    have h' : U.1 * (U.1ᴴ * (A * Aᴴ) * U.1) * U.1ᴴ = U.1 * (U.1ᴴ * (Aᴴ * A) * U.1) * U.1ᴴ := by
      rw [h]
    calc A * Aᴴ
        = (U.1 * U.1ᴴ) * (A * Aᴴ) * (U.1 * U.1ᴴ) := by rw [hU1]; simp
      _ = U.1 * (U.1ᴴ * (A * Aᴴ) * U.1) * U.1ᴴ := by simp [Matrix.mul_assoc]
      _ = U.1 * (U.1ᴴ * (Aᴴ * A) * U.1) * U.1ᴴ := h'
      _ = (U.1 * U.1ᴴ) * (Aᴴ * A) * (U.1 * U.1ᴴ) := by simp [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU1]; simp
  · intro h
    rw [h]

/-- Unitary similarity preserves the characteristic polynomial. -/
public lemma charpoly_unitary_conj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U.1ᴴ * A * U.1).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hU : U.1 * U.1ᴴ = 1 := U.2.2
  rw [hU, Matrix.one_mul]

/-- Unitary conjugation commutes with linear polynomials in `A` and `Aᴴ`. -/
public lemma unitary_conj_linear_poly {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : ℂ) :
    U.1ᴴ * (a • A + b • Aᴴ) * U.1 =
      a • (U.1ᴴ * A * U.1) + b • (U.1ᴴ * A * U.1)ᴴ := by
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Unitary conjugation commutes with quadratic polynomials in `A` and `Aᴴ`. -/
public lemma unitary_conj_quad_poly {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℂ) :
    U.1ᴴ * (a₁ • A ^ 2 + a₂ • Aᴴ ^ 2 + b₁ • (A * Aᴴ) + b₂ • (Aᴴ * A) + c₁ • A + c₂ • Aᴴ) * U.1 =
      a₁ • (U.1ᴴ * A * U.1) ^ 2 + a₂ • (U.1ᴴ * A * U.1)ᴴ ^ 2 +
      b₁ • ((U.1ᴴ * A * U.1) * (U.1ᴴ * A * U.1)ᴴ) +
      b₂ • ((U.1ᴴ * A * U.1)ᴴ * (U.1ᴴ * A * U.1)) +
      c₁ • (U.1ᴴ * A * U.1) + c₂ • (U.1ᴴ * A * U.1)ᴴ := by
  have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hUU' : ∀ X : Matrix (Fin n) (Fin n) ℂ, U.1 * (U.1ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  simp only [sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hUU']

/-! ## Section 2: Schur Triangularization with Prescribed Eigenvalue Ordering -/

/-- A root of `A.charpoly` has a unit eigenvector in `EuclideanSpace ℂ (Fin (n + 1))`. -/
private lemma exists_unit_eigenvector_of_charpoly_root {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (μ : ℂ)
    (hμ : A.charpoly.IsRoot μ) :
    ∃ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 ∧ A *ᵥ v.ofLp = μ • v.ofLp := by
  have hdet : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A).det = 0 := by
    have h1 : A.charpoly.eval μ = 0 := hμ
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det] at h1
    convert h1 using 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, hij]
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAw : A *ᵥ w = μ • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw.symm
  let u : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 w
  have hu : u ≠ 0 := by
    intro h
    exact hw0 (congrArg WithLp.ofLp h)
  refine ⟨(‖u‖ : ℂ)⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hAw, smul_comm]

/-- Any unit vector in `EuclideanSpace ℂ (Fin (n + 1))` can be extended to the first
column of a unitary matrix. -/
private lemma exists_unitary_first_col {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∀ i : Fin (n + 1), U.1 i 0 = v.ofLp i := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Submodule.span ℂ {v}
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hfinS : Module.finrank ℂ S = 1 := finrank_span_singleton hv0
  have hfinE : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = n + 1 := by
    simp
  have hfinOrth : Module.finrank ℂ Sᗮ = n := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    omega
  let w : OrthonormalBasis (Fin n) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hfinOrth)
  let b : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    Fin.cons v (fun j => (w j : EuclideanSpace ℂ (Fin (n + 1))))
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro j k
    refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun k' => ?_) k
    · simp [b, inner_self_eq_norm_sq_to_K, hv]
    · simp only [b, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k').symm, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) (w k').2
    · simp only [b, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span rfl) (w j').2
    · simp only [b, Fin.cons_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp w.orthonormal j' k'
  let Umat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => (b j).ofLp i
  have hU : Umat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Umat, Matrix.one_apply]
    have hinner : inner ℂ (b j) (b k) = ∑ i : Fin (n + 1), star ((b j).ofLp i) * (b k).ofLp i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← hinner]
    exact orthonormal_iff_ite.mp hb j k
  exact ⟨⟨Umat, hU⟩, fun i => by simp [Umat, b]⟩

/-- If the first column of a unitary matrix `U` is an eigenvector of `A` with eigenvalue `μ`,
then `Uᴴ * A * U` has `(0, 0)` entry `μ` and zeros below it in column `0`. -/
private lemma unitary_conj_first_col_of_eigenvector {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (μ : ℂ)
    (heig : A *ᵥ (fun i => U.1 i 0) = μ • (fun i => U.1 i 0)) :
    (U.1ᴴ * A * U.1) 0 0 = μ ∧
    ∀ i : Fin n, (U.1ᴴ * A * U.1) i.succ 0 = 0 := by
  have hU : U.1ᴴ * U.1 = 1 := U.2.1
  have hcol : ∀ i : Fin (n + 1),
      (U.1ᴴ * A * U.1) i 0 = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by
    intro i
    have hAU : ∀ k, (A * U.1) k 0 = μ * U.1 k 0 := fun k => by
      have := congr_fun heig k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    calc (U.1ᴴ * A * U.1) i 0
        = (U.1ᴴ * (A * U.1)) i 0 := by rw [Matrix.mul_assoc]
      _ = ∑ k, U.1ᴴ i k * (A * U.1) k 0 := by rw [Matrix.mul_apply]
      _ = ∑ k, U.1ᴴ i k * (μ * U.1 k 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hAU k]
      _ = μ * ∑ k, U.1ᴴ i k * U.1 k 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = μ * (U.1ᴴ * U.1) i 0 := by rw [Matrix.mul_apply]
      _ = μ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 := by rw [hU]
  constructor
  · rw [hcol 0, Matrix.one_apply_eq, mul_one]
  · intro i
    rw [hcol i.succ, Matrix.one_apply_ne (Fin.succ_ne_zero i), mul_zero]

/-- If the first column of `M` is zero below the diagonal, then `M.charpoly` factors
as `(X - C (M 0 0))` times the characteristic polynomial of the trailing principal submatrix. -/
private lemma charpoly_submatrix_succ_of_first_col_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hcol : ∀ i : Fin n, M i.succ 0 = 0) :
    M.charpoly =
      (X - C (M 0 0)) * (M.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero : ∑ i : Fin n, (-1) ^ (i.succ : ℕ) * charmatrix M i.succ 0 *
      ((charmatrix M).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [charmatrix_apply_ne M i.succ 0 (Fin.succ_ne_zero i), hcol i, map_zero, neg_zero,
      mul_zero, zero_mul]
  rw [hzero, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [charmatrix_apply_eq]
  · have hne : i.succ ≠ j.succ := by simpa using hij
    simp [charmatrix_apply_ne, hij, hne]

/-- Schur triangularization with prescribed diagonal ordering: if `A.charpoly` splits as
`∏ i, (X - C (α i))`, there is a unitary matrix `U` such that `Uᴴ * A * U` is upper
triangular with diagonal entries `α i` in order. -/
public lemma exists_unitary_upperTriangular_with_diag {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → ℂ)
    (hchar : A.charpoly = ∏ i : Fin n, (X - C (α i))) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U.1ᴴ * A * U.1).IsUpperTriangular ∧
      ∀ i : Fin n, (U.1ᴴ * A * U.1) i i = α i := by
  induction n with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro i _ _
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    have hroot : A.charpoly.IsRoot (α 0) := by
      rw [Polynomial.IsRoot, hchar, Polynomial.eval_prod, Fin.prod_univ_succ]
      simp
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_of_charpoly_root A (α 0) hroot
    obtain ⟨U₁, hU₁_col⟩ := exists_unitary_first_col v hv_norm
    have hU₁_eig : A *ᵥ (fun i => U₁.1 i 0) = α 0 • (fun i => U₁.1 i 0) := by
      have hfun : (fun i => U₁.1 i 0) = v.ofLp := funext hU₁_col
      rw [hfun, hv_eig]
    obtain ⟨hM00, hMcol⟩ := unitary_conj_first_col_of_eigenvector A U₁ (α 0) hU₁_eig
    set M := U₁.1ᴴ * A * U₁.1
    set B := M.submatrix Fin.succ Fin.succ
    have hBchar : B.charpoly = ∏ i : Fin n, (X - C (α i.succ)) := by
      have hMchar : M.charpoly = (X - C (α 0)) * B.charpoly := by
        rw [← hM00]
        exact charpoly_submatrix_succ_of_first_col_zero M hMcol
      have hMchar2 : M.charpoly = (X - C (α 0)) * ∏ i : Fin n, (X - C (α i.succ)) := by
        rw [charpoly_unitary_conj, hchar, Fin.prod_univ_succ]
      exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (α 0)) (hMchar.symm.trans hMchar2)
    obtain ⟨U₂, hU₂_tri, hU₂_diag⟩ := ih B (fun i => α i.succ) hBchar
    let Vm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => U₂.1 i' j') j) i
    have hVm00 : Vm 0 0 = 1 := rfl
    have hVm0s : ∀ j : Fin n, Vm 0 j.succ = 0 := fun _ => rfl
    have hVms0 : ∀ i : Fin n, Vm i.succ 0 = 0 := fun _ => rfl
    have hVmss : ∀ i j : Fin n, Vm i.succ j.succ = U₂.1 i j := fun _ _ => rfl
    have hVmh00 : Vmᴴ 0 0 = 1 := by simp [Matrix.conjTranspose_apply, hVm00]
    have hVmh0s : ∀ j : Fin n, Vmᴴ 0 j.succ = 0 := fun j => by
      simp [Matrix.conjTranspose_apply, hVms0]
    have hVmhs0 : ∀ i : Fin n, Vmᴴ i.succ 0 = 0 := fun i => by
      simp [Matrix.conjTranspose_apply, hVm0s]
    have hVmhss : ∀ i j : Fin n, Vmᴴ i.succ j.succ = U₂.1ᴴ i j := fun i j => by
      simp [Matrix.conjTranspose_apply, hVmss]
    have hVm_unitary : Vm ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm00, hVm0s]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm00, hVm0s, hVms0,
          Ne.symm (Fin.succ_ne_zero _)]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm00, hVm0s, hVms0, Fin.succ_ne_zero]
      · have hU₂u : U₂.1 * U₂.1ᴴ = 1 := U₂.2.2
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, hVms0, hVmh0s, mul_zero, zero_add,
          hVmss, hVmhss]
        rw [← Matrix.mul_apply, hU₂u]
        simp [Matrix.one_apply]
    let V : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨Vm, hVm_unitary⟩
    let U : Matrix.unitaryGroup (Fin (n + 1)) ℂ := U₁ * V
    have hUeq : U.1ᴴ * A * U.1 = Vmᴴ * (M * Vm) := by
      change (U₁.1 * Vm)ᴴ * A * (U₁.1 * Vm) = Vmᴴ * (M * Vm)
      simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hMV00 : (M * Vm) 0 0 = α 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm00, hVms0, hM00]
    have hMVs0 : ∀ i' : Fin n, (M * Vm) i'.succ 0 = 0 := fun i' => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm00, hVms0, hMcol]
    have hMVss : ∀ i' j' : Fin n, (M * Vm) i'.succ j'.succ = (B * U₂.1) i' j' := fun i' j' => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hVm0s, hVmss, B, Matrix.submatrix_apply]
    have hN00 : (Vmᴴ * (M * Vm)) 0 0 = α 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [hVmh00, hVmh0s, hMV00, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    have hNs0 : ∀ i' : Fin n, (Vmᴴ * (M * Vm)) i'.succ 0 = 0 := fun i' => by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [hVmhs0, hMVs0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    have hNss : ∀ i' j' : Fin n, (Vmᴴ * (M * Vm)) i'.succ j'.succ = (U₂.1ᴴ * B * U₂.1) i' j' :=
      fun i' j' => by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [hVmhs0, zero_mul, zero_add, hVmhss, hMVss]
        rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine ⟨U, ?_, ?_⟩
    · rw [hUeq]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hij
        exact absurd hij (Fin.not_lt_zero j)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          exact hNs0 i'
        · intro hij
          rw [hNss]
          exact hU₂_tri (Fin.succ_lt_succ_iff.mp hij)
    · rw [hUeq]
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hN00
      · rw [hNss]
        exact hU₂_diag i'

/-! ## Section 3: Trace, Characteristic Polynomial, and Rearrangement Lemmas -/

/-- For an upper triangular matrix `A`, the diagonal entries of `A ^ 2` are `A i i ^ 2`. -/
private lemma diag_sq_of_isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (i : Fin n) :
    (A ^ 2) i i = A i i ^ 2 := by
  rw [sq, sq, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [hA h]
    · simp [hA h]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For an upper triangular matrix `A`, the diagonal entries of `Aᴴ ^ 2` are `star (A i i) ^ 2`. -/
private lemma diag_conjTranspose_sq_of_isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (i : Fin n) :
    (Aᴴ ^ 2) i i = star (A i i) ^ 2 := by
  rw [sq, ← Matrix.conjTranspose_mul, ← sq, Matrix.conjTranspose_apply,
    diag_sq_of_isUpperTriangular hA i, star_pow]

/-- The trace of a matrix equals the sum of its eigenvalues (counted with multiplicity). -/
public lemma trace_eq_sum_eigenvalues {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (γ : Fin n → ℂ)
    (hchar : M.charpoly = ∏ i : Fin n, (X - C (γ i))) :
    M.trace = ∑ i : Fin n, γ i := by
  obtain ⟨U, _, hdiag⟩ := exists_unitary_upperTriangular_with_diag M γ hchar
  have hU : U.1 * U.1ᴴ = 1 := U.2.2
  have htr : (U.1ᴴ * M * U.1).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [← htr]
  simp [Matrix.trace, hdiag]

/-- The trace of `M ^ 2` equals the sum of the squares of the eigenvalues of `M`. -/
public lemma trace_sq_eq_sum_sq_eigenvalues {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (γ : Fin n → ℂ)
    (hchar : M.charpoly = ∏ i : Fin n, (X - C (γ i))) :
    (M ^ 2).trace = ∑ i : Fin n, γ i ^ 2 := by
  obtain ⟨U, hU_tri, hU_diag⟩ := exists_unitary_upperTriangular_with_diag M γ hchar
  have hU : U.1 * U.1ᴴ = 1 := U.2.2
  have hsq : (U.1ᴴ * M * U.1) ^ 2 = U.1ᴴ * M ^ 2 * U.1 := by
    simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU, Matrix.one_mul]
  calc (M ^ 2).trace
      = (U.1ᴴ * M ^ 2 * U.1).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = ((U.1ᴴ * M * U.1) ^ 2).trace := by rw [hsq]
    _ = ∑ i : Fin n, ((U.1ᴴ * M * U.1) ^ 2) i i := rfl
    _ = ∑ i : Fin n, γ i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diag_sq_of_isUpperTriangular hU_tri i, hU_diag i]

/-- Scaling a matrix scales all of its eigenvalues. -/
private lemma charpoly_smul_eq_prod {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (γ : Fin n → ℂ) (s : ℂ)
    (hchar : M.charpoly = ∏ i : Fin n, (X - C (γ i))) :
    (s • M).charpoly = ∏ i : Fin n, (X - C (s * γ i)) := by
  obtain ⟨U, hU_tri, hU_diag⟩ := exists_unitary_upperTriangular_with_diag M γ hchar
  rw [← charpoly_unitary_conj (s • M) U]
  have hsmul : U.1ᴴ * (s • M) * U.1 = s • (U.1ᴴ * M * U.1) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, Matrix.charpoly]
  have hcharm : (s • (U.1ᴴ * M * U.1)).charmatrix.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, Matrix.scalar_apply, hne, hU_tri hij]
  rw [Matrix.det_of_isUpperTriangular hcharm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.charmatrix_apply_eq, hU_diag i]

/-- The trace of `A * Aᴴ` is the sum of squared moduli of all entries of `A`. -/
private lemma trace_mul_conjTranspose_eq_sum_norm_sq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * Aᴴ).trace = ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Rearrangement inequality (paper eq. (8), special case of Hardy–Littlewood–Pólya Thm 368):
for any real vector `x` and permutation `P`, `∑ i, x i * x (P i) ≤ ∑ i, x i ^ 2`. -/
public lemma sum_mul_perm_le_sum_sq {n : ℕ} (x : Fin n → ℝ) (P : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, x i * x (P i) ≤ ∑ i : Fin n, x i ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin n, (x i - x (P i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∑ i : Fin n, (x i - x (P i)) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - 2 * (∑ i : Fin n, x i * x (P i)) + (∑ i : Fin n, x (P i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i : Fin n, x (P i) ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Equiv.sum_comp P (fun i => x i ^ 2)
  linarith

/-- Complex permutation inequality: `Re (∑ i, α i * star (α (P i))) ≤ ∑ i, ‖α i‖ ^ 2`. -/
private lemma re_sum_mul_conj_perm_le {n : ℕ} (α : Fin n → ℂ) (P : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, α i * star (α (P i))).re ≤ ∑ i : Fin n, ‖α i‖ ^ 2 := by
  calc (∑ i : Fin n, α i * star (α (P i))).re
      = ∑ i : Fin n, (α i * star (α (P i))).re := by simp
    _ ≤ ∑ i : Fin n, ‖α i * star (α (P i))‖ :=
        Finset.sum_le_sum fun i _ => Complex.re_le_norm _
    _ = ∑ i : Fin n, ‖α i‖ * ‖α (P i)‖ := by
        simp only [norm_mul, norm_star]
    _ ≤ ∑ i : Fin n, ‖α i‖ ^ 2 :=
        sum_mul_perm_le_sum_sq (fun i => ‖α i‖) P

/-- Core criterion for Theorems 1–3: if `trace (A * Aᴴ) = ∑ i, A i i * star (A (P i) (P i))`,
then `A` is diagonal. -/
private lemma isDiag_of_trace_mul_conjTranspose_eq_sum_diag_perm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (P : Equiv.Perm (Fin n))
    (htr : (A * Aᴴ).trace = ∑ i : Fin n, A i i * star (A (P i) (P i))) :
    A.IsDiag := by
  have hre : (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) =
      (∑ i : Fin n, A i i * star (A (P i) (P i))).re := by
    have h1 := congrArg Complex.re htr
    rw [trace_mul_conjTranspose_eq_sum_norm_sq] at h1
    simpa only [Complex.re_sum, Complex.ofReal_re] using h1
  have hle : ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ ∑ i : Fin n, ‖A i i‖ ^ 2 := by
    rw [hre]
    exact re_sum_mul_conj_perm_le (fun i => A i i) P
  have hsplit : ∀ k : Fin n, ∑ l : Fin n, ‖A k l‖ ^ 2 =
      ‖A k k‖ ^ 2 + ∑ l ∈ univ.erase k, ‖A k l‖ ^ 2 := fun k =>
    (Finset.add_sum_erase univ (fun l => ‖A k l‖ ^ 2) (Finset.mem_univ k)).symm
  have hsum : ∑ k : Fin n, ∑ l ∈ univ.erase k, ‖A k l‖ ^ 2 ≤ 0 := by
    simp_rw [hsplit, Finset.sum_add_distrib] at hle
    linarith
  have hnonneg : ∀ k : Fin n, 0 ≤ ∑ l ∈ univ.erase k, ‖A k l‖ ^ 2 := fun k =>
    Finset.sum_nonneg fun l _ => sq_nonneg _
  intro i j hij
  have hi_le : ∑ l ∈ univ.erase i, ‖A i l‖ ^ 2 ≤ 0 := by
    have h1 : ∑ l ∈ univ.erase i, ‖A i l‖ ^ 2 ≤
        ∑ k : Fin n, ∑ l ∈ univ.erase k, ‖A k l‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)
    linarith
  have hij_le : ‖A i j‖ ^ 2 ≤ 0 := by
    have h1 : ‖A i j‖ ^ 2 ≤ ∑ l ∈ univ.erase i, ‖A i l‖ ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖A i l‖)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    linarith
  have hij_eq : ‖A i j‖ ^ 2 = 0 := le_antisymm hij_le (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij_eq)

/-! ## Section 4: Theorems 1, 2, and 3 -/

/-- **Theorem 1** (Hoffman & Taussky, 1954): If `α₁, ..., αₙ` are the eigenvalues of `A`,
`α, β ∈ ℂ` are both nonzero, and the eigenvalues of `α • A + β • Aᴴ` are
`α * αᵢ + β * star (α_{P i})` for a permutation `P`, then `A` is normal. -/
public theorem theorem_1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n → ℂ) (P : Equiv.Perm (Fin n)) (a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : A.charpoly = ∏ i : Fin n, (X - C (α i)))
    (hlin : (a • A + b • Aᴴ).charpoly =
      ∏ i : Fin n, (X - C (a * α i + b * star (α (P i))))) :
    IsStarNormal A := by
  obtain ⟨U, hBtri, hBdiag⟩ := exists_unitary_upperTriangular_with_diag A α hA
  set B := U.1ᴴ * A * U.1
  rw [← isStarNormal_iff_unitary_conj A U]
  apply isStarNormal_of_isDiag
  apply isDiag_of_trace_mul_conjTranspose_eq_sum_diag_perm B P
  have hlinB : (a • B + b • Bᴴ).charpoly =
      ∏ i : Fin n, (X - C (a * α i + b * star (α (P i)))) := by
    rw [← unitary_conj_linear_poly A U a b, charpoly_unitary_conj, hlin]
  have htr1 : ((a • B + b • Bᴴ) ^ 2).trace =
      a ^ 2 * (∑ i : Fin n, α i ^ 2) +
      2 * a * b * (∑ i : Fin n, α i * star (α (P i))) +
      b ^ 2 * (∑ i : Fin n, star (α i) ^ 2) := by
    rw [trace_sq_eq_sum_sq_eigenvalues (a • B + b • Bᴴ) _ hlinB]
    have hperm : ∑ i : Fin n, star (α (P i)) ^ 2 = ∑ i : Fin n, star (α i) ^ 2 :=
      Equiv.sum_comp P (fun i => star (α i) ^ 2)
    rw [← hperm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsq : (a • B + b • Bᴴ) ^ 2 =
      a ^ 2 • B ^ 2 + (a * b) • (B * Bᴴ) + (a * b) • (Bᴴ * B) + b ^ 2 • Bᴴ ^ 2 := by
    simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm b a]
    abel
  have htrB2 : (B ^ 2).trace = ∑ i : Fin n, α i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_sq_of_isUpperTriangular hBtri i, hBdiag i]
  have htrBh2 : (Bᴴ ^ 2).trace = ∑ i : Fin n, star (α i) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_conjTranspose_sq_of_isUpperTriangular hBtri i, hBdiag i]
  have htr2 : ((a • B + b • Bᴴ) ^ 2).trace =
      a ^ 2 * (∑ i : Fin n, α i ^ 2) +
      2 * a * b * (B * Bᴴ).trace +
      b ^ 2 * (∑ i : Fin n, star (α i) ^ 2) := by
    rw [hsq]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrB2, htrBh2,
      Matrix.trace_mul_comm Bᴴ B]
    ring
  have h2ab : (2 : ℂ) * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have htr_eq : (B * Bᴴ).trace = ∑ i : Fin n, α i * star (α (P i)) :=
    mul_left_cancel₀ h2ab (by linear_combination htr2.symm.trans htr1)
  rw [htr_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hBdiag i, hBdiag (P i)]

/-- **Theorem 2** (Hoffman & Taussky, 1954): If `α₁, ..., αₙ` are the eigenvalues of `A`
and the eigenvalues of `A * Aᴴ` are `αᵢ * star (α_{P i})` for a permutation `P`,
then `A` is normal. -/
public theorem theorem_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n → ℂ) (P : Equiv.Perm (Fin n))
    (hA : A.charpoly = ∏ i : Fin n, (X - C (α i)))
    (hprod : (A * Aᴴ).charpoly =
      ∏ i : Fin n, (X - C (α i * star (α (P i))))) :
    IsStarNormal A := by
  obtain ⟨U, _, hdiag⟩ := exists_unitary_upperTriangular_with_diag A α hA
  set B := U.1ᴴ * A * U.1
  rw [← isStarNormal_iff_unitary_conj A U]
  apply isStarNormal_of_isDiag
  apply isDiag_of_trace_mul_conjTranspose_eq_sum_diag_perm B P
  have hBB : B * Bᴴ = U.1ᴴ * (A * Aᴴ) * U.1 := by
    have hU1 : U.1 * U.1ᴴ = 1 := U.2.2
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU1, Matrix.one_mul]
  have hchar : (B * Bᴴ).charpoly = ∏ i : Fin n, (X - C (α i * star (α (P i)))) := by
    rw [hBB, charpoly_unitary_conj, hprod]
  rw [trace_eq_sum_eigenvalues (B * Bᴴ) (fun i => α i * star (α (P i))) hchar]
  exact Finset.sum_congr rfl fun i _ => by rw [hdiag i, hdiag (P i)]

/-- **Theorem 3** (Hoffman & Taussky, 1954): If `α₁, ..., αₙ` are the eigenvalues of `A`,
`c₁ + c₂ ≠ 0`, and the eigenvalues of
`a₁ • A + a₂ • Aᴴ + b₁ • A ^ 2 + b₂ • Aᴴ ^ 2 + c₁ • (A * Aᴴ) + c₂ • (Aᴴ * A)`
are `a₁ * αᵢ + a₂ * star (α_{P i}) + b₁ * αᵢ ^ 2 + b₂ * star (α_{P i}) ^ 2 +
(c₁ + c₂) * αᵢ * star (α_{P i})` for a permutation `P`, then `A` is normal. -/
public theorem theorem_3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n → ℂ) (P : Equiv.Perm (Fin n)) (a₁ a₂ b₁ b₂ c₁ c₂ : ℂ)
    (hc : c₁ + c₂ ≠ 0)
    (hA : A.charpoly = ∏ i : Fin n, (X - C (α i)))
    (hquad : (a₁ • A + a₂ • Aᴴ + b₁ • A ^ 2 + b₂ • Aᴴ ^ 2 +
        c₁ • (A * Aᴴ) + c₂ • (Aᴴ * A)).charpoly =
      ∏ i : Fin n, (X - C (a₁ * α i + a₂ * star (α (P i)) +
        b₁ * α i ^ 2 + b₂ * star (α (P i)) ^ 2 +
        (c₁ + c₂) * (α i * star (α (P i)))))) :
    IsStarNormal A := by
  obtain ⟨U, hB_ut, hB_diag⟩ := exists_unitary_upperTriangular_with_diag A α hA
  rw [← isStarNormal_iff_unitary_conj A U]
  set B : Matrix (Fin n) (Fin n) ℂ := U.1ᴴ * A * U.1
  apply isStarNormal_of_isDiag
  apply isDiag_of_trace_mul_conjTranspose_eq_sum_diag_perm B P
  have hUU : U.1 * U.1ᴴ = 1 := U.2.2
  have htr_conj : ∀ M : Matrix (Fin n) (Fin n) ℂ, (U.1ᴴ * M * U.1).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hB_conj : Bᴴ = U.1ᴴ * Aᴴ * U.1 := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hB_sq : B ^ 2 = U.1ᴴ * A ^ 2 * U.1 := by
    simp only [B, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1, hUU, Matrix.one_mul]
  have hB_conj_sq : Bᴴ ^ 2 = U.1ᴴ * Aᴴ ^ 2 * U.1 := by
    rw [hB_conj]
    simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1, hUU, Matrix.one_mul]
  have hB_mul : B * Bᴴ = U.1ᴴ * (A * Aᴴ) * U.1 := by
    rw [hB_conj]
    simp only [B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1, hUU, Matrix.one_mul]
  have htrA : A.trace = ∑ i, α i := trace_eq_sum_eigenvalues A α hA
  have htrAh : Aᴴ.trace = ∑ i, star (α (P i)) := by
    rw [← htr_conj Aᴴ, ← hB_conj]
    simp only [Matrix.trace, Matrix.diag, conjTranspose_apply, hB_diag]
    exact (Equiv.sum_comp P (fun i => star (α i))).symm
  have htrA2 : (A ^ 2).trace = ∑ i, α i ^ 2 := by
    rw [← htr_conj (A ^ 2), ← hB_sq]
    simp only [Matrix.trace, Matrix.diag, diag_sq_of_isUpperTriangular hB_ut, hB_diag]
  have htrAh2 : (Aᴴ ^ 2).trace = ∑ i, star (α (P i)) ^ 2 := by
    rw [← htr_conj (Aᴴ ^ 2), ← hB_conj_sq]
    simp only [Matrix.trace, Matrix.diag, diag_conjTranspose_sq_of_isUpperTriangular hB_ut, hB_diag]
    exact (Equiv.sum_comp P (fun i => star (α i) ^ 2)).symm
  have htrAAh : (A * Aᴴ).trace = (B * Bᴴ).trace := by
    rw [hB_mul, htr_conj]
  have htrAhA : (Aᴴ * A).trace = (B * Bᴴ).trace := by
    rw [Matrix.trace_mul_comm, htrAAh]
  have htrQ := trace_eq_sum_eigenvalues _ _ hquad
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    htrA, htrAh, htrA2, htrAh2, htrAAh, htrAhA,
    Finset.sum_add_distrib, ← Finset.mul_sum] at htrQ
  have hmul_eq : (c₁ + c₂) * (B * Bᴴ).trace = (c₁ + c₂) * ∑ i, α i * star (α (P i)) := by
    linear_combination htrQ
  have heq : (B * Bᴴ).trace = ∑ i, α i * star (α (P i)) := mul_left_cancel₀ hc hmul_eq
  simpa only [hB_diag] using heq

/-! ## Section 5: Counterexamples When Condition (15) Fails -/

/-- Counterexample for Case (i) (`c₁ = c₂ = 0`, `b₁ ≠ 0`) after Theorem 3:
there exists a non-normal `2 × 2` matrix satisfying the eigenvalue condition with `P = 1`. -/
public theorem counterexample_case_i_b1 (a1 a2 b1 b2 : ℂ) (hb1 : b1 ≠ 0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ),
      A.charpoly = ∏ i : Fin 2, (X - C (α i)) ∧
      (a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2).charpoly =
        ∏ i : Fin 2, (X - C (a1 * α i + a2 * star (α i) +
          b1 * α i ^ 2 + b2 * star (α i) ^ 2)) ∧
      ¬ IsStarNormal A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![-a1 / b1, 1; 0, 0]
  let α : Fin 2 → ℂ := ![-a1 / b1, 0]
  refine ⟨A, α, ?_, ?_, ?_⟩
  · have hA : A.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [A]
    rw [Matrix.charpoly_of_isUpperTriangular A hA]
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;> simp [A, α]
  · let M : Matrix (Fin 2) (Fin 2) ℂ := a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2
    have hM : Mᵀ.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      simp [M, A, sq, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hb1]
      ring
    change M.charpoly = _
    rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular Mᵀ hM]
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;>
      simp [M, A, α, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isStarNormal_iff_mul_conjTranspose_eq]
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Counterexample for Case (i) (`c₁ = c₂ = 0`, `b₂ ≠ 0`) after Theorem 3:
there exists a non-normal `2 × 2` matrix satisfying the eigenvalue condition with `P = 1`. -/
public theorem counterexample_case_i_b2 (a1 a2 b1 b2 : ℂ) (hb2 : b2 ≠ 0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ),
      A.charpoly = ∏ i : Fin 2, (X - C (α i)) ∧
      (a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2).charpoly =
        ∏ i : Fin 2, (X - C (a1 * α i + a2 * star (α i) +
          b1 * α i ^ 2 + b2 * star (α i) ^ 2)) ∧
      ¬ IsStarNormal A := by
  let c : ℂ := -star (a2 / b2)
  have hc : a2 + b2 * star c = 0 := by
    simp [c, mul_div_cancel₀ _ hb2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![c, 1; 0, 0]
  let α : Fin 2 → ℂ := ![c, 0]
  refine ⟨A, α, ?_, ?_, ?_⟩
  · simp [A, α, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Fin.prod_univ_two]
  · simp only [charpoly, charmatrix, scalar_apply, smul_of, smul_cons, smul_eq_mul, mul_one,
      Matrix.smul_empty, mul_zero, sq, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons,
      head_cons, tail_cons, one_smul, empty_vecMul, add_zero, add_cons, empty_add_empty,
      Matrix.symm_of, zero_smul, Matrix.empty_mul, coe_rowEquiv, row_of, smul_zero,
      RingHom.mapMatrix_apply, det_fin_two, Fin.isValue, Matrix.sub_apply, diagonal_apply_eq,
      map_apply, Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Matrix.smul_apply, conjTranspose_apply, RCLike.star_def, Pi.zero_apply, Matrix.mul_apply,
      Fin.sum_univ_two, cons_val_one, map_zero, map_one, map_add, map_mul, star_zero, sub_zero,
      ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne, zero_sub, neg_add_rev,
      one_ne_zero, star_one, zero_add, one_mul, Fin.prod_univ_two, sub_eq_self, mul_eq_zero, A, α]
    right
    rw [← map_mul, ← neg_add, ← map_add, ← map_neg, add_comm, starRingEnd_apply, hc, neg_zero,
      map_zero]
  · intro h
    rw [isStarNormal_iff_mul_conjTranspose_eq] at h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Counterexample for Case (ii) (`c₁ = 1, c₂ = -1`, `a₁ * a₂` real and negative) after
Theorem 3: there exists a non-normal `2 × 2` matrix satisfying the eigenvalue condition
with `P = 1`. -/
public theorem counterexample_case_ii (a1 : ℂ) (a2 : ℂ) (b1 : ℂ) (b2 : ℂ)
    (hneg : ∃ r : ℝ, 0 < r ∧ a1 * a2 = -(r : ℂ)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ),
      A.charpoly = ∏ i : Fin 2, (X - C (α i)) ∧
      (a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2 +
          (A * Aᴴ) - (Aᴴ * A)).charpoly =
        ∏ i : Fin 2, (X - C (a1 * α i + a2 * star (α i) +
          b1 * α i ^ 2 + b2 * star (α i) ^ 2)) ∧
      ¬ IsStarNormal A := by
  rcases hneg with ⟨r, hr, hprod⟩
  set d : ℝ := Real.sqrt r
  have hd2 : d ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  have hd2C : (d : ℂ) * (d : ℂ) = (r : ℂ) := by
    exact_mod_cast (by rw [← sq, hd2] : d * d = r)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (d : ℂ); 0, 0]
  refine ⟨A, fun _ => 0, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp [A, Matrix.charmatrix]
  · have hA2 : A ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hAh2 : Aᴴ ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hM : a1 • A + a2 • Aᴴ + A * Aᴴ - Aᴴ * A =
        !![(r : ℂ), a1 * (d : ℂ); a2 * (d : ℂ), -(r : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Complex.conj_ofReal, hd2C]
    rw [hA2, hAh2, smul_zero, smul_zero, add_zero, add_zero, hM]
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [charmatrix, scalar_apply, RingHom.mapMatrix_apply, Fin.isValue, Matrix.sub_apply,
        diagonal_apply_eq, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        cons_val_one, map_neg, sub_neg_eq_add, ne_eq, zero_ne_one, not_false_eq_true,
        diagonal_apply_ne, map_mul, zero_sub, one_ne_zero, mul_neg, neg_mul, neg_neg, mul_zero,
        star_zero, add_zero, OfNat.ofNat_ne_zero, zero_pow, map_zero, sub_zero]
    have hprodC : C a1 * C a2 = -C (r : ℂ) := by
      rw [← map_mul, hprod, map_neg]
    have hd2C' : C (d : ℂ) * C (d : ℂ) = C (r : ℂ) := by
      rw [← map_mul, hd2C]
    linear_combination -(C (d : ℂ) * C (d : ℂ)) * hprodC + C (r : ℂ) * hd2C'
  · rw [isStarNormal_iff_mul_conjTranspose_eq]
    intro h
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, mul_zero, zero_mul, add_zero,
      zero_add, hd2C] at h00
    exact (ne_of_gt hr) (Complex.ofReal_eq_zero.mp h00)

/-- Counterexample for Case (i) (`c₁ = c₂ = 0`, `b₁ = b₂ = 0`, `a₁ * a₂ = 0`) after Theorem 3:
when `a₁ = 0` or `a₂ = 0`, the theorem fails as noted in the text (`unless a₁ a₂ = 0`). -/
public theorem counterexample_case_i_a_zero (a1 a2 : ℂ) (ha : a1 * a2 = 0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ),
      A.charpoly = ∏ i : Fin 2, (X - C (α i)) ∧
      (a1 • A + a2 • Aᴴ).charpoly =
        ∏ i : Fin 2, (X - C (a1 * α i + a2 * star (α i))) ∧
      ¬ IsStarNormal A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  refine ⟨A, fun _ => 0, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp [A, Matrix.charmatrix]
  · have hM : a1 • A + a2 • Aᴴ = !![0, a1; a2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [hM, Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [charmatrix, scalar_apply, RingHom.mapMatrix_apply, Fin.isValue, Matrix.sub_apply,
      diagonal_apply_eq, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, sub_zero, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne,
      zero_sub, one_ne_zero, mul_neg, neg_mul, neg_neg, mul_zero, star_zero, add_zero, map_zero]
    rw [← map_mul, ha, map_zero, sub_zero]
  · rw [isStarNormal_iff_mul_conjTranspose_eq]
    intro h
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Counterexample for Case (ii) with general nonzero real `c₁` and `c₂ = -c₁` when `a₁ * a₂` is
real and negative (`a² c₁² = -a₁ a₂`). -/
public theorem counterexample_case_ii_real (a1 a2 b1 b2 : ℂ) (c1 : ℝ) (hc1 : c1 ≠ 0)
    (hneg : ∃ r : ℝ, 0 < r ∧ a1 * a2 = -(r : ℂ)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 2 → ℂ),
      A.charpoly = ∏ i : Fin 2, (X - C (α i)) ∧
      (a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2 +
          (c1 : ℂ) • (A * Aᴴ) + (-c1 : ℂ) • (Aᴴ * A)).charpoly =
        ∏ i : Fin 2, (X - C (a1 * α i + a2 * star (α i) +
          b1 * α i ^ 2 + b2 * star (α i) ^ 2 +
          ((c1 : ℂ) + (-c1 : ℂ)) * (α i * star (α i)))) ∧
      ¬ IsStarNormal A := by
  rcases hneg with ⟨r, hr, hprod⟩
  have hneg' : ∃ r' : ℝ, 0 < r' ∧ (a1 / (c1 : ℂ)) * (a2 / (c1 : ℂ)) = -(r' : ℂ) := by
    refine ⟨r / c1 ^ 2, div_pos hr (sq_pos_of_ne_zero hc1), ?_⟩
    rw [div_mul_div_comm, hprod, Complex.ofReal_div, Complex.ofReal_pow]
    ring
  obtain ⟨A, α, hA, hQ, hnorm⟩ :=
    counterexample_case_ii (a1 / c1) (a2 / c1) (b1 / c1) (b2 / c1) hneg'
  refine ⟨A, α, hA, ?_, hnorm⟩
  have hc1C : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1
  have hscaled := charpoly_smul_eq_prod _ _ (c1 : ℂ) hQ
  have hM : (c1 : ℂ) • ((a1 / (c1 : ℂ)) • A + (a2 / (c1 : ℂ)) • Aᴴ +
      (b1 / (c1 : ℂ)) • A ^ 2 + (b2 / (c1 : ℂ)) • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A) =
      a1 • A + a2 • Aᴴ + b1 • A ^ 2 + b2 • Aᴴ ^ 2 +
      (c1 : ℂ) • (A * Aᴴ) + (-c1 : ℂ) • (Aᴴ * A) := by
    simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul, mul_div_cancel₀ _ hc1C, neg_smul]
  rw [hM] at hscaled
  rw [hscaled]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc1C, add_neg_cancel, zero_mul, add_zero]

/-! ## Section 6: Ky Fan Inequality & Theorem 4 -/

/-- Any real-valued function on `Fin n` can be permuted into antitone (descending) order. -/
private lemma exists_perm_antitone {n : ℕ} (f : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (f ∘ σ) := by
  refine ⟨Tuple.sort (OrderDual.toDual ∘ f), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort (OrderDual.toDual ∘ f) hij

/-- Weighted majorization inequality: if `β` is antitone, `0 ≤ w j ≤ 1`, and `∑ w = k ≤ n`,
then `∑ j, β j * w j ≤ ∑ j < k, β j`. -/
private lemma sum_weighted_le_sum_top_k {n k : ℕ} (hk : k ≤ n)
    (β w : Fin n → ℝ) (hβ : Antitone β)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hwsum : ∑ j : Fin n, w j = (k : ℝ)) :
    ∑ j : Fin n, β j * w j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), β j := by
  by_cases hk0 : k = 0
  · subst hk0
    have hwz : ∀ j : Fin n, w j = 0 := by
      have h : ∑ j ∈ (Finset.univ : Finset (Fin n)), w j = 0 := by simpa using hwsum
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)] at h
      exact fun j => h j (Finset.mem_univ j)
    simp [hwz]
  · set t : ℝ := β ⟨k - 1, by omega⟩
    set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < k)
    set T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ¬ j.1 < k)
    have hScard : S.card = k := by
      have hSeq : S = Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.2
      rw [hSeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsplit_bw : ∑ j : Fin n, β j * w j = ∑ j ∈ S, β j * w j + ∑ j ∈ T, β j * w j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k)
        (fun j => β j * w j)).symm
    have hsplit_w : ∑ j : Fin n, w j = ∑ j ∈ S, w j + ∑ j ∈ T, w j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k) w).symm
    have hS : ∑ j ∈ S, t * (1 - w j) ≤ ∑ j ∈ S, β j * (1 - w j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j.1 < k := (Finset.mem_filter.mp hj).2
      have hle : j ≤ ⟨k - 1, by omega⟩ := by
        change j.1 ≤ k - 1
        omega
      exact mul_le_mul_of_nonneg_right (hβ hle) (sub_nonneg.mpr (hw1 j))
    have hT : ∑ j ∈ T, β j * w j ≤ ∑ j ∈ T, t * w j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
      have hle : ⟨k - 1, by omega⟩ ≤ j := by
        change k - 1 ≤ j.1
        omega
      exact mul_le_mul_of_nonneg_right (hβ hle) (hw0 j)
    have hS_eq : ∑ j ∈ S, β j * (1 - w j) = ∑ j ∈ S, β j - ∑ j ∈ S, β j * w j := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext j; ring
    have hSt_eq : ∑ j ∈ S, t * (1 - w j) = t * (k : ℝ) - t * ∑ j ∈ S, w j := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        hScard, mul_sub]
    have hTt_eq : ∑ j ∈ T, t * w j = t * ∑ j ∈ T, w j := by
      rw [← Finset.mul_sum]
    have htw : t * ∑ j ∈ S, w j + t * ∑ j ∈ T, w j = t * (k : ℝ) := by
      rw [← mul_add, ← hsplit_w, hwsum]
    linarith

/-- Any `k`-element subset sum of an antitone sequence `r : Fin n → ℝ` is bounded above by
the sum of its first `k` entries. -/
private lemma sum_subset_le_sum_top_k_of_antitone {n k : ℕ} (hk : k ≤ n)
    (r : Fin n → ℝ) (hr : Antitone r) (S : Finset (Fin n)) (hS : S.card = k) :
    ∑ i ∈ S, r i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r j := by
  let w : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
  have h := sum_weighted_le_sum_top_k hk r w hr
    (fun j => by dsimp [w]; split_ifs <;> norm_num)
    (fun j => by dsimp [w]; split_ifs <;> norm_num)
    (by simp [w, Finset.sum_ite_mem, hS])
  have heq : ∑ j : Fin n, r j * w j = ∑ i ∈ S, r i := by
    simp [w, mul_ite, Finset.sum_ite_mem]
  rwa [heq] at h

/-- A Hermitian matrix whose characteristic polynomial splits with real roots `β` can be
unitarily diagonalized as `U * diagonal (fun j => (β j : ℂ)) * Uᴴ`. -/
private lemma exists_unitary_diag_of_isHermitian_charpoly {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) (β : Fin n → ℝ)
    (hchar : B.charpoly = ∏ i : Fin n, (X - C (β i : ℂ))) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      B = U.1 * diagonal (fun j => (β j : ℂ)) * U.1ᴴ := by
  obtain ⟨U, htri, hdiag⟩ :=
    exists_unitary_upperTriangular_with_diag B (fun i => (β i : ℂ)) hchar
  have hTh : (U.1ᴴ * B * U.1)ᴴ = U.1ᴴ * B * U.1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hB.eq]
  have hT : U.1ᴴ * B * U.1 = diagonal (fun j => (β j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · simp only [diagonal_apply_ne _ hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : (U.1ᴴ * B * U.1) j i = 0 := htri hlt
        have h2 : (U.1ᴴ * B * U.1) i j = star ((U.1ᴴ * B * U.1) j i) := by
          have := congr_fun (congr_fun hTh.symm i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [h2, h1, star_zero]
      · exact htri hgt
  refine ⟨U, ?_⟩
  rw [← hT]
  have hU : U.1 * U.1ᴴ = 1 := U.2.2
  calc B = (U.1 * U.1ᴴ) * B * (U.1 * U.1ᴴ) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = U.1 * (U.1ᴴ * B * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]

/-- Every root of the characteristic polynomial of a Hermitian matrix is real. -/
private lemma im_eq_zero_of_isHermitian_charpoly_root {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) {μ : ℂ}
    (hμ : B.charpoly.IsRoot μ) : μ.im = 0 := by
  have hspec := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hchar : B.charpoly = ∏ i : Fin n, (X - C (hB.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hB.eigenvectorUnitary.2.1,
      Matrix.one_mul, Matrix.charpoly_diagonal]
    rfl
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod] at hμ
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  rw [hi]
  exact Complex.ofReal_im _

/-- **Ky Fan Inequality** (paper eq. (18), Ky Fan [9] Theorem 1): for a Hermitian matrix `B`
with descending real eigenvalues `β₁ ≥ ... ≥ βₙ`, the sum of the first `k` diagonal entries
of `B` is at most `β₁ + ... + βₖ`. -/
public lemma ky_fan_inequality {n k : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian)
    (β : Fin n → ℝ) (hβ_anti : Antitone β)
    (hchar : B.charpoly = ∏ i : Fin n, (X - C (β i : ℂ))) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), (B m m).re ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), β j := by
  obtain ⟨U, hU⟩ := exists_unitary_diag_of_isHermitian_charpoly hB β hchar
  have hBmm : ∀ m : Fin n, (B m m).re = ∑ j : Fin n, β j * Complex.normSq (U.1 m j) := by
    intro m
    rw [hU, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    have h1 : U.1 m j * (β j : ℂ) * starRingEnd ℂ (U.1 m j) =
        (β j : ℂ) * (U.1 m j * starRingEnd ℂ (U.1 m j)) := by ring
    rw [h1, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hU1 : U.1ᴴ * U.1 = 1 := U.2.1
  have hU2 : U.1 * U.1ᴴ = 1 := U.2.2
  have hcol : ∀ j : Fin n, ∑ m : Fin n, Complex.normSq (U.1 m j) = 1 := by
    intro j
    have h1 : (U.1ᴴ * U.1) j j = 1 := by rw [hU1]; simp
    have h2 : ((U.1ᴴ * U.1) j j).re = 1 := by rw [h1]; simp
    rw [Matrix.mul_apply, Complex.re_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hrow : ∀ m : Fin n, ∑ j : Fin n, Complex.normSq (U.1 m j) = 1 := by
    intro m
    have h1 : (U.1 * U.1ᴴ) m m = 1 := by rw [hU2]; simp
    have h2 : ((U.1 * U.1ᴴ) m m).re = 1 := by rw [h1]; simp
    rw [Matrix.mul_apply, Complex.re_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  let w : Fin n → ℝ :=
    fun j => ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), Complex.normSq (U.1 m j)
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  have hw1 : ∀ j, w j ≤ 1 := by
    intro j
    calc w j ≤ ∑ m : Fin n, Complex.normSq (U.1 m j) :=
          Finset.sum_le_univ_sum_of_nonneg (fun m => Complex.normSq_nonneg _)
      _ = 1 := hcol j
  have hwsum : ∑ j : Fin n, w j = (k : ℝ) := by
    simp only [w]
    rw [Finset.sum_comm]
    have h1 : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k),
        ∑ j : Fin n, Complex.normSq (U.1 m j) =
        ∑ _m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), (1 : ℝ) :=
      Finset.sum_congr rfl fun m _ => hrow m
    have hcard : (Finset.univ.filter (fun m : Fin n => m.1 < k)).card = k := by
      have hbij : (Finset.univ : Finset (Fin k)).card =
          (Finset.univ.filter (fun m : Fin n => m.1 < k)).card := by
        refine Finset.card_bij (fun (i : Fin k) _ => (⟨i.1,
            lt_of_lt_of_le i.2 hk⟩ : Fin n)) ?_ ?_ ?_
        · intro i _; simp [i.2]
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨⟨m.1, hm⟩, Finset.mem_univ _, rfl⟩
      rw [← hbij, Finset.card_fin]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hsum : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), (B m m).re =
      ∑ j : Fin n, β j * w j := by
    simp_rw [hBmm, w, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  exact sum_weighted_le_sum_top_k hk β w hβ_anti hw0 hw1 hwsum

/-- Partial diagonal sum identity (paper eqs. (19), (22)) for the Hermitian quadratic
polynomial `B = a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A`
when `A` is upper triangular. -/
private lemma partial_diag_sum_hermitian_quad {n k : ℕ} (_hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular) (a b : ℂ) :
    (a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A).IsHermitian ∧
    ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k),
        ((a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A) m m).re =
      2 * ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k),
          (a * A m m + b * A m m ^ 2).re +
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.1), ‖A m j‖ ^ 2 := by
  constructor
  · rw [Matrix.IsHermitian]
    simp only [sq, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_star]
    abel
  · have hmul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hstar_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, hmul_star]
    have hstar_re (z : ℂ) : (star z).re = z.re := by
      rw [Complex.star_def, Complex.conj_re]
    have hdiag (m : Fin n) :
        ((a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A) m m).re =
          2 * (a * A m m + b * A m m ^ 2).re +
          (∑ j : Fin n, ‖A m j‖ ^ 2) - ∑ j : Fin n, ‖A j m‖ ^ 2 := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, diag_sq_of_isUpperTriangular hA,
        diag_conjTranspose_sq_of_isUpperTriangular hA, Matrix.mul_apply,
        Complex.sub_re, Complex.add_re, Complex.re_sum, hmul_star, hstar_mul]
      have h1 : (star a * star (A m m)).re = (a * A m m).re := by
        rw [← star_mul, hstar_re, mul_comm]
      have h2 : (star b * star (A m m) ^ 2).re = (b * A m m ^ 2).re := by
        rw [← star_pow, ← star_mul, hstar_re, mul_comm]
      linarith
    set S : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => m.1 < k)
    set T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j.1)
    have hST : ∀ f : Fin n → ℝ, ∑ j : Fin n, f j = (∑ j ∈ S, f j) + ∑ j ∈ T, f j := by
      intro f
      have hT : T = Finset.univ.filter (fun j : Fin n => ¬ j.1 < k) := by
        ext j
        simp [T]
      rw [hT, Finset.sum_filter_add_sum_filter_not]
    have hzero : ∀ m ∈ S, ∀ j ∈ T, ‖A j m‖ ^ 2 = 0 := by
      intro m hm j hj
      have hlt : m < j :=
        Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hj).2)
      rw [hA hlt, norm_zero, zero_pow two_ne_zero]
    calc
      ∑ m ∈ S, ((a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A) m m).re
        = ∑ m ∈ S, (2 * (a * A m m + b * A m m ^ 2).re +
            (∑ j : Fin n, ‖A m j‖ ^ 2) - ∑ j : Fin n, ‖A j m‖ ^ 2) :=
          Finset.sum_congr rfl fun m _ => hdiag m
      _ = 2 * ∑ m ∈ S, (a * A m m + b * A m m ^ 2).re +
            (∑ m ∈ S, ∑ j : Fin n, ‖A m j‖ ^ 2) - ∑ m ∈ S, ∑ j : Fin n, ‖A j m‖ ^ 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * ∑ m ∈ S, (a * A m m + b * A m m ^ 2).re +
            ((∑ m ∈ S, ∑ j ∈ S, ‖A m j‖ ^ 2) + ∑ m ∈ S, ∑ j ∈ T, ‖A m j‖ ^ 2) -
            ((∑ m ∈ S, ∑ j ∈ S, ‖A j m‖ ^ 2) + ∑ m ∈ S, ∑ j ∈ T, ‖A j m‖ ^ 2) := by
          simp_rw [hST, Finset.sum_add_distrib]
      _ = 2 * ∑ m ∈ S, (a * A m m + b * A m m ^ 2).re +
            ∑ m ∈ S, ∑ j ∈ T, ‖A m j‖ ^ 2 := by
          have hsum0 : ∑ m ∈ S, ∑ j ∈ T, ‖A j m‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => hzero m hm j hj
          have hswap : ∑ m ∈ S, ∑ j ∈ S, ‖A j m‖ ^ 2 = ∑ m ∈ S, ∑ j ∈ S, ‖A m j‖ ^ 2 :=
            Finset.sum_comm
          linarith

/-- Case `c = 1, d = -1` of Theorem 4. -/
private lemma theorem_4_hermitian_diff_case {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n → ℂ) (P : Equiv.Perm (Fin n)) (a b : ℂ)
    (hA : A.charpoly = ∏ i : Fin n, (X - C (α i)))
    (hquad : (a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 +
        A * Aᴴ - Aᴴ * A).charpoly =
      ∏ i : Fin n, (X - C (a * α i + star a * star (α (P i)) +
        b * α i ^ 2 + star b * star (α (P i)) ^ 2))) :
    IsStarNormal A := by
  let r₀ : Fin n → ℝ := fun i => (a * α i + b * α i ^ 2).re
  obtain ⟨σ, hσ⟩ := exists_perm_antitone r₀
  let α' : Fin n → ℂ := α ∘ σ
  let r : Fin n → ℝ := fun i => (a * α' i + b * α' i ^ 2).re
  have hr_anti : Antitone r := hσ
  have hA' : A.charpoly = ∏ i : Fin n, (X - C (α' i)) := by
    rw [hA, ← Equiv.prod_comp σ (fun i => X - C (α i))]
    rfl
  obtain ⟨U, hT_tri, hT_diag⟩ := exists_unitary_upperTriangular_with_diag A α' hA'
  set T : Matrix (Fin n) (Fin n) ℂ := U.1ᴴ * A * U.1
  rw [← isStarNormal_iff_unitary_conj A U]
  apply isStarNormal_of_isDiag
  set Q : Matrix (Fin n) (Fin n) ℂ :=
    a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + A * Aᴴ - Aᴴ * A
  set B : Matrix (Fin n) (Fin n) ℂ :=
    a • T + star a • Tᴴ + b • T ^ 2 + star b • Tᴴ ^ 2 + T * Tᴴ - Tᴴ * T
  have hBQ : U.1ᴴ * Q * U.1 = B := by
    have hQ : Q = b • A ^ 2 + star b • Aᴴ ^ 2 + (1 : ℂ) • (A * Aᴴ) +
        (-1 : ℂ) • (Aᴴ * A) + a • A + star a • Aᴴ := by
      simp only [Q, one_smul, neg_smul, sub_eq_add_neg]; abel
    have hB : B = b • T ^ 2 + star b • Tᴴ ^ 2 + (1 : ℂ) • (T * Tᴴ) +
        (-1 : ℂ) • (Tᴴ * T) + a • T + star a • Tᴴ := by
      simp only [B, one_smul, neg_smul, sub_eq_add_neg]; abel
    rw [hQ, hB]
    exact unitary_conj_quad_poly A U b (star b) 1 (-1) a (star a)
  let μ : Fin n → ℂ := fun i =>
    a * α i + star a * star (α (P i)) + b * α i ^ 2 + star b * star (α (P i)) ^ 2
  have hB_char : B.charpoly = ∏ i : Fin n, (X - C (μ i)) := by
    rw [← hBQ, charpoly_unitary_conj Q U]
    exact hquad
  have hB_herm : B.IsHermitian := (partial_diag_sum_hermitian_quad (le_refl n) hT_tri a b).1
  have hμ_im : ∀ i : Fin n, (μ i).im = 0 := by
    intro i
    apply im_eq_zero_of_isHermitian_charpoly_root hB_herm
    rw [Polynomial.IsRoot, hB_char, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hμ_real : ∀ i : Fin n, ((μ i).re : ℂ) = μ i := fun i =>
    Complex.ext (by simp) (by simp [hμ_im i])
  let β₀ : Fin n → ℝ := fun i => (μ i).re
  obtain ⟨τ, hβ_anti⟩ := exists_perm_antitone β₀
  let β : Fin n → ℝ := β₀ ∘ τ
  have hB_char' : B.charpoly = ∏ i : Fin n, (X - C (β i : ℂ)) := by
    rw [hB_char, ← Equiv.prod_comp τ (fun i => X - C (μ i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [β, β₀, Function.comp_apply, hμ_real]
  have hμ_eq : ∀ i : Fin n,
      μ i = (a * α i + b * α i ^ 2) + star (a * α (P i) + b * α (P i) ^ 2) := by
    intro i
    simp only [μ, star_add, star_mul, star_pow]
    ring
  have hμ_re : ∀ i : Fin n, (μ i).re = r₀ i + r₀ (P i) := by
    intro i
    rw [hμ_eq i, Complex.add_re, Complex.star_def, Complex.conj_re]
  have hsum_perm : ∀ (k : ℕ) (hk : k ≤ n) (f : Equiv.Perm (Fin n)),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r₀ (f j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r j := by
    intro k hk f
    set S := Finset.univ.filter (fun j : Fin n => j.1 < k)
    have hcard : S.card = k := by
      have hbij : S = Finset.univ.image
          (fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hbij, Finset.card_image_of_injective _ (fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hinj : Function.Injective (fun j => σ.symm (f j)) :=
      σ.symm.injective.comp f.injective
    have heq : ∑ j ∈ S, r₀ (f j) = ∑ i ∈ S.image (fun j => σ.symm (f j)), r i := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [r, r₀, α']
    rw [heq]
    exact sum_subset_le_sum_top_k_of_antitone hk r hr_anti _
      (by rw [Finset.card_image_of_injective _ hinj, hcard])
  have hsum_zero : ∀ k ≤ n,
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k),
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => k ≤ l.1), ‖T m l‖ ^ 2 ≤ 0 := by
    intro k hk
    have hkf := ky_fan_inequality hk hB_herm β hβ_anti hB_char'
    have hpd := (partial_diag_sum_hermitian_quad hk hT_tri a b).2
    have hdiag_sum :
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), (a * T m m + b * T m m ^ 2).re =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < k), r m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hT_diag m]
    have hβ_sum :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), β j ≤
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r j := by
      have hsplit :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), β j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r₀ (τ j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), r₀ ((τ.trans P) j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [β, β₀, Function.comp_apply, Equiv.trans_apply, hμ_re]
      rw [hsplit]
      linarith [hsum_perm k hk τ, hsum_perm k hk (τ.trans P)]
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := hsum_zero j.1 (le_of_lt j.2)
    have hnonneg : ∀ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < j.1),
        0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n => j.1 ≤ l.1), ‖T m l‖ ^ 2 :=
      fun m _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    have hi : i ∈ Finset.univ.filter (fun m : Fin n => m.1 < j.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hj : j ∈ Finset.univ.filter (fun l : Fin n => j.1 ≤ l.1) := by
      simp
    have h1 : ‖T i j‖ ^ 2 ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => j.1 ≤ l.1), ‖T i l‖ ^ 2 :=
      Finset.single_le_sum (f := fun l => ‖T i l‖ ^ 2) (fun l _ => sq_nonneg ‖T i l‖) hj
    have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin n => j.1 ≤ l.1), ‖T i l‖ ^ 2 ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < j.1),
          ∑ l ∈ Finset.univ.filter (fun l : Fin n => j.1 ≤ l.1), ‖T m l‖ ^ 2 :=
      Finset.single_le_sum hnonneg hi
    have hnorm : ‖T i j‖ = 0 := by nlinarith [sq_nonneg ‖T i j‖, norm_nonneg (T i j)]
    exact norm_eq_zero.mp hnorm
  · exact hT_tri hgt

/-- **Theorem 4** (Hoffman & Taussky, 1954): If `α₁, ..., αₙ` are the eigenvalues of `A`,
`a, b ∈ ℂ`, `c, d ∈ ℝ` not both zero, and the eigenvalues of the formally Hermitian polynomial
`a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 + c • (A * Aᴴ) + d • (Aᴴ * A)` are
`a * αᵢ + star a * star (α_{P i}) + b * αᵢ ^ 2 + star b * star (α_{P i}) ^ 2 +
c * αᵢ * star (α_{P i}) + d * star (α_{P i}) * αᵢ` for a permutation `P`, then `A` is normal. -/
public theorem theorem_4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n → ℂ) (P : Equiv.Perm (Fin n)) (a b : ℂ) (c d : ℝ)
    (hcd : c ≠ 0 ∨ d ≠ 0)
    (hA : A.charpoly = ∏ i : Fin n, (X - C (α i)))
    (hquad : (a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 +
        (c : ℂ) • (A * Aᴴ) + (d : ℂ) • (Aᴴ * A)).charpoly =
      ∏ i : Fin n, (X - C (a * α i + star a * star (α (P i)) +
        b * α i ^ 2 + star b * star (α (P i)) ^ 2 +
        (c : ℂ) * (α i * star (α (P i))) + (d : ℂ) * (star (α (P i)) * α i)))) :
    IsStarNormal A := by
  by_cases hsum : c + d ≠ 0
  · apply theorem_3 A α P a (star a) b (star b) (c : ℂ) (d : ℂ) (by exact_mod_cast hsum) hA
    rw [hquad]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ring
  · push Not at hsum
    have hd : d = -c := by linarith
    have hc : c ≠ 0 := by
      rcases hcd with hc | hd0
      · exact hc
      · intro hc0
        apply hd0
        linarith
    have hsc : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one]
    have hstar : star ((c⁻¹ : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    have hscaled := charpoly_smul_eq_prod _ _ ((c⁻¹ : ℝ) : ℂ) hquad
    have hM : ((c⁻¹ : ℝ) : ℂ) • (a • A + star a • Aᴴ + b • A ^ 2 + star b • Aᴴ ^ 2 +
        (c : ℂ) • (A * Aᴴ) + (d : ℂ) • (Aᴴ * A)) =
        (((c⁻¹ : ℝ) : ℂ) * a) • A + star (((c⁻¹ : ℝ) : ℂ) * a) • Aᴴ +
        (((c⁻¹ : ℝ) : ℂ) * b) • A ^ 2 + star (((c⁻¹ : ℝ) : ℂ) * b) • Aᴴ ^ 2 +
        A * Aᴴ - Aᴴ * A := by
      rw [hd, Complex.ofReal_neg]
      simp only [smul_add, smul_smul, smul_neg, neg_smul, hsc, one_smul, star_mul, hstar,
        mul_comm (star a), mul_comm (star b), sub_eq_add_neg]
    rw [hM] at hscaled
    apply theorem_4_hermitian_diff_case A α P (((c⁻¹ : ℝ) : ℂ) * a) (((c⁻¹ : ℝ) : ℂ) * b) hA
    rw [hscaled]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    rw [hd, Complex.ofReal_neg]
    simp only [star_mul, hstar]
    ring

/-! ## Section 7: Non-Vacuity Witness -/

/-- Non-vacuity witness: the diagonal matrix `diag(1, i)` is normal and nontrivially satisfies
the characteristic polynomial hypotheses of Theorems 1–4. -/
public theorem nonvacuity_normal_matrix :
    (diagonal (![1, Complex.I] : Fin 2 → ℂ)).charpoly =
      ∏ i : Fin 2, (X - C ((![1, Complex.I] : Fin 2 → ℂ) i)) ∧
    ((diagonal (![1, Complex.I] : Fin 2 → ℂ)) *
        (diagonal (![1, Complex.I] : Fin 2 → ℂ))ᴴ).charpoly =
      ∏ i : Fin 2, (X - C ((![1, Complex.I] : Fin 2 → ℂ) i *
        star ((![1, Complex.I] : Fin 2 → ℂ) i))) ∧
    IsStarNormal (diagonal (![1, Complex.I] : Fin 2 → ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_of_isUpperTriangular]
    · simp only [diagonal_apply_eq]
    · intro i j h
      exact diagonal_apply_ne _ (ne_of_gt h)
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.charpoly_of_isUpperTriangular]
    · simp only [diagonal_apply_eq, Pi.star_apply]
    · intro i j h
      exact diagonal_apply_ne _ (ne_of_gt h)
  · exact isStarNormal_of_isDiag (fun _ _ h => diagonal_apply_ne _ h)

end Papers.hoffman_taussky_normal_matrices_1954
