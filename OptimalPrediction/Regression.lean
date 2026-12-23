/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Kernel

/-!
# The variance of the least squares predictor

The statistical motivation of the introduction, (3)–(6): the variance of the least squares estimate
of an observed real polynomial is proportional to `K_n^μ(z, z)` for the measure `μ_X` of the
observation points.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace OptPred

variable {m : ℕ} {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- (6), first line: the errors `ε_j` are uncorrelated with variance `σ²`, the observations are
`Aθ + ε`, and the least squares estimate of `θ` is `(AᵗA)⁻¹Aᵗ(Aθ + ε)`. -/
theorem variance_leastSquares [Fintype ι] [DecidableEq ι] {ε : Fin m → Ω → ℝ} {σ : ℝ}
    (hε : ∀ j, MemLp (ε j) 2 P)
    (hcov : ∀ i j, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0) (A : Matrix (Fin m) ι ℝ)
    (hA : (Aᵀ * A).det ≠ 0) (θ v : ι → ℝ) :
    Var[fun ω ↦ v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ + fun j ↦ ε j ω)); P] =
      σ ^ 2 * (v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ v) := by
  have hM : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.2 hA
  set c : Fin m → ℝ := Matrix.vecMul v ((Aᵀ * A)⁻¹ * Aᵀ) with hc
  have h1 : (fun ω ↦ v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ + fun j ↦ ε j ω))) =
      fun ω ↦ v ⬝ᵥ θ + ∑ j, c j * ε j ω := by
    funext ω
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec θ,
      Matrix.mulVec_mulVec θ, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec, dotProduct_add,
      Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v]
    rfl
  have hmem : ∀ j, MemLp (fun ω ↦ c j * ε j ω) 2 P := fun j ↦ (hε j).const_mul _
  have h2 : Var[fun ω ↦ ∑ j, c j * ε j ω; P] = σ ^ 2 * (c ⬝ᵥ c) := by
    rw [variance_fun_sum hmem, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    ring
  have h3 : c ⬝ᵥ c = v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ v := by
    have hsymm : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h4 : c = ((Aᵀ * A)⁻¹ * Aᵀ)ᵀ *ᵥ v := by rw [hc, Matrix.mulVec_transpose]
    nth_rw 2 [h4]
    rw [Matrix.dotProduct_mulVec, hc, Matrix.vecMul_vecMul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ,
      Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, ← Matrix.dotProduct_mulVec]
  have hsm : AEStronglyMeasurable (fun ω ↦ ∑ j, c j * ε j ω) P :=
    (memLp_finsetSum _ fun j _ ↦ hmem j).aestronglyMeasurable
  rw [h1, variance_const_add hsm, h2, h3]

/-- p. 433: `(AᵗA)⁻¹Aᵗy` is the least squares estimate. -/
theorem sum_sq_sub_leastSquares_le [Fintype ι] [DecidableEq ι] (A : Matrix (Fin m) ι ℝ)
    (hA : (Aᵀ * A).det ≠ 0) (y : Fin m → ℝ) (θ : ι → ℝ) :
    ∑ j, (y j - (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y))) j) ^ 2 ≤ ∑ j, (y j - (A *ᵥ θ) j) ^ 2 := by
  have hM : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.2 hA
  set t := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) with ht
  set r := y - A *ᵥ t with hr
  set s := A *ᵥ (t - θ) with hs
  have h0 : Aᵀ *ᵥ r = 0 := by
    rw [hr, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ht, Matrix.mulVec_mulVec (Aᵀ *ᵥ y),
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, sub_self]
  have hrs : ∑ j, r j * s j = 0 := by
    change r ⬝ᵥ s = 0
    rw [hs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
  have h1 : ∀ j, (y j - (A *ᵥ θ) j) ^ 2 = r j ^ 2 + 2 * (r j * s j) + s j ^ 2 := fun j ↦ by
    have : y j - (A *ᵥ θ) j = r j + s j := by
      simp only [hr, hs, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [this]
    ring
  have h2 : ∀ j, y j - (A *ᵥ t) j = r j := fun j ↦ rfl
  simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, hrs, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable {E : Type*} [MeasurableSpace E]

/-- The measure `μ_X` of (3). -/
@[expose] noncomputable def pointsMeasure (x : Fin m → E) : Measure E :=
  (m : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (x j)

/-- p. 433: `(1/m) VᵗV = G_n(μ_X)`. -/
theorem gram_pointsMeasure [MeasurableSingletonClass E] (x : Fin m → E) (b : ι → E → ℝ) :
    gram b (pointsMeasure x) =
      (m : ℝ)⁻¹ • ((Matrix.of fun j i ↦ b i (x j))ᵀ * Matrix.of fun j i ↦ b i (x j)) := by
  ext i j
  have hi : ∀ (f : E → ℝ) (a : E), Integrable f (Measure.dirac a) := fun f a ↦
    integrable_dirac (by simp)
  simp only [gram, Matrix.of_apply, pointsMeasure, conj_trivial, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ ↦ hi _ (x k)]
  simp [integral_dirac]

/-- (6) and p. 434: the variance at `z` is `(σ²/m) K_n^{μ_X}(z, z)`. -/
theorem variance_leastSquares_eq_christoffel [Fintype ι] [DecidableEq ι] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {V : Submodule ℝ (E → ℝ)} (hV : ∀ p ∈ V, Continuous p)
    (b : Module.Basis ι ℝ V)
    {x : Fin m → E} (hx : IsDefinite V (pointsMeasure x))
    {ε : Fin m → Ω → ℝ} {σ : ℝ}
    (hε : ∀ j, MemLp (ε j) 2 P) (hcov : ∀ i j, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0)
    {A : Matrix (Fin m) ι ℝ} (hA : A = Matrix.of fun j i ↦ (b i : E → ℝ) (x j))
    (θ : ι → ℝ) (z : E) :
    ENNReal.ofReal Var[fun ω ↦ (fun i ↦ (b i : E → ℝ) z) ⬝ᵥ
        (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ + fun j ↦ ε j ω)); P] =
      ENNReal.ofReal (σ ^ 2 / m) * christoffel V (pointsMeasure x) z := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    have hμ0 : pointsMeasure x = 0 := by simp [pointsMeasure]
    have : IsEmpty ι := ⟨fun i ↦ b.ne_zero i
      (Subtype.ext (hx _ (b i).property (by simp [hμ0, sqInt])))⟩
    simp [dotProduct, ← Pi.zero_def]
  have hμ : pointsMeasure x ∈ probOn (range x) := by
    refine ⟨⟨?_⟩, ?_⟩
    · simp [pointsMeasure, ENNReal.inv_mul_cancel, hm]
    · have : MeasurableSet (range x)ᶜ := (finite_range x).measurableSet.compl
      simp [pointsMeasure, Measure.dirac_apply' _ this]
  have hK : IsCompact (range x) := (finite_range x).isCompact
  set G := gram (fun i ↦ (b i : E → ℝ)) (pointsMeasure x) with hG
  have hGdet : G.det ≠ 0 := (isDefinite_iff_det_gram hV hK hμ b).1 hx
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hM : Aᵀ * A = (m : ℝ) • G := by
    rw [hG, gram_pointsMeasure, ← hA, smul_inv_smul₀ hm']
  have hMdet : (Aᵀ * A).det ≠ 0 := by
    rw [hM, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hm') hGdet
  have hMinv : (Aᵀ * A)⁻¹ = (m : ℝ)⁻¹ • G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hm',
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hGdet)]
  rw [variance_leastSquares hε hcov A hMdet, hx.christoffel_eq_gram hV hK hμ b, ← hG,
    ← ENNReal.ofReal_mul (by positivity), hMinv, Matrix.smul_mulVec, dotProduct_smul]
  simp only [conj_trivial, RCLike.re_to_real, smul_eq_mul]
  ring_nf

end OptPred
