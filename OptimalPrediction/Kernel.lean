/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Basic

/-!
# The kernel of a definite measure

For a definite measure, `K_n^μ(z₀, z₀)` is the value of the Bergman kernel and of the quadratic form
of the inverse of the Gram matrix, and the prediction polynomial is unique.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Matrix

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {p : E → 𝕜}
  [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] {μ : Measure E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → E → 𝕜}

omit [TopologicalSpace E] [BorelSpace E] [Fintype ι] in
/-- The elements of an orthonormal basis of `V` belong to `V`. -/
private theorem mem_of_isOrthonormalBasis (hq : IsOrthonormalBasis V μ q) (k : ι) : q k ∈ V :=
  hq.span_eq ▸ Submodule.subset_span (mem_range_self k)

omit [TopologicalSpace E] [BorelSpace E] in
/-- Every element of `V` is a combination of an orthonormal basis. -/
private theorem exists_coeff (hq : IsOrthonormalBasis V μ q) (hp : p ∈ V) :
    ∃ c : ι → 𝕜, (fun z ↦ ∑ k, c k * q k z) = p := by
  rw [← hq.span_eq, Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, hc⟩ := hp
  exact ⟨c, funext fun z ↦ by simp [← hc]⟩

omit [TopologicalSpace E] [BorelSpace E] in
/-- Every combination of an orthonormal basis belongs to `V`. -/
private theorem sum_mem_of_isOrthonormalBasis (hq : IsOrthonormalBasis V μ q) (c : ι → 𝕜) :
    (fun z ↦ ∑ k, c k * q k z) ∈ V := by
  have : (fun z ↦ ∑ k, c k * q k z) = ∑ k, c k • q k := by ext z; simp
  rw [this]
  exact V.sum_mem fun k _ ↦ V.smul_mem _ (mem_of_isOrthonormalBasis hq k)

/-- Parseval: `∫ |∑ cₖ qₖ|² dμ = ∑ |cₖ|²`. -/
private theorem sqInt_sum (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K)
    (hq : IsOrthonormalBasis V μ q) (c : ι → 𝕜) :
    sqInt μ (fun z ↦ ∑ k, c k * q k z) = ENNReal.ofReal (∑ k, ‖c k‖ ^ 2) := by
  have hc : ∀ k, Continuous (q k) := fun k ↦ hV _ (mem_of_isOrthonormalBasis hq k)
  rw [sqInt_eq_ofReal hK hμ (hV _ (sum_mem_of_isOrthonormalBasis hq c)),
    ← re_dotProduct_gram_mulVec hc hK hμ, hq.gram_eq, Matrix.one_mulVec]
  simp [dotProduct, RCLike.conj_mul]

omit [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [DecidableEq ι] in
/-- On the diagonal the kernel is `∑ |qₖ(z)|²`. -/
private theorem bergmanKernel_self (q : ι → E → 𝕜) (z : E) :
    bergmanKernel q z z = ((∑ k, ‖q k z‖ ^ 2 : ℝ) : 𝕜) := by
  simp [bergmanKernel, RCLike.conj_mul]

omit [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [DecidableEq ι] in
/-- The normalized kernel `K(z₀, ·)/K(z₀, z₀)`, written in the basis. -/
private theorem kernel_div_eq (q : ι → E → 𝕜) (z₀ : E) :
    (fun z ↦ bergmanKernel q z₀ z / bergmanKernel q z₀ z₀) =
      fun z ↦ ∑ k, conj (q k z₀) / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜) * q k z := by
  funext z
  rw [bergmanKernel_self, bergmanKernel, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [DecidableEq ι] in
/-- The normalized kernel takes the value `1` at `z₀`. -/
private theorem sum_conj_div_mul (z₀ : E) (hS : ∑ k, ‖q k z₀‖ ^ 2 ≠ 0) :
    ∑ k, conj (q k z₀) / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜) * q k z₀ = 1 := by
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← bergmanKernel, bergmanKernel_self, div_self (by exact_mod_cast hS)]

omit [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [DecidableEq ι] in
/-- The squares of the coefficients of the normalized kernel add up to `1/K(z₀, z₀)`. -/
private theorem sum_norm_sq_conj_div (z₀ : E) (hS : ∑ k, ‖q k z₀‖ ^ 2 ≠ 0) :
    ∑ k, ‖conj (q k z₀) / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜)‖ ^ 2 = (∑ k, ‖q k z₀‖ ^ 2)⁻¹ := by
  have h0 : (0 : ℝ) ≤ ∑ k, ‖q k z₀‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [norm_div, RCLike.norm_conj, RCLike.norm_of_nonneg h0, div_pow]
  rw [← Finset.sum_div]
  field_simp

/-- A definite measure has an orthonormal basis of polynomials. -/
theorem IsDefinite.exists_isOrthonormalBasis [FiniteDimensional 𝕜 V] (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ) :
    ∃ q : Fin (Module.finrank 𝕜 V) → E → 𝕜, IsOrthonormalBasis V μ q := by
  have hi : ∀ f g : V, Integrable (fun z ↦ conj ((f : E → 𝕜) z) * (g : E → 𝕜) z) μ := fun f g ↦
    integrable_mul_of_continuous hK hμ (hV _ f.property) (hV _ g.property)
  have hs : ∀ f : V, ∫ z, conj ((f : E → 𝕜) z) * (f : E → 𝕜) z ∂μ =
      ((∫ z, ‖(f : E → 𝕜) z‖ ^ 2 ∂μ : ℝ) : 𝕜) := fun f ↦ by
    rw [← integral_ofReal]; simp [RCLike.conj_mul]
  let c : InnerProductSpace.Core 𝕜 V :=
    { inner := fun f g ↦ ∫ z, conj ((f : E → 𝕜) z) * (g : E → 𝕜) z ∂μ
      conj_inner_symm := fun f g ↦ by rw [← integral_conj]; simp [mul_comm]
      re_inner_nonneg := fun f ↦ by
        rw [hs, RCLike.ofReal_re]; exact integral_nonneg fun _ ↦ by positivity
      add_left := fun f g k ↦ by
        rw [← integral_add (hi _ _) (hi _ _)]; simp [add_mul]
      smul_left := fun f g r ↦ by
        rw [← integral_const_mul]; simp [mul_assoc]
      definite := fun f hf ↦ by
        rw [hs] at hf
        refine Subtype.ext (h _ f.property ?_)
        rw [sqInt_eq_ofReal hK hμ (hV _ f.property), RCLike.ofReal_eq_zero.1 hf,
          ENNReal.ofReal_zero] }
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 V := .ofCore c.toCore
  let e := stdOrthonormalBasis 𝕜 V
  refine ⟨fun i ↦ (e i : E → 𝕜), ?_, ?_⟩
  · have := congrArg (Submodule.map V.subtype) e.toBasis.span_eq
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype] at this
    simpa [Function.comp_def] using this
  · ext i j
    exact (orthonormal_iff_ite.1 e.orthonormal i j).trans (by simp [Matrix.one_apply])

/-- The variational form (9) agrees with the value of the kernel. -/
theorem IsOrthonormalBasis.christoffel_eq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (hq : IsOrthonormalBasis V μ q) (z₀ : E) :
    christoffel V μ z₀ = ENNReal.ofReal (RCLike.re (bergmanKernel q z₀ z₀)) := by
  have h0 : (0 : ℝ) ≤ ∑ k, ‖q k z₀‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [bergmanKernel_self, RCLike.ofReal_re]
  refine le_antisymm (iSup₂_le fun p hp ↦ iSup_le fun hp1 ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := exists_coeff hq hp
    have h1 : 1 ≤ (∑ k, ‖c k‖ ^ 2) * ∑ k, ‖q k z₀‖ ^ 2 := by
      have h2 : (1 : ℝ) ≤ ∑ k, ‖c k‖ * ‖q k z₀‖ := by
        simp only at hp1
        have h3 := norm_sum_le Finset.univ fun k ↦ c k * q k z₀
        rw [hp1, norm_one] at h3
        simpa only [norm_mul] using h3
      exact (one_le_pow₀ h2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hT : 0 < ∑ k, ‖c k‖ ^ 2 :=
      pos_of_mul_pos_left (zero_lt_one.trans_le h1) h0
    rw [sqInt_sum hV hK hμ hq, ← ENNReal.ofReal_inv_of_pos hT]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀' hT).2 h1)
  · by_cases hS : ∑ k, ‖q k z₀‖ ^ 2 = 0
    · simp [hS]
    refine le_iSup₂_of_le _ (sum_mem_of_isOrthonormalBasis hq
      fun k ↦ conj (q k z₀) / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜))
      (le_iSup_of_le (sum_conj_div_mul z₀ hS) ?_)
    rw [sqInt_sum hV hK hμ hq, sum_norm_sq_conj_div z₀ hS,
      ENNReal.ofReal_inv_of_pos (h0.lt_of_ne' hS), inv_inv]

/-- p. 435: the prediction polynomial is unique, and it is `K(z₀, z)/K(z₀, z₀)`. -/
theorem IsOrthonormalBasis.isPredictionPoly_iff (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (hq : IsOrthonormalBasis V μ q) (h1 : ∃ p ∈ V, p z₀ = 1) :
    IsPredictionPoly V μ z₀ p ↔ p = fun z ↦ bergmanKernel q z₀ z / bergmanKernel q z₀ z₀ := by
  have h0 : (0 : ℝ) ≤ ∑ k, ‖q k z₀‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS : ∑ k, ‖q k z₀‖ ^ 2 ≠ 0 := by
    intro hS
    obtain ⟨f, hf, hf1⟩ := h1
    obtain ⟨c, rfl⟩ := exists_coeff hq hf
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hS
    have : ∀ k, q k z₀ = 0 := fun k ↦ by simpa using hS k (Finset.mem_univ k)
    simp [this] at hf1
  set d : ι → 𝕜 := fun k ↦ conj (q k z₀) / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜) with hd
  have hP : (fun z ↦ bergmanKernel q z₀ z / bergmanKernel q z₀ z₀) =
      fun z ↦ ∑ k, d k * q k z := kernel_div_eq q z₀
  have hP1 : ∑ k, d k * q k z₀ = 1 := sum_conj_div_mul z₀ hS
  have hPi : sqInt μ (fun z ↦ ∑ k, d k * q k z) = (christoffel V μ z₀)⁻¹ := by
    rw [sqInt_sum hV hK hμ hq, hq.christoffel_eq hV hK hμ, bergmanKernel_self, RCLike.ofReal_re,
      sum_norm_sq_conj_div z₀ hS, ENNReal.ofReal_inv_of_pos (h0.lt_of_ne' hS)]
  have hmin : ∀ f ∈ V, f z₀ = 1 → sqInt μ (fun z ↦ ∑ k, d k * q k z) ≤ sqInt μ f := by
    intro f hf hf1
    rw [hPi, ENNReal.inv_le_iff_inv_le]
    exact le_iSup₂_of_le f hf (le_iSup_of_le hf1 le_rfl)
  rw [hP]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := exists_coeff hq hp.1
    have hle := hp.2.2 _ (sum_mem_of_isOrthonormalBasis hq d) hP1
    rw [sqInt_sum hV hK hμ hq, sqInt_sum hV hK hμ hq,
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle
    have hcross : ∑ k, (c k - d k) * conj (d k) = 0 := by
      have hconj : ∀ k, conj (d k) = q k z₀ / ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : 𝕜) := fun k ↦ by
        simp only [hd, map_div₀, RCLike.conj_conj, RCLike.conj_ofReal]
      have h2 : ∑ k, (c k - d k) * q k z₀ = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [hP1, sub_eq_zero]
        exact hp.2.1
      simp_rw [hconj, mul_div_assoc']
      rw [← Finset.sum_div, h2, zero_div]
    have hsum : ∑ k, ‖c k‖ ^ 2 = ∑ k, ‖d k‖ ^ 2 + ∑ k, ‖c k - d k‖ ^ 2 := by
      have h3 : ∀ k, ‖c k‖ ^ 2 =
          ‖d k‖ ^ 2 + 2 * RCLike.re ((c k - d k) * conj (d k)) + ‖c k - d k‖ ^ 2 := fun k ↦ by
        have := norm_add_sq (𝕜 := 𝕜) (d k) (c k - d k)
        rwa [add_sub_cancel, RCLike.inner_apply] at this
      simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, hcross]
      simp
    have he : ∑ k, ‖c k - d k‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at he
    have hcd : c = d := funext fun k ↦ by
      simpa [sub_eq_zero] using he k (Finset.mem_univ k)
    rw [hcd]
  · subst hp
    exact ⟨sum_mem_of_isOrthonormalBasis hq d, hP1, hmin⟩

/-- For a definite measure the prediction polynomial is unique. -/
theorem IsDefinite.existsUnique_isPredictionPoly [FiniteDimensional 𝕜 V]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ)
    (h1 : ∃ p ∈ V, p z₀ = 1) : ∃! p, IsPredictionPoly V μ z₀ p := by
  obtain ⟨q, hq⟩ := h.exists_isOrthonormalBasis hV hK hμ
  exact ⟨_, (hq.isPredictionPoly_iff hV hK hμ h1).2 rfl,
    fun p hp ↦ (hq.isPredictionPoly_iff hV hK hμ h1).1 hp⟩

/-- A prediction polynomial is orthogonal to the functions of `V` that vanish at `z₀`. -/
theorem IsPredictionPoly.integral_conj_mul_eq_zero (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : IsPredictionPoly V μ z₀ p) {h : E → 𝕜}
    (hh : h ∈ V) (h₀ : h z₀ = 0) : ∫ z, conj (p z) * h z ∂μ = 0 := by
  set I := ∫ z, conj (p z) * h z ∂μ
  have hpc := hV _ hp.1
  have hhc := hV _ hh
  have hph := integrable_mul_of_continuous hK hμ hpc hhc
  have hsq : ∀ f : E → 𝕜, Continuous f → Integrable (fun z ↦ ‖f z‖ ^ 2) μ := fun f hf ↦ by
    have := (integrable_mul_of_continuous hK hμ hf hf).norm
    simpa [sq] using this
  set J := ∫ z, ‖h z‖ ^ 2 ∂μ with hJ
  have : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have key : ∀ c : 𝕜, 0 ≤ 2 * RCLike.re (c * I) + ‖c‖ ^ 2 * J := by
    intro c
    have hle := hp.2.2 (p + c • h) (V.add_mem hp.1 (V.smul_mem c hh)) (by simp [hp.2.1, h₀])
    have hc2 : Continuous (p + c • h) := hpc.add (hhc.const_smul c)
    rw [sqInt_eq_ofReal hK hμ hpc, sqInt_eq_ofReal hK hμ hc2,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
    have hpt : ∀ z, ‖(p + c • h) z‖ ^ 2 =
        ‖p z‖ ^ 2 + 2 * RCLike.re (c * (conj (p z) * h z)) + ‖c‖ ^ 2 * ‖h z‖ ^ 2 := fun z ↦ by
      have := norm_add_sq (𝕜 := 𝕜) (p z) (c * h z)
      rw [RCLike.inner_apply, norm_mul, mul_pow, mul_assoc c, mul_comm (h z)] at this
      exact this
    have hre : Integrable (fun z ↦ RCLike.re (c * (conj (p z) * h z))) μ := (hph.const_mul c).re
    have h2 : ∫ z, RCLike.re (c * (conj (p z) * h z)) ∂μ = RCLike.re (c * I) := by
      rw [integral_re (hph.const_mul c), integral_const_mul]
    have h12 : Integrable (fun z ↦ ‖p z‖ ^ 2 + 2 * RCLike.re (c * (conj (p z) * h z))) μ :=
      (hsq p hpc).add (hre.const_mul 2)
    simp_rw [hpt] at hle
    rw [integral_add h12 ((hsq h hhc).const_mul _), integral_add (hsq p hpc) (hre.const_mul 2),
      integral_const_mul, integral_const_mul, h2, ← hJ] at hle
    linarith
  set t : ℝ := (J + 1)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have htJ : t * J ≤ 1 := by
    rw [ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h3 := key (-(t : 𝕜) * conj I)
  have h4 : RCLike.re (-(t : 𝕜) * conj I * I) = -(t * ‖I‖ ^ 2) := by
    rw [mul_assoc, RCLike.conj_mul, neg_mul, map_neg]
    norm_cast
  have h5 : ‖-(t : 𝕜) * conj I‖ = t * ‖I‖ := by
    rw [norm_mul, norm_neg, RCLike.norm_conj, RCLike.norm_of_nonneg ht0.le]
  rw [h4, h5] at h3
  have h6 : t * ‖I‖ ^ 2 ≤ 0 := by
    have : (t * ‖I‖) ^ 2 * J ≤ t * ‖I‖ ^ 2 := by
      calc (t * ‖I‖) ^ 2 * J = (t * ‖I‖ ^ 2) * (t * J) := by ring
        _ ≤ (t * ‖I‖ ^ 2) * 1 := by gcongr
        _ = t * ‖I‖ ^ 2 := mul_one _
    linarith
  have h7 : ‖I‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h6 ht0
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _)))

/-- p. 433: the kernel in terms of the Gram matrix of any basis. -/
theorem IsOrthonormalBasis.bergmanKernel_eq_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K)
    (hq : IsOrthonormalBasis V μ q) (b : Module.Basis κ 𝕜 V) (w z : E) :
    bergmanKernel q w z = (fun i ↦ (b i : E → 𝕜) z) ⬝ᵥ
      (gram (fun i ↦ (b i : E → 𝕜)) μ)⁻¹ *ᵥ fun i ↦ conj ((b i : E → 𝕜) w) := by
  have hb : ∀ i, Continuous (b i : E → 𝕜) := fun i ↦ hV _ (b i).property
  have hli : LinearIndependent 𝕜 q := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have h1 := sqInt_sum hV hK hμ hq c
    have h2 : (fun z ↦ ∑ k, c k * q k z) = fun _ ↦ 0 := funext fun z ↦ by
      simpa using congrFun hc z
    rw [h2, sqInt] at h1
    have h3 : ∑ k, ‖c k‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 (by simpa using h1.symm)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
      (le_antisymm h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact fun k ↦ by simpa using h4 k (Finset.mem_univ k)
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hq.span_eq, Module.finrank_eq_card_basis b]
  set C : Matrix κ ι 𝕜 := Matrix.of fun i k ↦ b.repr ⟨q k, mem_of_isOrthonormalBasis hq k⟩ i
  have hqb : ∀ k z, q k z = ∑ i, C i k * (b i : E → 𝕜) z := fun k z ↦ by
    have := congrArg (fun v : V ↦ (v : E → 𝕜) z)
      (b.sum_repr ⟨q k, mem_of_isOrthonormalBasis hq k⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  set G := gram (fun i ↦ (b i : E → 𝕜)) μ with hG
  have hgram : Cᴴ * G * C = 1 := by
    rw [← hq.gram_eq]
    ext k l
    have hi : ∀ i j, Integrable (fun z ↦ conj (C i k) * C j l *
        (conj ((b i : E → 𝕜) z) * (b j : E → 𝕜) z)) μ := fun i j ↦
      (integrable_mul_of_continuous hK hμ (hb i) (hb j)).const_mul _
    have h1 : ∀ z, conj (q k z) * q l z = ∑ j, ∑ i, conj (C i k) * C j l *
        (conj ((b i : E → 𝕜) z) * (b j : E → 𝕜) z) := fun z ↦ by
      rw [hqb k z, hqb l z, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul]; ring
    simp only [gram, Matrix.of_apply, h1]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hi i j, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hi i j, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, Matrix.conjTranspose_apply, hG]
    simp only [gram, Matrix.of_apply, RCLike.star_def]
    ring
  have hinv : G⁻¹ = C * Cᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard] at hgram
    rwa [Matrix.mul_assoc] at hgram
  rw [hinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, bergmanKernel, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : Matrix.vecMul (fun i ↦ (b i : E → 𝕜) z) C k = q k z := by
    simp only [Matrix.vecMul, dotProduct, hqb k z, mul_comm]
  have h2 : (Cᴴ *ᵥ fun i ↦ conj ((b i : E → 𝕜) w)) k = conj (q k w) := by
    simp only [Matrix.mulVec, dotProduct, hqb k w, map_sum, map_mul, Matrix.conjTranspose_apply,
      RCLike.star_def]
  rw [h1, h2, mul_comm]

/-- The value `K(z₀, z₀)` in terms of the Gram matrix of any basis. -/
theorem IsDefinite.christoffel_eq_gram (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ) (b : Module.Basis ι 𝕜 V) (z₀ : E) :
    christoffel V μ z₀ = ENNReal.ofReal (RCLike.re ((fun i ↦ (b i : E → 𝕜) z₀) ⬝ᵥ
      (gram (fun i ↦ (b i : E → 𝕜)) μ)⁻¹ *ᵥ fun i ↦ conj ((b i : E → 𝕜) z₀))) := by
  have := b.finiteDimensional_of_finite
  obtain ⟨q, hq⟩ := h.exists_isOrthonormalBasis hV hK hμ
  rw [hq.christoffel_eq hV hK hμ, hq.bergmanKernel_eq_gram hV hK hμ b]

end OptPred
