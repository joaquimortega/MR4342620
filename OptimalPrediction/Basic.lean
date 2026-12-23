/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Defs
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The two extremal problems: first properties

The several forms of (1), (2) and (9), existence of the extremal and of the prediction polynomials,
and the Gram matrix.

## Implementation notes

* The attained minima are both instances of `exists_min`: the nearest point of the range of a linear
  map from `V` to `C(K, 𝕜)`, respectively to `L²(μ)`.
* `finrank_mvPolyFun` is `TauCeti.finrank_restrictTotalDegree` transported along the injective map
  from polynomials to functions.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial Matrix

namespace OptPred

/-! ### Polynomials -/

theorem mem_polyFun_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f : 𝕜 → 𝕜} :
    f ∈ polyFun 𝕜 n ↔ ∃ p : 𝕜[X], p.natDegree ≤ n ∧ f = fun z ↦ p.eval z := by
  simp only [polyFun, Submodule.mem_map, Polynomial.mem_degreeLE,
    ← Polynomial.natDegree_le_iff_degree_le]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ eq_comm

theorem mem_mvPolyFun_iff {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {f : (Fin d → 𝕜) → 𝕜} :
    f ∈ mvPolyFun 𝕜 d n ↔
      ∃ p : MvPolynomial (Fin d) 𝕜, p.totalDegree ≤ n ∧ f = fun z ↦ MvPolynomial.eval z p := by
  simp only [mvPolyFun, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ eq_comm

instance {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : FiniteDimensional 𝕜 (polyFun 𝕜 n) := by
  have : FiniteDimensional 𝕜 (Polynomial.degreeLE 𝕜 n) := by
    rw [Polynomial.degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_finset 𝕜 _
  exact Module.Finite.map _ _

instance {𝕜 : Type*} [RCLike 𝕜] (d n : ℕ) : FiniteDimensional 𝕜 (mvPolyFun 𝕜 d n) :=
  Module.Finite.map (MvPolynomial.restrictTotalDegree (Fin d) 𝕜 n) _

theorem continuous_of_mem_polyFun {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f : 𝕜 → 𝕜}
    (hf : f ∈ polyFun 𝕜 n) : Continuous f := by
  obtain ⟨p, -, rfl⟩ := mem_polyFun_iff.1 hf
  exact p.continuous

theorem continuous_of_mem_mvPolyFun {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {f : (Fin d → 𝕜) → 𝕜}
    (hf : f ∈ mvPolyFun 𝕜 d n) : Continuous f := by
  obtain ⟨p, -, rfl⟩ := mem_mvPolyFun_iff.1 hf
  exact p.continuous_eval

theorem one_mem_polyFun {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : (fun _ ↦ 1) ∈ polyFun 𝕜 n :=
  mem_polyFun_iff.2 ⟨1, by simp, by simp⟩

theorem one_mem_mvPolyFun {𝕜 : Type*} [RCLike 𝕜] (d n : ℕ) : (fun _ ↦ 1) ∈ mvPolyFun 𝕜 d n :=
  mem_mvPolyFun_iff.2 ⟨1, by simp, by simp⟩

/-- The monomials `1, z, …, zⁿ` are a basis of the polynomials of degree at most `n`. -/
theorem exists_monomialBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ b : Module.Basis (Fin (n + 1)) 𝕜 (polyFun 𝕜 n),
      ∀ i, (b i : 𝕜 → 𝕜) = fun z ↦ z ^ (i : ℕ) := by
  have hinj : Function.Injective
      (LinearMap.pi fun z ↦ Polynomial.leval z : 𝕜[X] →ₗ[𝕜] 𝕜 → 𝕜) :=
    fun p q hpq ↦ Polynomial.funext fun z ↦ congrFun hpq z
  refine ⟨((Polynomial.degreeLT.basis 𝕜 (n + 1)).map
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)).map
    (Submodule.equivMapOfInjective _ hinj _), fun i ↦ ?_⟩
  ext z
  change Polynomial.eval z (Polynomial.degreeLT.basis 𝕜 (n + 1) i : 𝕜[X]) = z ^ (i : ℕ)
  simp [Polynomial.degreeLT.basis_val]

/-- p. 432: the dimension of the space of the polynomials of degree at most `n`. -/
theorem finrank_mvPolyFun (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    Module.finrank 𝕜 (mvPolyFun 𝕜 d n) = (n + d).choose d := by
  have hinj : Function.Injective (LinearMap.pi fun z ↦ (MvPolynomial.aeval z).toLinearMap :
      MvPolynomial (Fin d) 𝕜 →ₗ[𝕜] (Fin d → 𝕜) → 𝕜) :=
    fun p q hpq ↦ MvPolynomial.funext fun z ↦ by simpa using congrFun hpq z
  rw [mvPolyFun, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {p q : E → 𝕜}

/-! ### Homogeneity -/

private theorem supNorm_smul (K : Set E) (c : 𝕜) (p : E → 𝕜) :
    supNorm K (c • p) = ‖c‖ₑ * supNorm K p := by
  simp only [supNorm, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]

/-- The two forms of an extremal value, for a size `F` which is homogeneous of degree `k`. -/
private theorem iSup_inv_eq_iSup_div (F : (E → 𝕜) → ℝ≥0∞) {k : ℕ} (hk : k ≠ 0)
    (hF : ∀ (c : 𝕜) p, F (c • p) = ‖c‖ₑ ^ k * F p) :
    ⨆ p ∈ V, ⨆ _ : p z₀ = 1, (F p)⁻¹ = ⨆ p ∈ V, ‖p z₀‖ₑ ^ k / F p := by
  refine le_antisymm (iSup₂_le fun p hp ↦ iSup_le fun h1 ↦ le_iSup₂_of_le p hp (by simp [h1]))
    (iSup₂_le fun p hp ↦ ?_)
  by_cases h0 : p z₀ = 0
  · simp [h0, hk]
  refine le_iSup₂_of_le ((p z₀)⁻¹ • p) (V.smul_mem _ hp) (le_iSup_of_le (by simp [h0]) ?_)
  have ha : ‖p z₀‖ₑ ≠ 0 := by simpa using h0
  rw [hF, eNorm_inv h0, ← ENNReal.inv_pow,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp [ha])), inv_inv, div_eq_mul_inv]

/-! ### Growth -/

/-- (1) and (2) have the same value. -/
theorem growth_eq_iSup_div (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ = ⨆ p ∈ V, ‖p z₀‖ₑ / supNorm K p := by
  simpa only [growth, pow_one] using
    iSup_inv_eq_iSup_div (V := V) (z₀ := z₀) (supNorm K) one_ne_zero
      fun c p ↦ by rw [pow_one, supNorm_smul]

/-- The maximal growth is the supremum of `|p(z₀)|` over the `p` with `‖p‖_K ≤ 1`. -/
theorem growth_eq_iSup_enorm (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ = ⨆ p ∈ V, ⨆ _ : supNorm K p ≤ 1, ‖p z₀‖ₑ := by
  refine le_antisymm (iSup₂_le fun p hp ↦ iSup_le fun h1 ↦ ?_)
    (iSup₂_le fun p hp ↦ iSup_le fun h1 ↦ ?_)
  · have hc : ∀ x : ℝ, 0 ≤ x → ‖(x : 𝕜)‖ₑ = ENNReal.ofReal x := fun x hx ↦ by
      rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hx]
    have key : ∀ c : 𝕜, ‖c‖ₑ * supNorm K p ≤ 1 →
        ‖c‖ₑ ≤ ⨆ q ∈ V, ⨆ _ : supNorm K q ≤ 1, ‖q z₀‖ₑ := fun c h ↦
      le_iSup₂_of_le (c • p) (V.smul_mem c hp)
        (le_iSup_of_le (by rwa [supNorm_smul]) (by simp [h1]))
    rcases eq_or_ne (supNorm K p) ∞ with htop | htop
    · simp [htop]
    rcases eq_or_ne (supNorm K p) 0 with h0 | h0
    · rw [h0, ENNReal.inv_zero, top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      have := key ((r : ℝ) : 𝕜) (by simp [h0])
      rwa [hc _ r.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this
    have hx : ‖(((supNorm K p).toReal⁻¹ : ℝ) : 𝕜)‖ₑ = (supNorm K p)⁻¹ := by
      rw [hc _ (by positivity), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop),
        ENNReal.ofReal_toReal htop]
    rw [← hx]
    exact key _ (by rw [hx, ENNReal.inv_mul_cancel h0 htop])
  · rw [growth_eq_iSup_div]
    refine le_iSup₂_of_le p hp ?_
    simpa using ENNReal.div_le_div_left h1 ‖p z₀‖ₑ

/-- The right-hand side of Proposition 2.1. -/
theorem growth_sq_eq (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ ^ 2 = ⨆ p ∈ V, ⨆ _ : p z₀ = 1, (supNorm K p ^ 2)⁻¹ := by
  simp only [growth, ENNReal.inv_pow, ENNReal.iSup_pow_of_ne_zero two_ne_zero]

theorem IsExtremalPoly.growth_eq (hp : IsExtremalPoly V K z₀ p) :
    growth V K z₀ = (supNorm K p)⁻¹ := le_antisymm
    (iSup₂_le fun q hq ↦ iSup_le fun h ↦ ENNReal.inv_le_inv.2 (hp.2.2 q hq h))
    (le_iSup₂_of_le p hp.1 (le_iSup_of_le hp.2.1 le_rfl))

theorem isExtremalPoly_iff : IsExtremalPoly V K z₀ p ↔
    p ∈ V ∧ p z₀ = 1 ∧ growth V K z₀ = (supNorm K p)⁻¹ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.growth_eq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q hq hq1 ↦ ?_⟩⟩
  rw [← ENNReal.inv_le_inv, ← h3]
  exact le_iSup₂_of_le q hq (le_iSup_of_le hq1 le_rfl)

/-- A linear map into a normed space attains the minimum of the norm on the affine hyperplane
`φ = 1` of a finite-dimensional space. -/
private theorem exists_min {W F : Type*} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : W →ₗ[𝕜] F) (φ : W →ₗ[𝕜] 𝕜) {w₀ : W}
    (h : φ w₀ = 1) : ∃ p, φ p = 1 ∧ ∀ q, φ q = 1 → ‖T p‖ ≤ ‖T q‖ := by
  let R := LinearMap.range T
  have : ProperSpace R := FiniteDimensional.proper 𝕜 R
  let S : Submodule 𝕜 R := (LinearMap.ker φ).map T.rangeRestrict
  have hS : IsClosed (S : Set R) := S.isClosed_of_finiteDimensional
  obtain ⟨s, hs, hd⟩ := hS.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ (T.rangeRestrict w₀)
  obtain ⟨k, hk, rfl⟩ := hs
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hk
  refine ⟨w₀ - k, by rw [map_sub, h, hk, sub_zero], fun q hq ↦ ?_⟩
  have := Metric.infDist_le_dist_of_mem (x := T.rangeRestrict w₀) (s := (S : Set R))
    (y := T.rangeRestrict (w₀ - q)) ⟨w₀ - q, by simp [h, hq], rfl⟩
  rw [hd, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, sub_sub_cancel] at this
  exact this

section Topology

variable [TopologicalSpace E] [FiniteDimensional 𝕜 V]

/-- There is a polynomial of extremal growth. The set `K` need not be determining. -/
theorem exists_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : ∃ p, IsExtremalPoly V K z₀ p := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let T : V →ₗ[𝕜] C(K, 𝕜) :=
    { toFun := fun p ↦ ⟨fun z ↦ (p : E → 𝕜) z, (hV _ p.property).comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : ∀ p : V, supNorm K (p : E → 𝕜) = ‖T p‖ₑ := fun p ↦ by
    rw [ContinuousMap.eNorm_eq_iSup_eNorm, supNorm, iSup_subtype']
    rfl
  obtain ⟨w, hw, hw1⟩ := h1
  obtain ⟨p, hp, h⟩ := exists_min T ((LinearMap.proj z₀ : (E → 𝕜) →ₗ[𝕜] 𝕜) ∘ₗ V.subtype)
    (w₀ := ⟨w, hw⟩) hw1
  refine ⟨p, p.property, hp, fun q hq hq1 ↦ ?_⟩
  rw [hT p, hT ⟨q, hq⟩, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h ⟨q, hq⟩ hq1)

end Topology

/-! ### Variance -/

variable [MeasurableSpace E] {μ : Measure E}

private theorem sqInt_smul (μ : Measure E) (c : 𝕜) (p : E → 𝕜) :
    sqInt μ (c • p) = ‖c‖ₑ ^ 2 * sqInt μ p := by
  simp only [sqInt, Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)

/-- The two lines of (9) agree. -/
theorem christoffel_eq_iSup_div (V : Submodule 𝕜 (E → 𝕜)) (μ : Measure E) (z₀ : E) :
    christoffel V μ z₀ = ⨆ p ∈ V, ‖p z₀‖ₑ ^ 2 / sqInt μ p :=
  iSup_inv_eq_iSup_div (sqInt μ) two_ne_zero (sqInt_smul μ)

theorem IsPredictionPoly.christoffel_eq (hp : IsPredictionPoly V μ z₀ p) :
    christoffel V μ z₀ = (sqInt μ p)⁻¹ := le_antisymm
    (iSup₂_le fun q hq ↦ iSup_le fun h ↦ ENNReal.inv_le_inv.2 (hp.2.2 q hq h))
    (le_iSup₂_of_le p hp.1 (le_iSup_of_le hp.2.1 le_rfl))

/-- p. 435: `∫ |P|² dμ = 1/K(z₀, z₀)`. -/
theorem IsPredictionPoly.sqInt_eq (hp : IsPredictionPoly V μ z₀ p) :
    sqInt μ p = (christoffel V μ z₀)⁻¹ := by
  rw [hp.christoffel_eq, inv_inv]

/-- When (9) is infinite, the prediction polynomials are those with `∫ |p|² dμ = 0`. -/
theorem isPredictionPoly_iff_of_christoffel_eq_top (h : christoffel V μ z₀ = ∞) :
    IsPredictionPoly V μ z₀ p ↔ p ∈ V ∧ p z₀ = 1 ∧ sqInt μ p = 0 :=
  ⟨fun hp ↦ ⟨hp.1, hp.2.1, by rw [hp.sqInt_eq, h, ENNReal.inv_top]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q _ _ ↦ by simp [h3]⟩⟩

theorem isOptimalMeasure_iff : IsOptimalMeasure V K z₀ μ ↔
    μ ∈ probOn K ∧ christoffel V μ z₀ = ⨅ ν ∈ probOn K, christoffel V ν z₀ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm (le_iInf₂ h2) (iInf₂_le μ h1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ν hν ↦ h2 ▸ iInf₂_le ν hν⟩⟩

theorem sqInt_le_supNorm_sq (hμ : μ ∈ probOn K) (p : E → 𝕜) : sqInt μ p ≤ supNorm K p ^ 2 := by
  have := hμ.1
  calc sqInt μ p ≤ ∫⁻ _, supNorm K p ^ 2 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [show ∀ᵐ z ∂μ, z ∈ K from hμ.2] with z hz
        gcongr
        exact le_iSup₂ (f := fun z (_ : z ∈ K) ↦ ‖p z‖ₑ) z hz
    _ = supNorm K p ^ 2 := by simp

/-- p. 437: the maximum of `∫ |p|² dμ` over the probability measures on `K` is `‖p‖_K²`. -/
theorem iSup_sqInt_eq [MeasurableSingletonClass E] (K : Set E) (p : E → 𝕜) :
    ⨆ μ ∈ probOn K, sqInt μ p = supNorm K p ^ 2 := by
  refine le_antisymm (iSup₂_le fun μ hμ ↦ sqInt_le_supNorm_sq hμ p) ?_
  have h : ∀ z ∈ K, ‖p z‖ₑ ^ 2 ≤ ⨆ μ ∈ probOn K, sqInt μ p := fun z hz ↦ by
    refine le_iSup₂_of_le (Measure.dirac z) ⟨inferInstance, ?_⟩ (by simp [sqInt])
    simp [hz]
  have h2 : supNorm K p ≤ (⨆ μ ∈ probOn K, sqInt μ p) ^ ((2 : ℝ)⁻¹) := by
    refine iSup₂_le fun z hz ↦ ?_
    rw [ENNReal.le_rpow_inv_iff (by norm_num)]
    exact_mod_cast h z hz
  rw [ENNReal.le_rpow_inv_iff (by norm_num)] at h2
  exact_mod_cast h2

/-- The simple inequality of Proposition 2.1. -/
theorem growth_sq_le_christoffel (V : Submodule 𝕜 (E → 𝕜)) (hμ : μ ∈ probOn K) (z₀ : E) :
    growth V K z₀ ^ 2 ≤ christoffel V μ z₀ := by
  rw [growth_sq_eq]
  exact iSup₂_mono fun p _ ↦ iSup_mono fun _ ↦ ENNReal.inv_le_inv.2 (sqInt_le_supNorm_sq hμ p)

section Topology

variable [TopologicalSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem exists_ae_norm_le (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : Continuous p) :
    ∃ C, ∀ᵐ z ∂μ, ‖p z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image hp).isBounded.exists_norm_le
  refine ⟨C, ?_⟩
  filter_upwards [show ∀ᵐ z ∂μ, z ∈ K from hμ.2] with z hz using hC _ ⟨z, hz, rfl⟩

theorem integrable_mul_of_continuous (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : Continuous p)
    (hq : Continuous q) : Integrable (fun z ↦ conj (p z) * q z) μ := by
  have := hμ.1
  obtain ⟨C, hC⟩ := exists_ae_norm_le hK hμ hp
  obtain ⟨D, hD⟩ := exists_ae_norm_le hK hμ hq
  refine Integrable.of_bound
    ((RCLike.continuous_conj.comp hp).mul hq).aestronglyMeasurable (C * D) ?_
  filter_upwards [hC, hD] with z h1 h2
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem sqInt_eq_ofReal (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : Continuous p) :
    sqInt μ p = ENNReal.ofReal (∫ z, ‖p z‖ ^ 2 ∂μ) := by
  have := hμ.1
  obtain ⟨C, hC⟩ := exists_ae_norm_le hK hμ hp
  have hi : Integrable (fun z ↦ ‖p z‖ ^ 2) μ := by
    refine Integrable.of_bound (hp.norm.pow 2).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦ by positivity)]
  exact lintegral_congr fun z ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The quadratic form of the Gram matrix. -/
theorem re_dotProduct_gram_mulVec {ι : Type*} [Fintype ι] {b : ι → E → 𝕜}
    (hb : ∀ i, Continuous (b i)) (hK : IsCompact K) (hμ : μ ∈ probOn K) (c : ι → 𝕜) :
    RCLike.re (star c ⬝ᵥ gram b μ *ᵥ c) = ∫ z, ‖∑ i, c i * b i z‖ ^ 2 ∂μ := by
  have hi : ∀ i j, Integrable (fun z ↦ conj (b i z) * b j z) μ := fun i j ↦
    integrable_mul_of_continuous hK hμ (hb i) (hb j)
  have h1 : star c ⬝ᵥ gram b μ *ᵥ c = ∫ z, ((‖∑ i, c i * b i z‖ ^ 2 : ℝ) : 𝕜) ∂μ := by
    have : ∀ z, ((‖∑ i, c i * b i z‖ ^ 2 : ℝ) : 𝕜)
        = ∑ i, ∑ j, conj (c i) * c j * (conj (b i z) * b j z) := fun z ↦ by
      push_cast
      rw [← RCLike.conj_mul, map_sum, Finset.sum_mul_sum]
      simp only [map_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi i j).const_mul _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    simp only [gram, Pi.star_apply, RCLike.star_def, Matrix.of_apply]
    ring
  rw [h1, integral_ofReal, RCLike.ofReal_re]

/-- A measure is definite if and only if its Gram matrix is non-singular. -/
theorem isDefinite_iff_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K) (b : Module.Basis ι 𝕜 V) :
    IsDefinite V μ ↔ (gram (fun i ↦ (b i : E → 𝕜)) μ).det ≠ 0 := by
  have hb : ∀ i, Continuous (b i : E → 𝕜) := fun i ↦ hV _ (b i).property
  have hsum : ∀ (c : ι → 𝕜) z,
      ((∑ i, c i • b i : V) : E → 𝕜) z = ∑ i, c i * (b i : E → 𝕜) z := fun c z ↦ by
    simp [Finset.sum_apply]
  constructor
  · intro h hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hq := re_dotProduct_gram_mulVec hb hK hμ c
    simp only [hc, dotProduct_zero, map_zero, ← hsum] at hq
    have h0 : ((∑ i, c i • b i : V) : E → 𝕜) = 0 := by
      refine h _ (Submodule.coe_mem _) ?_
      rw [sqInt_eq_ofReal hK hμ (hV _ (Submodule.coe_mem _)), ← hq, ENNReal.ofReal_zero]
    rw [ZeroMemClass.coe_eq_zero] at h0
    exact hc0 (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h0))
  · intro hdet p hp h0
    set c : ι → 𝕜 := ⇑(b.repr ⟨p, hp⟩) with hcdef
    have hpc : ∀ z, p z = ∑ i, c i * (b i : E → 𝕜) z := fun z ↦ by
      rw [← hsum, b.sum_repr]
    have hae : ∀ᵐ z ∂μ, p z = 0 := by
      rw [sqInt, lintegral_eq_zero_iff ((hV p hp).eNorm.measurable.pow_const 2)] at h0
      filter_upwards [h0] with z hz
      simpa using hz
    have hc : gram (fun i ↦ (b i : E → 𝕜)) μ *ᵥ c = 0 := by
      funext i
      have hi : ∀ j, Integrable (fun z ↦ conj ((b i : E → 𝕜) z) * (b j : E → 𝕜) z * c j) μ :=
        fun j ↦ (integrable_mul_of_continuous hK hμ (hb i) (hb j)).mul_const _
      simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Pi.zero_apply,
        ← integral_mul_const]
      rw [← integral_finsetSum _ fun j _ ↦ hi j]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have : ∑ j, conj ((b i : E → 𝕜) z) * (b j : E → 𝕜) z * c j
          = conj ((b i : E → 𝕜) z) * p z := by
        rw [hpc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp [this, hz]
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet hc
    funext z
    simp [hpc, this]

variable [FiniteDimensional 𝕜 V]

theorem exists_isPredictionPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (h1 : ∃ p ∈ V, p z₀ = 1) : ∃ p, IsPredictionPoly V μ z₀ p := by
  have := hμ.1
  have hL : ∀ p : V, MemLp (p : E → 𝕜) 2 μ := fun p ↦ by
    obtain ⟨C, hC⟩ := exists_ae_norm_le hK hμ (hV _ p.property)
    exact MemLp.of_bound (hV _ p.property).aestronglyMeasurable C hC
  let T : V →ₗ[𝕜] Lp 𝕜 2 μ :=
    { toFun := fun p ↦ (hL p).toLp _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : ∀ p : V, sqInt μ (p : E → 𝕜) = ‖T p‖ₑ ^ 2 := fun p ↦ by
    change _ = ‖(hL p).toLp _‖ₑ ^ 2
    rw [Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      (hL p).aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp [sqInt]
  obtain ⟨w, hw, hw1⟩ := h1
  obtain ⟨p, hp, h⟩ := exists_min T ((LinearMap.proj z₀ : (E → 𝕜) →ₗ[𝕜] 𝕜) ∘ₗ V.subtype)
    (w₀ := ⟨w, hw⟩) hw1
  refine ⟨p, p.property, hp, fun q hq hq1 ↦ ?_⟩
  rw [hT p, hT ⟨q, hq⟩, ← ofReal_norm, ← ofReal_norm]
  gcongr
  exact h ⟨q, hq⟩ hq1

end Topology

end OptPred
