/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Proposition 2.1: the minimal variance is the square of the maximal growth

The minimax theorem is applied to the convex hull of the Gram matrices of the point masses, a
compact convex set in a space of finite dimension.

## Implementation notes

For a basis `b` of `V` the function `F(G, c) = Re(c* G c)` replaces `f(μ, p) = ∫|p|² dμ`: the
minimax theorem is applied to `F` on the convex hull `Y` of the matrices `gram b δ_x`, `x ∈ K`, and
the affine set `X` of the coefficients of the `p ∈ V` with `p(z₀) = 1`. As `X` is not compact,
`Sion.exists_lt_iInf_of_lt_iInf_of_finite` is used with a finite subcover of the compact set `Y`.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Matrix

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E}
  [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E] {μ : Measure E}

/-- The Gram matrix of a probability measure on `K` is in the convex hull of the Gram matrices of
the point masses of `K`. -/
theorem gram_mem_convexHull {ι : Type*} [Finite ι] {b : ι → E → 𝕜} (hb : ∀ i, Continuous (b i))
    (hK : IsCompact K) (hμ : μ ∈ probOn K) :
    gram b μ ∈ convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K) := by
  cases nonempty_fintype ι
  have := hμ.1
  -- `Matrix` has no global norm, so we integrate in the space of functions `ι → ι → 𝕜`
  let Γ : E → ι → ι → 𝕜 := fun x i j ↦ conj (b i x) * b j x
  have hΓ : Continuous Γ := continuous_pi fun i ↦ continuous_pi fun j ↦
    (RCLike.continuous_conj.comp (hb i)).mul (hb j)
  have hi (i j) : Integrable (fun z ↦ Γ z i j) μ :=
    integrable_mul_of_continuous hK hμ (hb i) (hb j)
  have hmem : ∫ x, Γ x ∂μ ∈ convexHull ℝ (Γ '' K) := by
    refine (convex_convexHull ℝ _).integral_mem (hK.image hΓ).convexHull.isClosed ?_
      (Integrable.of_eval fun i ↦ Integrable.of_eval (hi i))
    filter_upwards [show ∀ᵐ z ∂μ, z ∈ K from hμ.2] with z hz
    exact subset_convexHull _ _ (mem_image_of_mem Γ hz)
  have h := mem_image_of_mem
    (Matrix.ofLinearEquiv ℝ : (ι → ι → 𝕜) ≃ₗ[ℝ] Matrix ι ι 𝕜).toLinearMap hmem
  rw [LinearMap.image_convexHull, ← image_comp] at h
  convert h using 1
  · congr 1
    refine image_congr fun x _ ↦ ?_
    ext i j
    simp [gram, Γ]
  · ext i j
    refine Eq.symm (?_ : (∫ x, Γ x ∂μ) i j = ∫ x, Γ x i j ∂μ)
    rw [eval_integral fun i ↦ Integrable.of_eval (hi i), eval_integral (hi i)]

/-- Every matrix in this convex hull is the Gram matrix of a probability measure with finite
support in `K`. -/
theorem exists_gram_eq_of_mem_convexHull {ι : Type*} {b : ι → E → 𝕜}
    {G : Matrix ι ι 𝕜} (hG : G ∈ convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K)) :
    ∃ ν ∈ probOn K, gram b ν = G ∧ ∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0 := by
  classical
  obtain ⟨κ, _, w, g, hw, hw1, hg, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hG
  choose x hx hxg using hg
  obtain rfl : (fun k ↦ gram b (Measure.dirac (x k))) = g := funext hxg
  let ν : Measure E := ∑ k, ENNReal.ofReal (w k) • Measure.dirac (x k)
  have hν (A : Set E) (hA : ∀ k, x k ∉ A) : ν A = 0 := by simp [ν, hA]
  have hν1 : ν univ = 1 := by
    simp [ν, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw k, hw1]
  refine ⟨ν, ⟨⟨hν1⟩, hν _ fun k h ↦ h (hx k)⟩, ?_, Finset.univ.image x, ?_, hν _ fun k ↦ by simp⟩
  · ext i j
    have hi (f : E → 𝕜) (k : κ) : Integrable f (ENNReal.ofReal (w k) • Measure.dirac (x k)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    simp only [gram, ν, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [integral_finsetSum_measure fun k _ ↦ hi _ k]
    simp [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]
  · simpa [range_subset_iff] using hx

/-! ### The minimax step -/

section MinimaxStep

variable {ι : Type*} [Fintype ι]

/-- The minimax theorem for `F(G, c) = Re(c* G c)`: if every `c ∈ X` has some `G ∈ Y` with
`m ≤ F(G, c)`, then one `G ∈ Y` serves all `c ∈ X`. Only `Y` is compact. -/
private lemma exists_forall_le_re_dotProduct {Y : Set (Matrix ι ι 𝕜)}
    (hY : IsCompact Y) (cY : Convex ℝ Y) (neY : Y.Nonempty) {X : Set (ι → 𝕜)} (cX : Convex ℝ X)
    (hcv : ∀ G ∈ Y, ConvexOn ℝ univ fun c : ι → 𝕜 ↦ RCLike.re (star c ⬝ᵥ G *ᵥ c))
    {m : ℝ} (hm : ∀ c ∈ X, ∃ G ∈ Y, m ≤ RCLike.re (star c ⬝ᵥ G *ᵥ c)) :
    ∃ G ∈ Y, ∀ c ∈ X, m ≤ RCLike.re (star c ⬝ᵥ G *ᵥ c) := by
  by_contra! H
  have hc : Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ RCLike.re (star p.2 ⬝ᵥ p.1 *ᵥ p.2) := by
    fun_prop
  let f : Matrix ι ι 𝕜 → (ι → 𝕜) → ℝ := fun G c ↦ -RCLike.re (star c ⬝ᵥ G *ᵥ c)
  have hf1 (c) : Continuous fun G ↦ f G c := (hc.comp (Continuous.prodMk_left c)).neg
  have hf2 (G) : Continuous fun c ↦ f G c := (hc.comp (Continuous.prodMk_right G)).neg
  -- a finite subcover of `Y`
  obtain ⟨t, ht⟩ := hY.elim_finite_subcover (fun c : X ↦ {G | -m < f G c})
    (fun c ↦ isOpen_lt continuous_const (hf1 c)) fun G hG ↦ by
      obtain ⟨c, hc, h⟩ := H G hG
      exact mem_iUnion.2 ⟨⟨c, hc⟩, by simpa [f] using h⟩
  have hlin (c) : IsLinearMap ℝ fun G ↦ f G c :=
    ⟨fun A B ↦ by simp [f, Matrix.add_mulVec, dotProduct_add, add_comm],
     fun r A ↦ by simp [f, Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]⟩
  obtain ⟨c, hcX, h⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (X := Y) (Y := X) (f := f)
    neY hY (fun c _ ↦ (hf1 c).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun c _ ↦ (((hlin c).mk' _).convexOn cY).quasiconvexOn) cX
    (fun G _ ↦ (hf2 G).upperSemicontinuous.upperSemicontinuousOn _)
    (fun G hG ↦ ((hcv G hG).neg.subset (subset_univ _) cX).quasiconcaveOn) cY
    (s := Subtype.val '' (t : Set X)) (t.finite_toSet.image _)
    (by rintro _ ⟨c, _, rfl⟩; exact c.property) (t := -m) fun G hG ↦ by
      obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (ht hG)
      exact ⟨c, ⟨c, hc, rfl⟩, h⟩
  obtain ⟨G, hG, h'⟩ := hm c hcX
  exact (h G hG).not_ge (neg_le_neg h')

end MinimaxStep

private lemma dirac_mem_probOn {x : E} (hx : x ∈ K) : Measure.dirac x ∈ probOn K :=
  ⟨inferInstance, by simp [hx]⟩

section GramHull

variable {ι : Type*} [Fintype ι] {b : ι → E → 𝕜}

omit [Fintype ι] [T2Space E] [BorelSpace E] in
private lemma continuous_gram_dirac [MeasurableSingletonClass E] (hb : ∀ i, Continuous (b i)) :
    Continuous fun x ↦ gram b (Measure.dirac x) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [gram, Matrix.of_apply, integral_dirac]
  exact (RCLike.continuous_conj.comp (hb i)).mul (hb j)

/-- `c ↦ Re(c* G c)` is convex for `G` in the convex hull: it is so for the point masses, where it
is `|∑ cᵢ bᵢ(x)|²`, and the set of the `G` with this property is convex. -/
private lemma convexOn_re_dotProduct (hb : ∀ i, Continuous (b i)) {G : Matrix ι ι 𝕜}
    (hG : G ∈ convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K)) :
    ConvexOn ℝ univ fun c : ι → 𝕜 ↦ RCLike.re (star c ⬝ᵥ G *ᵥ c) := by
  refine convexHull_min (t := {G : Matrix ι ι 𝕜 | ConvexOn ℝ univ
    fun c : ι → 𝕜 ↦ RCLike.re (star c ⬝ᵥ G *ᵥ c)}) ?_ ?_ hG
  · rintro _ ⟨x, -, rfl⟩
    rw [mem_ofPred_eq]
    let L : (ι → 𝕜) →ₗ[ℝ] 𝕜 := (Fintype.linearCombination 𝕜 fun i ↦ b i x).restrictScalars ℝ
    have h : ConvexOn ℝ univ fun c ↦ ‖L c‖ ^ 2 :=
      ((convexOn_univ_norm (E := 𝕜)).comp_linearMap L).pow (fun _ _ ↦ norm_nonneg _) 2
    refine h.congr fun c _ ↦ ?_
    rw [re_dotProduct_gram_mulVec hb (isCompact_singleton (x := x))
      (dirac_mem_probOn (mem_singleton x)), integral_dirac]
    simp [L, Fintype.linearCombination_apply]
  · intro A hA B hB r s hr hs _
    rw [mem_ofPred_eq] at *
    refine ((hA.smul hr).add (hB.smul hs)).congr fun c _ ↦ ?_
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, RCLike.smul_re]

end GramHull

variable [FiniteDimensional 𝕜 V]

/-- One measure for which `∫ |p|² dμ ≥ ‖p₀‖_K²` for all `p ∈ V` with `p(z₀) = 1`, where `p₀` is
extremal. -/
private lemma exists_forall_sq_le_sqInt (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) {p₀ : E → 𝕜} (hp : IsExtremalPoly V K z₀ p₀) :
    ∃ ν ∈ probOn K, (∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0) ∧
      ∀ p ∈ V, p z₀ = 1 → supNorm K p₀ ^ 2 ≤ sqInt ν p := by
  let B := Module.finBasis 𝕜 V
  let b : Fin (Module.finrank 𝕜 V) → E → 𝕜 := fun i ↦ (B i : E → 𝕜)
  have hb (i) : Continuous (b i) := hV _ (B i).property
  -- `P c` is the element of `V` with the coefficients `c`
  let P : (Fin (Module.finrank 𝕜 V) → 𝕜) →ₗ[𝕜] E → 𝕜 := V.subtype ∘ₗ B.equivFun.symm.toLinearMap
  have hPV (c) : P c ∈ V := (B.equivFun.symm c).property
  have hP (c) : P c = fun z ↦ ∑ i, c i * b i z := by
    ext z
    simp [P, b, B.equivFun_symm_apply]
  have hfin : supNorm K p₀ ≠ ∞ := by
    obtain ⟨C, hC⟩ := (hK.image (hV _ hp.1)).isBounded.exists_norm_le
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun z hz ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ (mem_image_of_mem _ hz))
  obtain ⟨G, hG, h⟩ := exists_forall_le_re_dotProduct
    (Y := convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K))
    (hK.image (continuous_gram_dirac hb)).convexHull (convex_convexHull _ _)
    (hne.image _).convexHull
    (X := {c | P c z₀ = 1})
    ((convex_singleton (1 : 𝕜)).linear_preimage ((LinearMap.proj z₀ ∘ₗ P).restrictScalars ℝ))
    (fun G hG ↦ convexOn_re_dotProduct hb hG) (m := (supNorm K p₀).toReal ^ 2) fun c hc ↦ by
      -- take the point mass at a maximum point of `|P c|`
      obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (hV _ (hPV c)).norm.continuousOn
      refine ⟨_, subset_convexHull _ _ (mem_image_of_mem _ hx), ?_⟩
      rw [re_dotProduct_gram_mulVec hb hK (dirac_mem_probOn hx), integral_dirac,
        ← congrFun (hP c) x]
      have h1 : supNorm K p₀ ≤ ENNReal.ofReal ‖P c x‖ :=
        (hp.2.2 _ (hPV c) hc).trans (iSup₂_le fun z hz ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hmax hz))
      gcongr
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) h1
  obtain ⟨ν, hν, rfl, hs⟩ := exists_gram_eq_of_mem_convexHull hG
  refine ⟨ν, hν, hs, fun p hpV hp1 ↦ ?_⟩
  have hc : P (B.equivFun ⟨p, hpV⟩) = p := by simp [P, -Module.Basis.equivFun_apply]
  have := h (B.equivFun ⟨p, hpV⟩) (by rwa [mem_ofPred_eq, hc])
  have hcp (z) : ∑ i, B.equivFun ⟨p, hpV⟩ i * b i z = p z := by rw [← congrFun (hP _), hc]
  simp_rw [re_dotProduct_gram_mulVec hb hK hν, hcp] at this
  rw [sqInt_eq_ofReal hK hν (hV p hpV), ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal this

/-- There is a probability measure with finite support in `K` whose variance is the square of the
maximal growth. -/
theorem exists_christoffel_eq_growth_sq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ∃ ν ∈ probOn K, (∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0) ∧
      christoffel V ν z₀ = growth V K z₀ ^ 2 := by
  by_cases h1 : ∃ p ∈ V, p z₀ = 1
  · obtain ⟨p₀, hp⟩ := exists_isExtremalPoly hV hK h1
    obtain ⟨ν, hν, hs, h⟩ := exists_forall_sq_le_sqInt hV hK hne hp
    refine ⟨ν, hν, hs, le_antisymm ?_ (growth_sq_le_christoffel V hν z₀)⟩
    rw [hp.growth_eq, ← ENNReal.inv_pow]
    exact iSup₂_le fun p hpV ↦ iSup_le fun hp1 ↦ ENNReal.inv_le_inv.2 (h p hpV hp1)
  · obtain ⟨x, hx⟩ := hne
    refine ⟨_, dirac_mem_probOn hx, ⟨{x}, by simpa, by simp⟩,
      le_antisymm ?_ (growth_sq_le_christoffel V (dirac_mem_probOn hx) z₀)⟩
    exact iSup₂_le fun p hpV ↦ iSup_le fun hp1 ↦ (h1 ⟨p, hpV, hp1⟩).elim

/-- **Proposition 2.1.** The minimal variance is the square of the maximal polynomial growth. The
two extrema are attained: `exists_isOptimalMeasure`, `exists_isExtremalPoly`. -/
theorem iInf_christoffel_eq_growth_sq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ⨅ μ ∈ probOn K, christoffel V μ z₀ = growth V K z₀ ^ 2 := by
  obtain ⟨ν, hν, -, h⟩ := exists_christoffel_eq_growth_sq hV hK hne z₀
  exact le_antisymm (h ▸ iInf₂_le ν hν) (le_iInf₂ fun μ hμ ↦ growth_sq_le_christoffel V hμ z₀)

/-- There is an optimal prediction measure, and one with finite support. -/
theorem exists_isOptimalMeasure (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ∃ μ, IsOptimalMeasure V K z₀ μ ∧ ∃ s : Finset E, ↑s ⊆ K ∧ μ (↑s)ᶜ = 0 := by
  obtain ⟨ν, hν, hs, h⟩ := exists_christoffel_eq_growth_sq hV hK hne z₀
  exact ⟨ν, ⟨hν, fun μ hμ ↦ h ▸ growth_sq_le_christoffel V hμ z₀⟩, hs⟩

/-- A measure is optimal if and only if its variance is the square of the maximal growth. -/
theorem isOptimalMeasure_iff_christoffel_eq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) :
    IsOptimalMeasure V K z₀ μ ↔ μ ∈ probOn K ∧ christoffel V μ z₀ = growth V K z₀ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, fun ν hν ↦ h.2 ▸ growth_sq_le_christoffel V hν z₀⟩⟩
  have hne : K.Nonempty := by
    have := h.1.1
    refine ne_empty_iff_nonempty.1 fun hK0 ↦ ?_
    simpa [hK0] using h.1.2
  obtain ⟨ν, hν, -, hν'⟩ := exists_christoffel_eq_growth_sq hV hK hne z₀
  exact le_antisymm (hν' ▸ h.2 ν hν) (growth_sq_le_christoffel V h.1 z₀)

end OptPred
