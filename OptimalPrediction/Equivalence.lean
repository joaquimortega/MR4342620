/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Kernel
public import OptimalPrediction.Minimax

/-!
# Theorem 2.2, Remark 2.3, Lemma 1.2 and the example in two variables

The first criterion of Theorem 2.2 is true. The second one, "if and only if there is an associated
prediction polynomial that is also a polynomial of extremal growth", is not sufficient:
`exists_isPredictionPoly_isExtremalPoly_not_isOptimalMeasure`.

## Implementation notes

* NOTEBOOK. The second criterion of Theorem 2.2 is false as printed: extremal growth of the
  prediction polynomial has to be completed by `|P| = ‖P‖_K` almost everywhere.
* In the proof of Lemma 1.2 the fact that a measure with `∫ |p|² dμ = 0`, `p ≠ 0`, is carried by the
  zeros of `p` in `K` (at most `n` points), used implicitly in the paper, is proved; `K` need not be
  compact.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {P : E → 𝕜}
  [MeasurableSpace E] {μ : Measure E}

/-- Theorem 2.2, sufficiency: a prediction polynomial whose sup norm is its `L²` norm. -/
theorem IsPredictionPoly.isOptimalMeasure (hμ : μ ∈ probOn K) (hP : IsPredictionPoly V μ z₀ P)
    (h : supNorm K P ^ 2 = sqInt μ P) : IsOptimalMeasure V K z₀ μ := by
  refine ⟨hμ, fun ν hν ↦ ?_⟩
  rw [hP.christoffel_eq, ← h]
  exact (ENNReal.inv_le_inv.2 (sqInt_le_supNorm_sq hν P)).trans
    (le_iSup₂_of_le P hP.1 (le_iSup_of_le hP.2.1 le_rfl))

/-- Theorem 2.2: such a prediction polynomial has extremal growth. -/
theorem IsPredictionPoly.isExtremalPoly (hμ : μ ∈ probOn K) (hP : IsPredictionPoly V μ z₀ P)
    (h : supNorm K P ^ 2 = sqInt μ P) : IsExtremalPoly V K z₀ P := by
  refine ⟨hP.1, hP.2.1, fun q hq hq1 ↦ (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  exact h ▸ (hP.2.2 q hq hq1).trans (sqInt_le_supNorm_sq hμ q)

variable [TopologicalSpace E] [T2Space E] [BorelSpace E]

section FiniteDimensional

variable [FiniteDimensional 𝕜 V]

/-- Theorem 2.2, necessity: for an optimal measure every polynomial of extremal growth is a
prediction polynomial, and its sup norm is its `L²` norm. -/
theorem IsOptimalMeasure.of_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : IsOptimalMeasure V K z₀ μ) (hP : IsExtremalPoly V K z₀ P) :
    IsPredictionPoly V μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := by
  obtain ⟨hprob, hc⟩ := (isOptimalMeasure_iff_christoffel_eq hV hK).1 hμ
  rw [hP.growth_eq, ← ENNReal.inv_pow] at hc
  have hmin : ∀ q ∈ V, q z₀ = 1 → supNorm K P ^ 2 ≤ sqInt μ q := fun q hq hq1 ↦
    ENNReal.inv_le_inv.1 (hc ▸ le_iSup₂_of_le q hq (le_iSup_of_le hq1 le_rfl))
  have heq : supNorm K P ^ 2 = sqInt μ P :=
    le_antisymm (hmin P hP.1 hP.2.1) (sqInt_le_supNorm_sq hprob P)
  exact ⟨⟨hP.1, hP.2.1, fun q hq hq1 ↦ heq ▸ hmin q hq hq1⟩, heq⟩

/-- **Theorem 2.2** (first criterion). -/
theorem isOptimalMeasure_iff_exists (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : IsOptimalMeasure V K z₀ μ ↔
      μ ∈ probOn K ∧ ∃ P, IsPredictionPoly V μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := by
  refine ⟨fun hμ ↦ ?_, fun ⟨hμ, _, hP, h⟩ ↦ hP.isOptimalMeasure hμ h⟩
  obtain ⟨P, hP⟩ := exists_isExtremalPoly hV hK h1
  exact ⟨hμ.1, P, hμ.of_isExtremalPoly hV hK hP⟩

omit [T2Space E] [BorelSpace E] [FiniteDimensional 𝕜 V] in
/-- If the `L²` norm of a continuous function is its sup norm on the compact set `K`, then its
modulus is the sup norm almost everywhere. -/
private theorem ae_enorm_eq_supNorm (hK : IsCompact K) (hμ : μ ∈ probOn K) (hP : Continuous P)
    (h : supNorm K P ^ 2 = sqInt μ P) : ∀ᵐ z ∂μ, ‖P z‖ₑ = supNorm K P := by
  have := hμ.1
  have htop : supNorm K P ≠ ∞ := by
    obtain ⟨C, hC⟩ := (hK.image hP).isBounded.exists_norm_le
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun z hz ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ ⟨z, hz, rfl⟩)
  have hle : (fun z ↦ ‖P z‖ₑ ^ 2) ≤ᵐ[μ] fun _ ↦ supNorm K P ^ 2 := by
    filter_upwards [show ∀ᵐ z ∂μ, z ∈ K from hμ.2] with z hz
    gcongr
    exact le_iSup₂ (f := fun z _ ↦ ‖P z‖ₑ) z hz
  have hae := ae_eq_of_ae_le_of_lintegral_le hle
    (h ▸ ENNReal.pow_ne_top htop : sqInt μ P ≠ ∞) aemeasurable_const
    (by rw [lintegral_const, measure_univ, mul_one]; exact h.le)
  filter_upwards [hae] with z hz
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective hz

/-- **Theorem 2.2** (second criterion, corrected): the prediction polynomial has extremal growth
*and* its modulus is `‖P‖_K` almost everywhere. (The last condition implies the extremal growth, by
`IsPredictionPoly.isExtremalPoly`.) -/
theorem isOptimalMeasure_iff_exists_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : IsOptimalMeasure V K z₀ μ ↔
      μ ∈ probOn K ∧ ∃ P, IsPredictionPoly V μ z₀ P ∧ IsExtremalPoly V K z₀ P ∧
        ∀ᵐ z ∂μ, ‖P z‖ₑ = supNorm K P := by
  constructor
  · intro hμ
    obtain ⟨P, hP⟩ := exists_isExtremalPoly hV hK h1
    obtain ⟨hpred, heq⟩ := hμ.of_isExtremalPoly hV hK hP
    exact ⟨hμ.1, P, hpred, hP, ae_enorm_eq_supNorm hK hμ.1 (hV P hP.1) heq⟩
  · rintro ⟨hμ, P, hP, -, hae⟩
    have := hμ.1
    refine hP.isOptimalMeasure hμ ?_
    have : sqInt μ P = ∫⁻ _, supNorm K P ^ 2 ∂μ :=
      lintegral_congr_ae (hae.mono fun z hz ↦ by simp only [hz])
    rw [this, lintegral_const, measure_univ, mul_one]

/-- **Remark 2.3.** On the support of an optimal measure `|P| = ‖P‖_K`. -/
theorem IsOptimalMeasure.enorm_eq_of_mem_support (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : IsOptimalMeasure V K z₀ μ) (hP : IsExtremalPoly V K z₀ P) {z : E} (hz : z ∈ μ.support) :
    ‖P z‖ₑ = supNorm K P := by
  have h0 : μ {z | ‖P z‖ₑ ≠ supNorm K P} = 0 :=
    ae_enorm_eq_supNorm hK hμ.1 (hV P hP.1) (hμ.of_isExtremalPoly hV hK hP).2
  by_contra hne
  have hopen : IsOpen {z | ‖P z‖ₑ ≠ supNorm K P} :=
    isOpen_ne_fun (hV P hP.1).eNorm continuous_const
  exact (Measure.mem_support_iff_forall z).1 hz _ (hopen.mem_nhds hne) |>.ne' h0

end FiniteDimensional

/-! ### Real and imaginary parts of a polynomial -/

/-- `f = A + iB` where `A`, `B` are real polynomials of degree at most `k` in the real and
imaginary parts of the variables. -/
private def HasType {d : ℕ} (k : ℕ) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ A B : MvPolynomial (Fin d ⊕ Fin d) ℝ, A.totalDegree ≤ k ∧ B.totalDegree ≤ k ∧
    ∀ z : Fin d → ℂ, f z =
      (MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) A : ℂ) +
      (MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) B : ℂ) * Complex.I

private theorem HasType.const {d k : ℕ} (c : ℂ) : HasType (d := d) k fun _ ↦ c :=
  ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, by simp, by simp, fun _ ↦ by simp⟩

private theorem HasType.coord {d : ℕ} (i : Fin d) : HasType 1 fun z ↦ z i :=
  ⟨MvPolynomial.X (.inl i), MvPolynomial.X (.inr i), by simp, by simp, fun _ ↦ by simp⟩

private theorem HasType.add {d k : ℕ} {f g : (Fin d → ℂ) → ℂ} (hf : HasType k f)
    (hg : HasType k g) : HasType k (f + g) := by
  obtain ⟨A, B, hA, hB, h⟩ := hf
  obtain ⟨A', B', hA', hB', h'⟩ := hg
  refine ⟨A + A', B + B', (MvPolynomial.totalDegree_add _ _).trans (max_le hA hA'),
    (MvPolynomial.totalDegree_add _ _).trans (max_le hB hB'), fun z ↦ ?_⟩
  simp only [Pi.add_apply, h z, h' z, map_add, Complex.ofReal_add]
  ring

private theorem HasType.mul {d k l : ℕ} {f g : (Fin d → ℂ) → ℂ} (hf : HasType k f)
    (hg : HasType l g) : HasType (k + l) (f * g) := by
  obtain ⟨A, B, hA, hB, h⟩ := hf
  obtain ⟨A', B', hA', hB', h'⟩ := hg
  have hm : ∀ {p q : MvPolynomial (Fin d ⊕ Fin d) ℝ}, p.totalDegree ≤ k → q.totalDegree ≤ l →
      (p * q).totalDegree ≤ k + l := fun hp hq ↦
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq)
  refine ⟨A * A' - B * B', A * B' + B * A',
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hm hA hA') (hm hB hB')),
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hm hA hB') (hm hB hA')), fun z ↦ ?_⟩
  simp only [Pi.mul_apply, h z, h' z, map_add, map_sub, map_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination ((MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) B : ℂ) *
    (MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) B' : ℂ)) * Complex.I_sq

private theorem HasType.mono {d k l : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : HasType k f) (hkl : k ≤ l) :
    HasType l f := by
  obtain ⟨A, B, hA, hB, h⟩ := hf
  exact ⟨A, B, hA.trans hkl, hB.trans hkl, h⟩

private theorem HasType.pow {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : HasType 1 f) (m : ℕ) :
    HasType m (f ^ m) := by
  induction m with
  | zero => exact HasType.const 1
  | succ m ih => exact pow_succ f m ▸ ih.mul hf

private theorem HasType.prod {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℂ) → ℂ}
    {k : ι → ℕ} (hf : ∀ i ∈ s, HasType (k i) (f i)) : HasType (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasType.const 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (s.mem_insert_self a)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasType_eval {d n : ℕ} (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree ≤ n) :
    HasType n fun z ↦ MvPolynomial.eval z p := by
  have h : (fun z ↦ MvPolynomial.eval z p) =
      ∑ m ∈ p.support, (fun _ ↦ p.coeff m) * ∏ i, (fun z : Fin d → ℂ ↦ z i) ^ m i := by
    ext z
    simp [MvPolynomial.eval_eq']
  rw [h]
  refine Finset.sum_induction _ (HasType n) (fun _ _ ↦ HasType.add) (HasType.const 0)
    fun m hm ↦ ?_
  have hdeg : ∑ i, m i ≤ n := by
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hp)
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  refine ((HasType.const (k := 0) _).mul
    (HasType.prod Finset.univ fun i _ ↦ (HasType.coord i).pow (m i))).mono ?_
  rwa [zero_add]

/-- **Remark 2.3**: `‖P‖_K² - |P|²` is a real polynomial of degree at most `2n` in the real and
imaginary parts. By `enorm_eq_of_mem_support` it vanishes on the support of every optimal
measure. -/
theorem exists_mvPolynomial_eq_supNorm_sub {d n : ℕ} {P : (Fin d → ℂ) → ℂ}
    (hP : P ∈ mvPolyFun ℂ d n) (c : ℝ) :
    ∃ R : MvPolynomial (Fin d ⊕ Fin d) ℝ, R.totalDegree ≤ 2 * n ∧
      ∀ z : Fin d → ℂ,
        MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) R = c - ‖P z‖ ^ 2 := by
  obtain ⟨p, hp, rfl⟩ := mem_mvPolyFun_iff.1 hP
  obtain ⟨A, B, hA, hB, h⟩ := hasType_eval p hp
  refine ⟨MvPolynomial.C c - (A ^ 2 + B ^ 2), ?_, fun z ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hA)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hB)
  · simp only [map_sub, map_add, map_pow, MvPolynomial.eval_C, h z, Complex.sq_norm,
      Complex.normSq_apply]
    simp
    ring

/-- **Lemma 1.2.** In one variable every optimal prediction measure is definite. -/
theorem IsOptimalMeasure.isDefinite {n : ℕ} {K : Set ℂ} {z₀ : ℂ} {μ : Measure ℂ}
    (hK : ∀ p ∈ polyFun ℂ n, (∀ z ∈ K, p z = 0) → p = 0) (hz₀ : z₀ ∉ K)
    (hμ : IsOptimalMeasure (polyFun ℂ n) K z₀ μ) : IsDefinite (polyFun ℂ n) μ := by
  classical
  intro p hp h0
  by_contra hp0
  obtain ⟨b, -⟩ := exists_monomialBasis ℂ n
  have := Module.Finite.of_basis b
  have hV : ∀ f ∈ polyFun ℂ n, Continuous f := fun f hf ↦ continuous_of_mem_polyFun hf
  have hmem : ∀ (s : Finset ℂ) (c : ℂ), s.card ≤ n →
      (fun z ↦ (Polynomial.C c * ∏ ζ ∈ s, (Polynomial.X - Polynomial.C ζ)).eval z) ∈
        polyFun ℂ n := fun s c hs ↦ by
    refine mem_polyFun_iff.2 ⟨_, (Polynomial.natDegree_C_mul_le _ _).trans ?_, rfl⟩
    rwa [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  -- `μ` lives on the finite set `Z` of the zeros of `p` in `K`
  obtain ⟨P, hPn, rfl⟩ := mem_polyFun_iff.1 hp
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hp0 (by ext; simp)
  set Z := P.roots.toFinset.filter (· ∈ K) with hZ
  have hZn : Z.card ≤ n := ((Finset.card_filter_le _ _).trans
    (P.roots.toFinset_card_le.trans P.card_roots')).trans hPn
  have hμZ : ∀ᵐ z ∂μ, z ∈ Z := by
    have h1 := (lintegral_eq_zero_iff ((hV _ hp).eNorm.measurable.pow_const 2)).1 h0
    filter_upwards [h1, show ∀ᵐ z ∂μ, z ∈ K from hμ.1.2] with z hz hzK
    have hz' : P.eval z = 0 := by simpa using hz
    simp [hZ, hzK, hP0, hz']
  set c : ℂ := (∏ ζ ∈ Z, (z₀ - ζ))⁻¹ with hc
  set q : ℂ → ℂ := fun z ↦ (Polynomial.C c * ∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)).eval z
    with hq
  have hq1 : q z₀ = 1 := by
    have : ∏ ζ ∈ Z, (z₀ - ζ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun ζ hζ ↦
      sub_ne_zero.2 fun h ↦ hz₀ (h ▸ (Finset.mem_filter.1 hζ).2)
    simp [hq, hc, Polynomial.eval_prod, this]
  have hq0 : sqInt μ q = 0 := by
    refine (lintegral_congr_ae (hμZ.mono fun z hz ↦ ?_)).trans lintegral_zero
    have : q z = 0 := by
      simp only [hq, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero hz (sub_self z), mul_zero]
    simp [this]
  have htop : christoffel (polyFun ℂ n) μ z₀ = ∞ := by
    refine top_unique (le_iSup₂_of_le q (hmem Z c hZn) (le_iSup_of_le hq1 ?_))
    rw [hq0, ENNReal.inv_zero]
  -- `K` has at least `n + 1` points
  obtain ⟨A, hAK, hA⟩ : ∃ A : Finset ℂ, ↑A ⊆ K ∧ A.card = n + 1 := by
    by_cases hfin : K.Finite
    · by_cases hcard : n + 1 ≤ hfin.toFinset.card
      · obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hcard
        exact ⟨A, fun z hz ↦ hfin.mem_toFinset.1 (hA hz), hAc⟩
      · have h1 := hK _ (hmem hfin.toFinset 1 (by lia)) fun z hz ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (hfin.mem_toFinset.2 hz) (by simp), mul_zero]
        have h2 : (∏ ζ ∈ hfin.toFinset, (Polynomial.X - Polynomial.C ζ)) = 0 := by
          refine Polynomial.funext fun z ↦ ?_
          simpa using congrFun h1 z
        exact absurd h2 (Polynomial.monic_prod_X_sub_C _ _).ne_zero
    · exact Set.Infinite.exists_subset_card_eq hfin (n + 1)
  -- a measure on these points has a finite variance
  set ν : Measure ℂ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ a ∈ A, Measure.dirac a with hν
  have hνA : ν ∈ probOn (A : Set ℂ) := by
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [hν, smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ,
        Finset.sum_const, hA, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
    · simp only [hν, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun a ha ↦ ?_, mul_zero]
      simp [ha]
  have hνK : ν ∈ probOn K := ⟨hνA.1, measure_mono_null (compl_subset_compl.2 hAK) hνA.2⟩
  have hνdef : IsDefinite (polyFun ℂ n) ν := by
    intro f hf hf0
    obtain ⟨F, hF, rfl⟩ := mem_polyFun_iff.1 hf
    have hFA : ∀ a ∈ A, F.eval a = 0 := by
      intro a ha
      rw [sqInt, hν, lintegral_smul_measure, lintegral_finsetSum_measure] at hf0
      simp only [lintegral_dirac, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, false_or, Finset.sum_eq_zero_iff] at hf0
      simpa using hf0 a ha
    have : F = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F A hFA (by lia)
    ext; simp [this]
  have hAc : IsCompact (A : Set ℂ) := A.finite_toSet.isCompact
  obtain ⟨e, he⟩ := hνdef.exists_isOrthonormalBasis hV hAc hνA
  have hle := hμ.2 ν hνK
  rw [htop, he.christoffel_eq hV hAc hνA] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

omit [RCLike 𝕜] [TopologicalSpace E] [T2Space E] [BorelSpace E] in
/-- The integral of `|f|²` for a combination of two point masses. -/
private theorem sqInt_two_dirac {F : Type*} [NormedAddCommGroup F] [MeasurableSingletonClass E]
    (a b : ℝ≥0∞) (x y : E) (f : E → F) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(a • Measure.dirac x + b • Measure.dirac y) =
      a * ‖f x‖ₑ ^ 2 + b * ‖f y‖ₑ ^ 2 := by
  simp [lintegral_add_measure, lintegral_smul_measure]

omit [TopologicalSpace E] [T2Space E] [BorelSpace E] in
private theorem sqInt_two_dirac_ofReal [MeasurableSingletonClass E] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (x y : E) (f : E → ℂ) :
    sqInt (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) f =
      ENNReal.ofReal (a * ‖f x‖ ^ 2 + b * ‖f y‖ ^ 2) := by
  rw [sqInt, sqInt_two_dirac, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]

omit [TopologicalSpace E] [T2Space E] [BorelSpace E] in
private theorem two_dirac_mem_probOn [MeasurableSingletonClass E] {a b : ℝ≥0∞} (hab : a + b = 1)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    a • Measure.dirac x + b • Measure.dirac y ∈ probOn K := by
  refine ⟨⟨by simpa using hab⟩, ?_⟩
  simp [hx, hy]

private theorem mem_polyFun_one {q : ℂ → ℂ} (hq : q ∈ polyFun ℂ 1) :
    ∃ α β : ℂ, q = fun z ↦ α + β * z := by
  obtain ⟨p, hp, rfl⟩ := mem_polyFun_iff.1 hq
  obtain ⟨β, α, h⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  refine ⟨α, β, funext fun z ↦ ?_⟩
  rw [h]
  simp [add_comm]

/-! ### The counterexample to the second criterion -/

/-- For `K = [-1, 1]`, `n = 1` and `z₀ = 2`, the polynomial `z/2` is a prediction polynomial for
`5/8 δ_{1/2} + 3/8 δ_{-1/2}` and it has extremal growth, but this measure, which is definite, is not
optimal. -/
theorem exists_isPredictionPoly_isExtremalPoly_not_isOptimalMeasure :
    ∃ μ ∈ probOn seg, IsDefinite (polyFun ℂ 1) μ ∧
      IsPredictionPoly (polyFun ℂ 1) μ 2 (fun z ↦ z / 2) ∧
      IsExtremalPoly (polyFun ℂ 1) seg 2 (fun z ↦ z / 2) ∧
      ¬ IsOptimalMeasure (polyFun ℂ 1) seg 2 μ := by
  set μ : Measure ℂ := ENNReal.ofReal (5 / 8) • Measure.dirac (1 / 2 : ℂ) +
    ENNReal.ofReal (3 / 8) • Measure.dirac (-1 / 2 : ℂ)
  have hseg : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → (t : ℂ) ∈ seg := fun t h h' ↦ ⟨t, ⟨h, h'⟩, rfl⟩
  have hprob : μ ∈ probOn seg := by
    refine two_dirac_mem_probOn ?_ ?_ ?_
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simpa using hseg (1 / 2) (by norm_num) (by norm_num)
    · simpa [neg_div] using hseg (-(1 / 2)) (by norm_num) (by norm_num)
  have hsq : ∀ f : ℂ → ℂ, sqInt μ f =
      ENNReal.ofReal (5 / 8 * ‖f (1 / 2)‖ ^ 2 + 3 / 8 * ‖f (-1 / 2)‖ ^ 2) := fun f ↦
    sqInt_two_dirac_ofReal (by norm_num) (by norm_num) _ _ f
  have hdef : IsDefinite (polyFun ℂ 1) μ := by
    intro q hq h0
    obtain ⟨α, β, rfl⟩ := mem_polyFun_one hq
    rw [hsq, ENNReal.ofReal_eq_zero] at h0
    have h1 := sq_nonneg ‖α + β * (1 / 2)‖
    have h2 := sq_nonneg ‖α + β * (-1 / 2)‖
    have h3 : α + β * (1 / 2) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    have h4 : α + β * (-1 / 2) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    have hβ : β = 0 := by linear_combination h3 - h4
    have hα : α = 0 := by linear_combination h3 - (1 / 2 : ℂ) * hβ
    ext; simp [hα, hβ]
  have hPmem : (fun z : ℂ ↦ z / 2) ∈ polyFun ℂ 1 := by
    refine mem_polyFun_iff.2 ⟨Polynomial.C (1 / 2) * Polynomial.X, by compute_degree, ?_⟩
    ext; simp; ring
  have hsqP : sqInt μ (fun z ↦ z / 2) = ENNReal.ofReal (1 / 16) := by
    rw [hsq]
    norm_num
  have hpred : IsPredictionPoly (polyFun ℂ 1) μ 2 (fun z ↦ z / 2) := by
    refine ⟨hPmem, by norm_num, fun q hq hq2 ↦ ?_⟩
    obtain ⟨α, β, rfl⟩ := mem_polyFun_one hq
    obtain ⟨c, rfl⟩ : ∃ c, β = 1 / 2 + c := ⟨β - 1 / 2, by ring⟩
    obtain rfl : α = -2 * c := by linear_combination hq2
    rw [hsqP, hsq]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 5 / 8 * ‖-2 * c + (1 / 2 + c) * (1 / 2)‖ ^ 2 +
        3 / 8 * ‖-2 * c + (1 / 2 + c) * (-1 / 2)‖ ^ 2 = 1 / 16 + 15 / 4 * ‖c‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have hsup : supNorm seg (fun z : ℂ ↦ z / 2) ≤ ENNReal.ofReal (1 / 2) := by
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hz
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    exact div_le_div_of_nonneg_right (abs_le.2 ht) (by norm_num)
  have hext : IsExtremalPoly (polyFun ℂ 1) seg 2 (fun z ↦ z / 2) := by
    refine ⟨hPmem, by norm_num, fun q hq hq2 ↦ hsup.trans ?_⟩
    obtain ⟨α, β, rfl⟩ := mem_polyFun_one hq
    by_contra! hlt
    have hb : ∀ z ∈ seg, ‖α + β * z‖ < 1 / 2 := fun z hz ↦ by
      have := (le_iSup₂ (f := fun w (_ : w ∈ seg) ↦ ‖α + β * w‖ₑ) z hz).trans_lt hlt
      rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at this
    have h1 := hb 1 (by simpa using hseg 1 (by norm_num) le_rfl)
    have h2 := hb (-1) (by simpa using hseg (-1) le_rfl (by norm_num))
    have h3 : (2 : ℂ) = 3 * (α + β * 1) - (α + β * (-1)) := by linear_combination (-2 : ℂ) * hq2
    have h4 := congrArg norm h3
    have h5 := h4.trans_le (norm_sub_le _ _)
    rw [norm_mul, RCLike.norm_ofNat, RCLike.norm_ofNat] at h5
    linarith
  refine ⟨μ, hprob, hdef, hpred, hext, fun hopt ↦ ?_⟩
  obtain ⟨b, -⟩ := exists_monomialBasis ℂ 1
  have := Module.Finite.of_basis b
  have h : supNorm seg (fun z : ℂ ↦ z / 2) ^ 2 = sqInt μ (fun z ↦ z / 2) :=
    (hopt.of_isExtremalPoly (fun f hf ↦ continuous_of_mem_polyFun hf)
    (isCompact_Icc.image Complex.continuous_ofReal) hext).2
  have h1 : ENNReal.ofReal (1 / 2) ≤ supNorm seg (fun z : ℂ ↦ z / 2) := by
    refine le_iSup₂_of_le (1 : ℂ) (by simpa using hseg 1 (by norm_num) le_rfl) ?_
    rw [← ofReal_norm]
    norm_num
  rw [le_antisymm hsup h1, hsqP, ← ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
  norm_num at h

/-! ### Examples 1.1 and 2.4 -/

/-- The square `[-1, 1]²` in `ℂ²`. -/
@[expose] def square : Set (Fin 2 → ℂ) := {z | ∀ i, z i ∈ seg}

/-- The measure `1/4 δ_{(-1,0)} + 3/4 δ_{(1,0)}` of Example 1.1. -/
@[expose] noncomputable def exampleMeasure : Measure (Fin 2 → ℂ) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, 0] + (3 / 4 : ℝ≥0∞) • Measure.dirac ![1, 0]

private theorem mem_mvPolyFun_two_one {q : (Fin 2 → ℂ) → ℂ} :
    q ∈ mvPolyFun ℂ 2 1 ↔ ∃ α β γ : ℂ, q = fun z ↦ α + β * z 0 + γ * z 1 := by
  rw [mem_mvPolyFun_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h : (fun z ↦ MvPolynomial.eval z p) =
        ∑ m ∈ p.support, fun z : Fin 2 → ℂ ↦ p.coeff m * (z 0 ^ m 0 * z 1 ^ m 1) := by
      ext z
      simp [MvPolynomial.eval_eq', Fin.prod_univ_two]
    rw [h]
    refine Finset.sum_induction _
      (fun f : (Fin 2 → ℂ) → ℂ ↦ ∃ α β γ : ℂ, f = fun z ↦ α + β * z 0 + γ * z 1) ?_ ?_ ?_
    · rintro _ _ ⟨α, β, γ, rfl⟩ ⟨α', β', γ', rfl⟩
      refine ⟨α + α', β + β', γ + γ', funext fun z ↦ ?_⟩
      simp only [Pi.add_apply]
      ring
    · exact ⟨0, 0, 0, funext fun z ↦ by simp⟩
    · intro m hm
      have hdeg : m 0 + m 1 ≤ 1 := by
        refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hp)
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
      obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ :
          m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 := by lia
      · exact ⟨p.coeff m, 0, 0, funext fun z ↦ by simp [h0, h1]⟩
      · exact ⟨0, p.coeff m, 0, funext fun z ↦ by simp [h0, h1]⟩
      · exact ⟨0, 0, p.coeff m, funext fun z ↦ by simp [h0, h1]⟩
  · rintro ⟨α, β, γ, rfl⟩
    refine ⟨MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X 0 +
      MvPolynomial.C γ * MvPolynomial.X 1, ?_, funext fun z ↦ by simp⟩
    have h : ∀ (c : ℂ) (i : Fin 2), (MvPolynomial.C c * MvPolynomial.X i).totalDegree ≤ 1 :=
      fun c i ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (h _ _))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (h _ _))

private theorem exampleMeasure_eq : exampleMeasure =
    ENNReal.ofReal (1 / 4) • Measure.dirac ![-1, 0] +
      ENNReal.ofReal (3 / 4) • Measure.dirac ![1, 0] := by
  simp [exampleMeasure, ENNReal.ofReal_div_of_pos]

private theorem sqInt_exampleMeasure (f : (Fin 2 → ℂ) → ℂ) :
    sqInt exampleMeasure f =
      ENNReal.ofReal (1 / 4 * ‖f ![-1, 0]‖ ^ 2 + 3 / 4 * ‖f ![1, 0]‖ ^ 2) := by
  rw [exampleMeasure_eq]
  exact sqInt_two_dirac_ofReal (by norm_num) (by norm_num) _ _ f

private theorem sqInt_exampleMeasure_affine (t γ : ℂ) :
    sqInt exampleMeasure (fun z ↦ -2 * t + (1 / 2 + t) * z 0 + γ * z 1) =
      ENNReal.ofReal (1 / 4 + 3 * ‖t‖ ^ 2) := by
  rw [sqInt_exampleMeasure]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Example 1.1: the prediction polynomials are `x/2 + cy`. -/
theorem isPredictionPoly_exampleMeasure_iff {p : (Fin 2 → ℂ) → ℂ} :
    IsPredictionPoly (mvPolyFun ℂ 2 1) exampleMeasure ![2, 0] p ↔
      ∃ c : ℂ, p = fun z ↦ z 0 / 2 + c * z 1 := by
  have hmem : ∀ c : ℂ, (fun z : Fin 2 → ℂ ↦ z 0 / 2 + c * z 1) ∈ mvPolyFun ℂ 2 1 := fun c ↦
    mem_mvPolyFun_two_one.2 ⟨0, 1 / 2, c, funext fun z ↦ by ring⟩
  have hval : ∀ c : ℂ, sqInt exampleMeasure (fun z ↦ z 0 / 2 + c * z 1) =
      ENNReal.ofReal (1 / 4) := fun c ↦ by
    have := sqInt_exampleMeasure_affine 0 c
    refine Eq.trans ?_ (this.trans (by simp))
    congr 1
    ext z; ring
  have haff : ∀ q ∈ mvPolyFun ℂ 2 1, q ![2, 0] = 1 →
      ∃ t γ : ℂ, q = fun z ↦ -2 * t + (1 / 2 + t) * z 0 + γ * z 1 := by
    intro q hq hq1
    obtain ⟨α, β, γ, rfl⟩ := mem_mvPolyFun_two_one.1 hq
    obtain ⟨t, rfl⟩ : ∃ t, β = 1 / 2 + t := ⟨β - 1 / 2, by ring⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero] at hq1
    obtain rfl : α = -2 * t := by linear_combination hq1
    exact ⟨t, γ, rfl⟩
  constructor
  · rintro ⟨hp, hp1, hmin⟩
    obtain ⟨t, γ, rfl⟩ := haff p hp hp1
    have h := hmin _ (hmem 0) (by simp)
    rw [hval, sqInt_exampleMeasure_affine,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
    have ht : t = 0 := by
      have := sq_nonneg ‖t‖
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    refine ⟨γ, funext fun z ↦ ?_⟩
    rw [ht]; ring
  · rintro ⟨c, rfl⟩
    refine ⟨hmem c, by simp, fun q hq hq1 ↦ ?_⟩
    obtain ⟨t, γ, rfl⟩ := haff q hq hq1
    rw [hval, sqInt_exampleMeasure_affine]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

/-- Example 2.4: the measure is optimal. -/
theorem isOptimalMeasure_exampleMeasure :
    IsOptimalMeasure (mvPolyFun ℂ 2 1) square ![2, 0] exampleMeasure := by
  have hmem : ∀ a : ℝ, -1 ≤ a → a ≤ 1 → ![(a : ℂ), 0] ∈ square := fun a h h' i ↦ by
    fin_cases i
    · exact ⟨a, ⟨h, h'⟩, rfl⟩
    · exact ⟨0, by norm_num, by simp⟩
  have h1 : ![1, 0] ∈ square := by simpa using hmem 1 (by norm_num) le_rfl
  have hprob : exampleMeasure ∈ probOn square := by
    rw [exampleMeasure_eq]
    refine two_dirac_mem_probOn ?_ (by simpa using hmem (-1) le_rfl (by norm_num)) h1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP : IsPredictionPoly (mvPolyFun ℂ 2 1) exampleMeasure ![2, 0] (fun z ↦ z 0 / 2) :=
    isPredictionPoly_exampleMeasure_iff.2 ⟨0, by simp⟩
  refine hP.isOptimalMeasure hprob ?_
  have hsup : supNorm square (fun z : Fin 2 → ℂ ↦ z 0 / 2) = ENNReal.ofReal (1 / 2) := by
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂_of_le ![1, 0] h1 ?_)
    · obtain ⟨t, ht, h⟩ := hz 0
      dsimp only at h ⊢
      rw [← ofReal_norm, ← h]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_right (abs_le.2 ht) (by norm_num)
    · rw [← ofReal_norm]
      norm_num
  rw [hsup, sqInt_exampleMeasure, ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Example 1.1: the measure is not definite. -/
theorem not_isDefinite_exampleMeasure : ¬ IsDefinite (mvPolyFun ℂ 2 1) exampleMeasure := by
  intro h
  have h0 := h (fun z ↦ z 1) (mem_mvPolyFun_two_one.2 ⟨0, 0, 1, funext fun z ↦ by ring⟩)
    (by simp [sqInt_exampleMeasure])
  simpa using congrFun h0 ![0, 1]

end OptPred
