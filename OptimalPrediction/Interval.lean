/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Equivalence

/-!
# Section 3: a complex point external to `[-1, 1]`

The optimal prediction measure is unique. Its support has `n + 1` points, `-1` and `1` among them,
and its weights are proportional to the values `|ℓ_i(z₀)|` of the Lagrange polynomials.

## Implementation notes

* The paper does not give a reason for `1 < growth` (`one_lt_growth_seg`). Here: the polynomial
  `z` if `z₀` is real, and `1 - i (Im z₀) z` otherwise.
* NOTEBOOK: the paper does not write an argument for the uniqueness of the optimal measure that it
  announces on p. 441. The nodes of every optimal measure are the points of `[-1, 1]` where a fixed
  extremal polynomial attains its norm, and the weights are then given by the equality case of the
  Cauchy–Schwarz inequality in Lemma 3.1.
* The theorem `IsOptimalMeasure.exists_nodeMeasure` of p. 442 stands after the results on the
  weights, which its proof uses.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial

namespace OptPred

variable {n : ℕ} {z₀ : ℂ} {x : Fin (n + 1) → ℝ} {w : Fin (n + 1) → ℝ} {μ : Measure ℂ}

theorem isCompact_seg : IsCompact seg := by
  exact isCompact_Icc.image Complex.continuous_ofReal

theorem polyFun_determining_seg (n : ℕ) : ∀ p ∈ polyFun ℂ n, (∀ z ∈ seg, p z = 0) → p = 0 := by
  intro p hp h
  obtain ⟨q, -, rfl⟩ := mem_polyFun_iff.1 hp
  have hinf : seg.Infinite := (Icc_infinite (by norm_num)).image Complex.ofReal_injective.injOn
  have hq : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (hinf.mono h)
  subst hq
  funext z
  simp

/-! ### The support -/

private theorem continuous_polyFun (n : ℕ) : ∀ p ∈ polyFun ℂ n, Continuous p :=
  fun _ hp ↦ continuous_of_mem_polyFun hp

private theorem exists_one (n : ℕ) (z₀ : ℂ) : ∃ p ∈ polyFun ℂ n, p z₀ = 1 :=
  ⟨_, one_mem_polyFun n, rfl⟩

private theorem seg_nonempty : seg.Nonempty := ⟨((0 : ℝ) : ℂ), 0, by simp, rfl⟩

/-- A polynomial bounded by `M` on `[-1, 1]` with `M < |q(z₀)|` shows that the growth is `> 1`. -/
private theorem one_lt_growth_of_bound {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ} (hM : 0 < M)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, ‖q.eval (t : ℂ)‖ ≤ M) (h : M < ‖q.eval z₀‖) :
    1 < growth (polyFun ℂ n) seg z₀ := by
  rw [growth_eq_iSup_div]
  have hqV : (fun z ↦ q.eval z) ∈ polyFun ℂ n := mem_polyFun_iff.2 ⟨q, hq, rfl⟩
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun p (_ : p ∈ polyFun ℂ n) ↦ ‖p z₀‖ₑ / supNorm seg p)
    (fun z ↦ q.eval z) hqV)
  have hs : supNorm seg (fun z ↦ q.eval z) ≤ ENNReal.ofReal M := by
    refine iSup₂_le ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb t ht)
  refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_left hs _)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hM))
    (Or.inl ENNReal.ofReal_ne_top), one_mul, ← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff (hM.trans h)).2 h

/-- For `n ≥ 1` the maximal growth is greater than `1`, so extremal polynomials are not constant. -/
theorem one_lt_growth_seg (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) : 1 < growth (polyFun ℂ n) seg z₀ := by
  by_cases hy : z₀.im = 0
  · have hz : z₀ = (z₀.re : ℂ) := Complex.ext (by simp) (by simp [hy])
    have h1 : 1 < ‖z₀‖ := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs]
      refine not_le.1 fun hle ↦ hz₀ ?_
      exact ⟨z₀.re, abs_le.1 hle, hz.symm⟩
    refine one_lt_growth_of_bound (q := Polynomial.X) (M := 1)
      (Polynomial.natDegree_X_le.trans hn) one_pos (fun t ht ↦ ?_) (by simpa using h1)
    simpa using abs_le.2 ht
  · set y := z₀.im with hydef
    refine one_lt_growth_of_bound (q := 1 - Polynomial.C (Complex.I * y) * Polynomial.X)
      (M := √(1 + y ^ 2)) ?_ (by positivity) (fun t ht ↦ ?_) ?_
    · refine le_trans ?_ hn
      compute_degree
    · rw [Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      simp [Complex.normSq_apply]
      nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg y)]
    · rw [Complex.norm_def]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hy2 : 0 < y ^ 2 := by positivity
      simp [Complex.normSq_apply, ← hydef]
      nlinarith [sq_nonneg (y * z₀.re), sq_nonneg (y * y)]

/-- p. 441: a polynomial of degree at most `n`, not constant and bounded by `1` on `[-1, 1]`, has
modulus `1` in at most `n - 1` interior points. -/
theorem ncard_interior_le {p : ℂ[X]} (hp : p.natDegree ≤ n) (hp₀ : p.natDegree ≠ 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) :
    {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.Finite ∧
      {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.ncard ≤ n - 1 := by
  set T := {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}
  set m := p.natDegree with hm
  set H : ℂ[X] := 1 - p * p.map (starRingEnd ℂ) with hH
  have hp0 : p ≠ 0 := fun h0 ↦ hp₀ (by simp [hm, h0])
  have hHeval : ∀ t : ℝ, H.eval (t : ℂ) = ((1 - ‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have h1 : (p.map (starRingEnd ℂ)).eval (t : ℂ) = conj (p.eval (t : ℂ)) := by
      conv_lhs => rw [← Complex.conj_ofReal t]
      rw [Polynomial.eval_map_apply]
    rw [hH, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, h1, Complex.mul_conj']
    push_cast
    ring
  have hmap : p.map (starRingEnd ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff
    (starRingEnd ℂ).injective).2 hp0
  have hdeg : (p * p.map (starRingEnd ℂ)).natDegree = m + m := by
    rw [Polynomial.natDegree_mul hp0 hmap, Polynomial.natDegree_map]
  have hlt : (1 : ℂ[X]).natDegree < (p * p.map (starRingEnd ℂ)).natDegree := by
    rw [Polynomial.natDegree_one, hdeg]
    lia
  have hHdeg : H.natDegree = m + m := by
    rw [hH, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hdeg]
  have hH0 : H ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hHdeg
    lia
  have hlc : H.leadingCoeff = -((‖p.leadingCoeff‖ ^ 2 : ℝ) : ℂ) := by
    rw [hH, Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_map, Complex.mul_conj']
    push_cast
    ring
  have hroot : ∀ t ∈ T, H.IsRoot (t : ℂ) := by
    intro t ht
    rw [Polynomial.IsRoot.def, hHeval, ht.2]
    simp
  have hfin : T.Finite := by
    refine Set.Finite.subset ((Polynomial.finite_setOfPred_isRoot hH0).preimage
      Complex.ofReal_injective.injOn) fun t ht ↦ hroot t ht
  refine ⟨hfin, ?_⟩
  have hsq : ∀ t ∈ T, (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 ∣ H := by
    intro t ht
    set f : ℝ → ℝ := fun s ↦ 1 - ‖p.eval (s : ℂ)‖ ^ 2 with hf
    have hmin : IsLocalMin f t := by
      filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with s hs
      have h1 := h s (Ioo_subset_Icc_self hs)
      have h2 := norm_nonneg (p.eval (s : ℂ))
      simp only [hf, ht.2]
      nlinarith
    have hd : HasDerivAt (fun s : ℝ ↦ H.eval (s : ℂ)) (H.derivative.eval (t : ℂ)) t :=
      (H.hasDerivAt (t : ℂ)).comp_ofReal
    have hfd : HasDerivAt f (H.derivative.eval (t : ℂ)).re t := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
      have e : (Complex.reCLM ∘ fun s : ℝ ↦ H.eval (s : ℂ)) = f := by
        funext s
        simp only [Function.comp_apply, hHeval, Complex.reCLM_apply, Complex.ofReal_re, hf]
      rwa [e] at this
    have h0 : (H.derivative.eval (t : ℂ)).re = 0 := hmin.hasDerivAt_eq_zero hfd
    have hfd' : HasDerivAt (fun s : ℝ ↦ H.eval (s : ℂ)) ((0 : ℝ) : ℂ) t := by
      have e : (fun s : ℝ ↦ H.eval (s : ℂ)) = fun s ↦ (f s : ℂ) := funext hHeval
      rw [e, ← h0]
      exact hfd.ofReal_comp
    have hder : H.derivative.IsRoot (t : ℂ) := by
      rw [Polynomial.IsRoot.def, hd.unique hfd', Complex.ofReal_zero]
    exact (Polynomial.le_rootMultiplicity_iff hH0).1
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hH0).2 ⟨hroot t ht, hder⟩)
  set s := hfin.toFinset with hs
  set Q : ℂ[X] := ∏ t ∈ s, (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 with hQ
  have hQdvd : Q ∣ H := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_)
      fun t ht ↦ hsq t (by simpa [hs] using ht)
    exact (Polynomial.pairwise_coprime_X_sub_C Complex.ofReal_injective hab).pow
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun t _ ↦
    (Polynomial.monic_X_sub_C _).pow 2
  have hQdeg : Q.natDegree = 2 * s.card := by
    rw [hQ, Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hle : 2 * s.card ≤ m + m := by
    rw [← hQdeg, ← hHdeg]
    exact Polynomial.natDegree_le_of_dvd hQdvd hH0
  have hne : s.card ≠ m := by
    intro hcard
    have heq : H = Polynomial.C H.leadingCoeff * Q :=
      Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hQm hQdvd (by lia)
    have h1 := congrArg (Polynomial.eval ((1 : ℝ) : ℂ)) heq
    rw [hHeval, Polynomial.eval_mul, Polynomial.eval_C, hlc, hQ, Polynomial.eval_prod] at h1
    have h2 : (∏ t ∈ s, ((Polynomial.X - Polynomial.C (t : ℂ)) ^ 2).eval ((1 : ℝ) : ℂ)) =
        ((∏ t ∈ s, (1 - t) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp
    rw [h2, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
    have h3 : 0 < ∏ t ∈ s, (1 - t) ^ 2 := by
      refine Finset.prod_pos fun t ht ↦ ?_
      have ht' : t ∈ T := by simpa [hs] using ht
      have : 0 < 1 - t := by linarith [ht'.1.2]
      positivity
    have h4 : 0 < ‖p.leadingCoeff‖ ^ 2 := by
      have : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
      positivity
    have h5 := h 1 (by norm_num)
    have h6 := norm_nonneg (p.eval ((1 : ℝ) : ℂ))
    nlinarith [mul_pos h4 h3]
  rw [Set.ncard_eq_toFinset_card T hfin, ← hs]
  lia

/-! ### The weights -/

private theorem nodeMeasure_apply (x w : Fin (n + 1) → ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    nodeMeasure x w s = ∑ i, ENNReal.ofReal (w i) * s.indicator 1 (x i : ℂ) := by
  simp [nodeMeasure, Measure.dirac_apply' _ hs]

private theorem nodeMeasure_singleton (hx : Function.Injective x) (w : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : nodeMeasure x w {(x i : ℂ)} = ENNReal.ofReal (w i) := by
  rw [nodeMeasure_apply _ _ (measurableSet_singleton _), Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hx.eq_iff, hj]
  · simp

private theorem sqInt_nodeMeasure (x w : Fin (n + 1) → ℝ) (p : ℂ → ℂ) :
    sqInt (nodeMeasure x w) p = ∑ i, ENNReal.ofReal (w i) * ‖p (x i)‖ₑ ^ 2 := by
  simp [sqInt, nodeMeasure, lintegral_finsetSum_measure, lintegral_smul_measure]

private theorem isCompact_nodes (x : Fin (n + 1) → ℝ) :
    IsCompact (range fun i ↦ (x i : ℂ)) := (finite_range _).isCompact

/-- The probability measures on the points `x_i` are the measures `∑ w_i δ_{x_i}`. -/
theorem eq_nodeMeasure (hx : Function.Injective x)
    (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
    μ = nodeMeasure x fun i ↦ μ.real {(x i : ℂ)} := by
  have := hμ.1
  have hinj : Function.Injective fun i ↦ (x i : ℂ) := Complex.ofReal_injective.comp hx
  have h1 : μ.restrict (range fun i ↦ (x i : ℂ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ.2)
  rw [← iUnion_singleton_eq_range, Measure.restrict_iUnion
    (fun i j hij ↦ by simpa using fun h ↦ hij (hinj h)) (fun i ↦ measurableSet_singleton _),
    Measure.sum_fintype] at h1
  conv_lhs => rw [← h1]
  simp [nodeMeasure, Measure.restrict_singleton]

theorem nodeMeasure_mem_probOn (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    nodeMeasure x w ∈ probOn (range fun i ↦ (x i : ℂ)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [nodeMeasure_apply _ _ MeasurableSet.univ]
    simp [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hw₁]
  · rw [nodeMeasure_apply _ _ (finite_range _).measurableSet.compl]
    simp

private theorem injOn_nodes (hx : Function.Injective x) :
    InjOn (fun j ↦ (x j : ℂ)) (Finset.univ : Finset (Fin (n + 1))) :=
  (Complex.ofReal_injective.comp hx).injOn

private theorem ell_eval_node (hx : Function.Injective x) (i j : Fin (n + 1)) :
    (ell x i).eval (x j : ℂ) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (injOn_nodes hx) (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne (v := fun j ↦ (x j : ℂ)) h (Finset.mem_univ j)

private theorem natDegree_ell (hx : Function.Injective x) (i : Fin (n + 1)) :
    (ell x i).natDegree = n := by
  rw [ell, Lagrange.natDegree_basis (injOn_nodes hx) (Finset.mem_univ i)]
  simp

private theorem eq_sum_ell (hx : Function.Injective x) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ i, Polynomial.C (p.eval (x i : ℂ)) * ell x i := by
  have h : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp)
      (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate (injOn_nodes hx) h]
  rw [Lagrange.interpolate_apply]
  rfl

/-- Proof of Lemma 3.1: the functions `ℓ_i/√w_i` are an orthonormal basis. -/
theorem isOrthonormalBasis_ell (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x w) fun i z ↦ (ell x i).eval z / √(w i) := by
  have hsq : ∀ i, (√(w i) : ℂ) ≠ 0 := fun i ↦ by
    simpa using (Real.sqrt_pos.2 (hw i)).ne'
  constructor
  · refine le_antisymm (Submodule.span_le.2 ?_) fun f hf ↦ ?_
    · rintro _ ⟨i, rfl⟩
      refine mem_polyFun_iff.2 ⟨Polynomial.C ((√(w i) : ℂ)⁻¹) * ell x i,
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_ell hx i).le, ?_⟩
      funext z
      simp [div_eq_inv_mul]
    · obtain ⟨p, hp, rfl⟩ := mem_polyFun_iff.1 hf
      have e : (fun z ↦ p.eval z) =
          ∑ i, (p.eval (x i : ℂ) * √(w i)) • fun z ↦ (ell x i).eval z / (√(w i) : ℂ) := by
        funext z
        conv_lhs => rw [eq_sum_ell hx hp]
        rw [Polynomial.eval_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hsq i
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · ext i j
    have hint : ∀ f : ℂ → ℂ, ∫ z, f z ∂(nodeMeasure x w) = ∑ k, w k • f (x k) := by
      intro f
      rw [nodeMeasure, integral_finsetSum_measure fun k _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k).le]
    simp only [gram, Matrix.of_apply, hint, ell_eval_node hx]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        have h2 : (√(w i) : ℂ) * √(w i) = (w i : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hw i).le
        have := hsq i
        simp only [ite_true, Matrix.one_apply_eq, map_div₀, map_one, Complex.conj_ofReal,
          Complex.real_smul]
        field_simp
        rw [sq, h2]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

/-- (15) -/
theorem christoffel_nodeMeasure (hx : Function.Injective x) (hw : ∀ i, 0 < w i)
    (hw₁ : ∑ i, w i = 1) (z₀ : ℂ) :
    christoffel (polyFun ℂ n) (nodeMeasure x w) z₀ =
      ENNReal.ofReal (∑ i, ‖(ell x i).eval z₀‖ ^ 2 / w i) := by
  rw [(isOrthonormalBasis_ell hx hw).christoffel_eq (continuous_polyFun n) (isCompact_nodes x)
    (nodeMeasure_mem_probOn (fun i ↦ (hw i).le) hw₁)]
  congr 1
  rw [bergmanKernel, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hw i).le]

private theorem ell_eval_ne_zero (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (i : Fin (n + 1)) : (ell x i).eval z₀ ≠ 0 := by
  rw [ell, Lagrange.basis, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  have hij : (x i : ℂ) - x j ≠ 0 := by
    rw [sub_ne_zero, Ne, Complex.ofReal_inj, hx.eq_iff]
    exact (Finset.ne_of_mem_erase hj).symm
  simp [Lagrange.basisDivisor, hij, sub_eq_zero, hz₀ j]

private theorem lebesgueFun_pos (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    0 < lebesgueFun x z₀ :=
  Finset.sum_pos (fun i _ ↦ norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)) Finset.univ_nonempty

private theorem optWeight_pos (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (i : Fin (n + 1)) : 0 < optWeight x z₀ i :=
  div_pos (norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)) (lebesgueFun_pos hx hz₀)

private theorem sum_optWeight (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    ∑ i, optWeight x z₀ i = 1 := by
  simp only [optWeight, ← Finset.sum_div]
  exact div_self (lebesgueFun_pos hx hz₀).ne'

private theorem optWeight_mem_probOn (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    nodeMeasure x (optWeight x z₀) ∈ probOn (range fun i ↦ (x i : ℂ)) :=
  nodeMeasure_mem_probOn (fun i ↦ (optWeight_pos hx hz₀ i).le) (sum_optWeight hx hz₀)

/-- (16) -/
theorem christoffel_nodeMeasure_optWeight (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    christoffel (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ =
      ENNReal.ofReal (lebesgueFun x z₀ ^ 2) := by
  rw [christoffel_nodeMeasure hx (optWeight_pos hx hz₀) (sum_optWeight hx hz₀)]
  congr 1
  have hL := (lebesgueFun_pos hx hz₀).ne'
  have h : ∀ i, ‖(ell x i).eval z₀‖ ^ 2 / optWeight x z₀ i =
      lebesgueFun x z₀ * ‖(ell x i).eval z₀‖ := by
    intro i
    have := (norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)).ne'
    rw [optWeight]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.mul_sum, sq]
  rfl

/-- The variance of any probability measure on the points is at least `Λ(z₀)²`, with equality only
for the weights (14). -/
private theorem le_christoffel_range (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
    ENNReal.ofReal (lebesgueFun x z₀ ^ 2) ≤ christoffel (polyFun ℂ n) μ z₀ ∧
      (christoffel (polyFun ℂ n) μ z₀ ≤ ENNReal.ofReal (lebesgueFun x z₀ ^ 2) →
        μ = nodeMeasure x (optWeight x z₀)) := by
  set w : Fin (n + 1) → ℝ := fun i ↦ μ.real {(x i : ℂ)}
  have hμw : μ = nodeMeasure x w := eq_nodeMeasure hx hμ
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ measureReal_nonneg
  have hw₁ : ∑ i, w i = 1 := by
    have := hμ.1
    have h1 : nodeMeasure x w univ = 1 := by rw [← hμw, measure_univ]
    rw [nodeMeasure_apply _ _ MeasurableSet.univ] at h1
    simp only [mem_univ, indicator_of_mem, Pi.one_apply, mul_one] at h1
    rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, ENNReal.ofReal_eq_one] at h1
  rw [hμw]
  by_cases hpos : ∀ i, 0 < w i
  · have hL := lebesgueFun_pos hx hz₀
    set L := lebesgueFun x z₀ with hLdef
    have key : ∑ i, ‖(ell x i).eval z₀‖ ^ 2 / w i - L ^ 2 =
        ∑ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i := by
      have h : ∀ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i =
          ‖(ell x i).eval z₀‖ ^ 2 / w i - 2 * L * ‖(ell x i).eval z₀‖ + L ^ 2 * w i := by
        intro i
        have := (hpos i).ne'
        field_simp
        ring
      have hsum : ∑ i, ‖(ell x i).eval z₀‖ = L := rfl
      rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum, hw₁]
      ring
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i :=
      fun i _ ↦ div_nonneg (sq_nonneg _) (hw0 i)
    have hge := Finset.sum_nonneg hnn
    rw [christoffel_nodeMeasure hx hpos hw₁]
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun hle ↦ ?_⟩
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
    have h0 : ∑ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i = 0 := by linarith
    refine congrArg _ (funext fun i ↦ ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (hpos i).ne', sq_eq_zero_iff, sub_eq_zero] at h1
    rw [optWeight, ← hLdef, h1, mul_div_cancel_left₀ _ hL.ne']
  · obtain ⟨i, hi⟩ := not_forall.1 hpos
    have hwi : w i = 0 := le_antisymm (not_lt.1 hi) (hw0 i)
    have htop : christoffel (polyFun ℂ n) (nodeMeasure x w) z₀ = ∞ := by
      set q : ℂ[X] := Polynomial.C ((ell x i).eval z₀)⁻¹ * ell x i with hq
      have hqV : (fun z ↦ q.eval z) ∈ polyFun ℂ n := mem_polyFun_iff.2
        ⟨q, (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_ell hx i).le, rfl⟩
      have hq1 : q.eval z₀ = 1 := by
        simp [hq, ell_eval_ne_zero hx hz₀ i]
      have h0 : sqInt (nodeMeasure x w) (fun z ↦ q.eval z) = 0 := by
        rw [sqInt_nodeMeasure]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [hwi]
        · simp [hq, ell_eval_node hx, hij]
      refine top_unique ?_
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ polyFun ℂ n) ↦
        ⨆ _ : p z₀ = 1, (sqInt (nodeMeasure x w) p)⁻¹) (fun z ↦ q.eval z) hqV)
      refine le_trans ?_ (le_iSup _ hq1)
      rw [h0, ENNReal.inv_zero]
    rw [htop]
    exact ⟨le_top, fun h ↦ absurd (top_unique h) ENNReal.ofReal_ne_top⟩

/-- **Lemma 3.1** (Hoel–Levine): among the probability measures on the points `x_i` the one with the
weights (14) is the only one that minimizes the variance. -/
theorem isOptimalMeasure_range_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    IsOptimalMeasure (polyFun ℂ n) (range fun i ↦ (x i : ℂ)) z₀ μ ↔
      μ = nodeMeasure x (optWeight x z₀) := by
  have hopt := optWeight_mem_probOn hx hz₀
  have hval := christoffel_nodeMeasure_optWeight hx hz₀
  constructor
  · intro h
    exact (le_christoffel_range hx hz₀ h.1).2 ((h.2 _ hopt).trans_eq hval)
  · rintro rfl
    exact ⟨hopt, fun ν hν ↦ hval.trans_le (le_christoffel_range hx hz₀ hν).1⟩

/-! ### The prediction polynomial -/

private theorem signPoly_eval_self (x : Fin (n + 1) → ℝ) (z₀ : ℂ) :
    (signPoly x z₀).eval z₀ = (lebesgueFun x z₀ : ℂ) := by
  rw [signPoly, Polynomial.eval_finsetSum, lebesgueFun, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, csgn]
  by_cases h : (ell x i).eval z₀ = 0
  · simp [h]
  · have : (‖(ell x i).eval z₀‖ : ℂ) ≠ 0 := by simpa using h
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one]

private theorem bergmanKernel_ell (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) (z : ℂ) :
    bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z =
      lebesgueFun x z₀ * (signPoly x z₀).eval z := by
  rw [bergmanKernel, signPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw := optWeight_pos hx hz₀ i
  have h2 : (√(optWeight x z₀ i) : ℂ) * √(optWeight x z₀ i) =
      (‖(ell x i).eval z₀‖ : ℂ) / lebesgueFun x z₀ := by
    rw [← Complex.ofReal_div]
    exact_mod_cast Real.mul_self_sqrt hw.le
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, h2, Polynomial.eval_mul,
    Polynomial.eval_C, csgn]
  have h3 : (‖(ell x i).eval z₀‖ : ℂ) ≠ 0 := by simpa using ell_eval_ne_zero hx hz₀ i
  have h4 : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using (lebesgueFun_pos hx hz₀).ne'
  field_simp

/-- **Lemma 3.3.** With the normalization `p(z₀) = 1` the prediction polynomial of the measure with
optimal weights is `Λ(z₀)⁻¹ ∑ sgn(ℓ_i(z₀)) ℓ_i`. -/
theorem isPredictionPoly_nodeMeasure_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {p : ℂ → ℂ} :
    IsPredictionPoly (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ p ↔
      p = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀ := by
  have hb := isOrthonormalBasis_ell hx (optWeight_pos hx hz₀)
  rw [hb.isPredictionPoly_iff (continuous_polyFun n) (isCompact_nodes x)
    (optWeight_mem_probOn hx hz₀) (exists_one n z₀)]
  have hL : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using (lebesgueFun_pos hx hz₀).ne'
  have e : (fun z ↦ bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z /
      bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z₀) =
      fun z ↦ (signPoly x z₀).eval z / (lebesgueFun x z₀ : ℂ) := by
    funext z
    rw [bergmanKernel_ell hx hz₀, bergmanKernel_ell hx hz₀, signPoly_eval_self,
      mul_div_mul_left _ _ hL]
  rw [e]

/-- **Lemma 3.3**, with the normalization `K(z₀, z)/√K(z₀, z₀)` of Section 3. -/
theorem bergmanKernel_div_sqrt_eq (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℂ → ℂ}
    (hq : IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) q) (z : ℂ) :
    bergmanKernel q z₀ z / √(bergmanKernel q z₀ z₀).re = (signPoly x z₀).eval z := by
  have hμ := optWeight_mem_probOn hx hz₀
  have hL := lebesgueFun_pos hx hz₀
  have hL' : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using hL.ne'
  have hself : bergmanKernel q z₀ z₀ = (((bergmanKernel q z₀ z₀).re : ℝ) : ℂ) ∧
      0 ≤ (bergmanKernel q z₀ z₀).re := by
    have h : bergmanKernel q z₀ z₀ = ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [bergmanKernel, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [h, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun k _ ↦ sq_nonneg _⟩
  have hre : (bergmanKernel q z₀ z₀).re = lebesgueFun x z₀ ^ 2 := by
    have h := (hq.christoffel_eq (continuous_polyFun n) (isCompact_nodes x) hμ z₀).symm.trans
      (christoffel_nodeMeasure_optWeight hx hz₀)
    exact (ENNReal.ofReal_eq_ofReal_iff hself.2 (sq_nonneg _)).1 h
  have hP := (hq.isPredictionPoly_iff (continuous_polyFun n) (isCompact_nodes x) hμ
    (exists_one n z₀)).2 rfl
  have h := congrFun ((isPredictionPoly_nodeMeasure_iff hx hz₀).1 hP) z
  rw [hself.1, hre] at h
  rw [hre, Real.sqrt_sq hL.le]
  push_cast at h
  rw [div_eq_iff (pow_ne_zero 2 hL')] at h
  rw [h]
  field_simp

theorem signPoly_eval_node (hx : Function.Injective x) (z₀ : ℂ) (i : Fin (n + 1)) :
    (signPoly x z₀).eval (x i : ℂ) = csgn ((ell x i).eval z₀) := by
  rw [signPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp [ell_eval_node hx]
  · intro j _ hj
    simp [ell_eval_node hx, hj]
  · simp

private theorem ne_node (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hz₀ : z₀ ∉ seg) :
    ∀ i, z₀ ≠ x i := fun i h ↦ hz₀ ⟨x i, hx₁ i, h.symm⟩

private theorem probOn_nodes_subset (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) :
    probOn (range fun i ↦ (x i : ℂ)) ⊆ probOn seg := by
  intro ν hν
  refine ⟨hν.1, measure_mono_null (compl_subset_compl.2 ?_) hν.2⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, hx₁ i, rfl⟩

/-- **Remark 3.2.** The Lebesgue function at `z₀` is at least the maximal growth, with equality
exactly for the support of the optimal measure. -/
theorem growth_le_lebesgueFun (hx : Function.Injective x) (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hz₀ : z₀ ∉ seg) :
    growth (polyFun ℂ n) seg z₀ ≤ ENNReal.ofReal (lebesgueFun x z₀) ∧
      (growth (polyFun ℂ n) seg z₀ = ENNReal.ofReal (lebesgueFun x z₀) ↔
        IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀))) := by
  have hz := ne_node hx₁ hz₀
  have hμ := probOn_nodes_subset hx₁ (optWeight_mem_probOn hx hz)
  have hval : christoffel (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ =
      ENNReal.ofReal (lebesgueFun x z₀) ^ 2 := by
    rw [christoffel_nodeMeasure_optWeight hx hz,
      ENNReal.ofReal_pow (lebesgueFun_pos hx hz).le]
  have hle := growth_sq_le_christoffel (polyFun ℂ n) hμ z₀
  rw [hval] at hle
  refine ⟨(ENNReal.pow_le_pow_left_iff two_ne_zero).1 hle, ?_⟩
  rw [isOptimalMeasure_iff_christoffel_eq (continuous_polyFun n) isCompact_seg, hval,
    and_iff_right hμ, eq_comm]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective h⟩

/-- **Remark 3.4.** The criterion for the support. The paper has `max = 1`; it is the same, because
`|signPoly| = 1` at the points `x_i`. -/
theorem isOptimalMeasure_nodeMeasure_iff (hx : Function.Injective x)
    (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hz₀ : z₀ ∉ seg) :
    IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀)) ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖(signPoly x z₀).eval (t : ℂ)‖ ≤ 1 := by
  have hz := ne_node hx₁ hz₀
  have hμ := probOn_nodes_subset hx₁ (optWeight_mem_probOn hx hz)
  have hL := lebesgueFun_pos hx hz
  set P : ℂ → ℂ := fun z ↦ (signPoly x z₀).eval z / (lebesgueFun x z₀ : ℂ) with hPdef
  have hP : IsPredictionPoly (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ P :=
    (isPredictionPoly_nodeMeasure_iff hx hz).2 rfl
  have hsq : sqInt (nodeMeasure x (optWeight x z₀)) P =
      (ENNReal.ofReal (lebesgueFun x z₀))⁻¹ ^ 2 := by
    rw [hP.sqInt_eq, christoffel_nodeMeasure_optWeight hx hz, ENNReal.ofReal_pow hL.le,
      ENNReal.inv_pow]
  have hnorm : ∀ t : ℝ, ‖P t‖ₑ ≤ (ENNReal.ofReal (lebesgueFun x z₀))⁻¹ ↔
      ‖(signPoly x z₀).eval (t : ℂ)‖ ≤ 1 := by
    intro t
    rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hL,
      ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hL.le), hPdef]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [div_le_iff₀ hL, inv_mul_cancel₀ hL.ne']
  have hsup : supNorm seg P ≤ (ENNReal.ofReal (lebesgueFun x z₀))⁻¹ ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖(signPoly x z₀).eval (t : ℂ)‖ ≤ 1 := by
    rw [supNorm, iSup₂_le_iff]
    constructor
    · exact fun h t ht ↦ (hnorm t).1 (h _ ⟨t, ht, rfl⟩)
    · rintro h _ ⟨t, ht, rfl⟩
      exact (hnorm t).2 (h t ht)
  rw [← hsup]
  constructor
  · intro hopt
    obtain ⟨Q, hQ⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀) (continuous_polyFun n)
      isCompact_seg (exists_one n z₀)
    obtain ⟨hQP, hQs⟩ := hopt.of_isExtremalPoly (continuous_polyFun n) isCompact_seg hQ
    have e : Q = P := (isPredictionPoly_nodeMeasure_iff hx hz).1 hQP
    rw [e, hsq] at hQs
    exact ((ENNReal.pow_right_strictMono two_ne_zero).injective hQs).le
  · intro h
    refine hP.isOptimalMeasure hμ (le_antisymm ?_ (sqInt_le_supNorm_sq hμ P))
    rw [hsq]
    gcongr

/-! ### The support of the optimal measures -/

/-- The nodes of an optimal measure are the points of `[-1, 1]` where an extremal polynomial `P`
attains its norm. -/
private theorem exists_nodes_of_isExtremalPoly (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) {P : ℂ → ℂ}
    (hP : IsExtremalPoly (polyFun ℂ n) seg z₀ P)
    (hμ : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧
      range x = {t ∈ Icc (-1 : ℝ) 1 | ‖P t‖ₑ = supNorm seg P} ∧
      ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ μ = nodeMeasure x w := by
  have := hμ.1.1
  obtain ⟨p₀, hp₀, hPp⟩ := mem_polyFun_iff.1 hP.1
  have hPval : ∀ z, P z = p₀.eval z := fun z ↦ congrFun hPp z
  set M := supNorm seg P with hM
  have hM1 : M < 1 := by
    have h := one_lt_growth_seg hn hz₀
    rw [hP.growth_eq, ← hM] at h
    exact ENNReal.one_lt_inv.1 h
  have hMtop : M ≠ ∞ := (hM1.trans ENNReal.one_lt_top).ne
  have hleS : ∀ z ∈ seg, ‖P z‖ₑ ≤ M := fun z hz ↦
    le_iSup₂ (f := fun z (_ : z ∈ seg) ↦ ‖P z‖ₑ) z hz
  have hleM : ∀ t ∈ Icc (-1 : ℝ) 1, ‖P t‖ₑ ≤ M := fun t ht ↦ hleS _ ⟨t, ht, rfl⟩
  have hM0 : M ≠ 0 := by
    intro h0
    have h : P = 0 := by
      refine polyFun_determining_seg n P hP.1 fun z hz ↦ ?_
      have := hleS z hz
      rwa [h0, nonpos_iff_eq_zero, eNorm_eq_zero] at this
    have := hP.2.1
    rw [h] at this
    exact zero_ne_one this
  set m := M.toReal
  have hm0 : 0 < m := ENNReal.toReal_pos hM0 hMtop
  have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMtop).symm
  set p : ℂ[X] := Polynomial.C ((m : ℂ)⁻¹) * p₀ with hp
  have hpnorm : ∀ z, ‖p.eval z‖ = ‖P z‖ / m := by
    intro z
    rw [hp, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hm0.le, hPval, inv_mul_eq_div]
  have hiff : ∀ t : ℝ, ‖P t‖ₑ = M ↔ ‖p.eval (t : ℂ)‖ = 1 := by
    intro t
    rw [hpnorm, div_eq_one_iff_eq hm0.ne', ← ofReal_norm, hMm,
      ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hm0.le]
  have hpb : ∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1 := by
    intro t ht
    rw [hpnorm, div_le_one hm0]
    have h := hleM t ht
    rwa [← ofReal_norm, hMm, ENNReal.ofReal_le_ofReal_iff hm0.le] at h
  have hpdeg : p.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hp₀
  have hpne : p.natDegree ≠ 0 := by
    intro h0
    have hmC : (m : ℂ)⁻¹ ≠ 0 := by simpa using hm0.ne'
    rw [hp, Polynomial.natDegree_C_mul hmC] at h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    have h1 : p₀.coeff 0 = 1 := by
      have := hP.2.1
      rw [hPval, hc, Polynomial.eval_C] at this
      exact this
    have h2 := hleM 0 (by norm_num)
    rw [hPval, hc, h1, Polynomial.eval_C, eNorm_one] at h2
    exact absurd (h2.trans_lt hM1) (lt_irrefl _)
  obtain ⟨hIfin, hIcard⟩ := ncard_interior_le hpdeg hpne hpb
  set I := {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}
  set T := {t ∈ Icc (-1 : ℝ) 1 | ‖P t‖ₑ = M}
  have hsub : T ⊆ insert (-1) (insert 1 I) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1.1 with h1 | h1
    · exact Or.inl h1.symm
    rcases eq_or_lt_of_le ht.1.2 with h2 | h2
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨⟨h1, h2⟩, (hiff t).1 ht.2⟩)
  have hTfin : T.Finite := ((hIfin.insert _).insert _).subset hsub
  set F := hTfin.toFinset with hF
  have hFmem : ∀ t, t ∈ F ↔ t ∈ T := fun t ↦ hTfin.mem_toFinset
  -- `μ` lives on `T`
  have hae : ∀ᵐ z ∂μ, z ∈ (fun t : ℝ ↦ (t : ℂ)) '' T := by
    have h1 : ∀ᵐ z ∂μ, z ∈ seg := mem_ae_iff.2 hμ.1.2
    have h2 : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
    filter_upwards [h1, h2] with z hz hzs
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ⟨ht, hμ.enorm_eq_of_mem_support (continuous_polyFun n) isCompact_seg hP hzs⟩, rfl⟩
  set S := F.filter fun t : ℝ ↦ μ {(t : ℂ)} ≠ 0
  have hScard : n + 1 ≤ S.card := by
    by_contra hcon
    set q : ℂ[X] := ∏ t ∈ S, (Polynomial.X - Polynomial.C (t : ℂ)) with hq
    have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ fun t _ ↦
      Polynomial.monic_X_sub_C _
    have hqdeg : q.natDegree = S.card := by
      rw [hq, Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hqV : (fun z ↦ q.eval z) ∈ polyFun ℂ n :=
      mem_polyFun_iff.2 ⟨q, by lia, rfl⟩
    have h0 : sqInt μ (fun z ↦ q.eval z) = 0 := by
      have hnull : ∀ᵐ z ∂μ, q.eval z = 0 := by
        have h3 : ∀ᵐ z ∂μ, ∀ t ∈ F, z = (t : ℂ) → t ∈ S := by
          rw [Filter.eventually_all_finset]
          intro t ht
          by_cases h : μ {(t : ℂ)} = 0
          · filter_upwards [compl_mem_ae_iff.2 h] with z hz hzt
            exact absurd hzt hz
          · exact Filter.Eventually.of_forall fun _ _ ↦ Finset.mem_filter.2 ⟨ht, h⟩
        filter_upwards [hae, h3] with z hz hz3
        obtain ⟨t, ht, rfl⟩ := hz
        have htS := hz3 t ((hFmem t).2 ht) rfl
        rw [hq, Polynomial.eval_prod]
        exact Finset.prod_eq_zero htS (by simp)
      rw [sqInt, ← lintegral_zero (μ := μ)]
      refine lintegral_congr_ae ?_
      filter_upwards [hnull] with z hz
      simp [hz]
    have hdef := hμ.isDefinite (polyFun_determining_seg n) hz₀ _ hqV h0
    have hq0 : q = 0 := Polynomial.funext fun z ↦ by
      rw [Polynomial.eval_zero]
      exact congrFun hdef z
    exact hqm.ne_zero hq0
  have hSF : S.card ≤ F.card := Finset.card_filter_le _ _
  have hFT : F.card = T.ncard := (Set.ncard_eq_toFinset_card T hTfin).symm
  have hend : ∀ a b : ℝ, T ⊆ insert a (insert b I) → a ∈ T := by
    intro a b hab
    by_contra ha
    have h1 : T ⊆ insert b I := fun t ht ↦ (hab ht).resolve_left fun h ↦ ha (h ▸ ht)
    have h2 := Set.ncard_le_ncard h1 (hIfin.insert _)
    have h3 := Set.ncard_insert_le b I
    lia
  have hneg : (-1 : ℝ) ∈ T := hend _ _ hsub
  have hone : (1 : ℝ) ∈ T := hend 1 (-1) (by rwa [Set.insert_comm])
  have hFcard : F.card = n + 1 := by
    have h2 := Set.ncard_le_ncard hsub ((hIfin.insert _).insert _)
    have h3 := Set.ncard_insert_le (-1 : ℝ) (insert 1 I)
    have h4 := Set.ncard_insert_le (1 : ℝ) I
    lia
  have hSeq : S = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by lia)
  set x : Fin (n + 1) → ℝ := ⇑(F.orderEmbOfFin hFcard) with hx
  have hrange : range x = T := by
    rw [hx, Finset.range_orderEmbOfFin, hF, Set.Finite.coe_toFinset]
  have hxinj : Function.Injective x := (F.orderEmbOfFin hFcard).injective
  have hnodes : IsNodes x := by
    refine ⟨(F.orderEmbOfFin hFcard).strictMono, ?_, ?_⟩
    · have h0 : 0 < n + 1 := Nat.succ_pos n
      have h := Finset.orderEmbOfFin_zero hFcard h0
      refine h.trans (le_antisymm (Finset.min'_le _ _ ((hFmem _).2 hneg)) ?_)
      exact Finset.le_min' _ _ _ fun t ht ↦ ((hFmem t).1 ht).1.1
    · have h0 : 0 < n + 1 := Nat.succ_pos n
      have h := Finset.orderEmbOfFin_last hFcard h0
      refine h.trans (le_antisymm ?_ (Finset.le_max' _ _ ((hFmem _).2 hone)))
      exact Finset.max'_le _ _ _ fun t ht ↦ ((hFmem t).1 ht).1.2
  have hμx : μ ∈ probOn (range fun i ↦ (x i : ℂ)) := by
    refine ⟨hμ.1.1, ?_⟩
    have e : (range fun i ↦ (x i : ℂ)) = (fun t : ℝ ↦ (t : ℂ)) '' T := by
      rw [← hrange, ← range_comp]
      rfl
    rw [e]
    exact mem_ae_iff.1 hae
  set w : Fin (n + 1) → ℝ := fun i ↦ μ.real {(x i : ℂ)}
  have hμw : μ = nodeMeasure x w := eq_nodeMeasure hxinj hμx
  have hwpos : ∀ i, 0 < w i := by
    intro i
    have hi : x i ∈ S := hSeq ▸ Finset.orderEmbOfFin_mem F hFcard i
    exact ENNReal.toReal_pos (Finset.mem_filter.1 hi).2 (measure_ne_top _ _)
  refine ⟨x, hnodes, hrange, w, hwpos, ?_, hμw⟩
  have h1 : nodeMeasure x w univ = 1 := by rw [← hμw, measure_univ]
  rw [nodeMeasure_apply _ _ MeasurableSet.univ] at h1
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, mul_one] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hwpos i).le, ENNReal.ofReal_eq_one] at h1

/-- p. 442: an optimal prediction measure is `∑ w_i δ_{x_i}` with `-1 = x_0 < ⋯ < x_n = 1` and
`w_i > 0`. -/
theorem IsOptimalMeasure.exists_nodeMeasure (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg)
    (hμ : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧ ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      μ = nodeMeasure x w := by
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀) (continuous_polyFun n)
    isCompact_seg (exists_one n z₀)
  obtain ⟨x, hx, -, h⟩ := exists_nodes_of_isExtremalPoly hn hz₀ hP hμ
  exact ⟨x, hx, h⟩

/-- **Section 3**, the characterization: there are points `-1 = x_0 < ⋯ < x_n = 1` for which the
weights (14) give an optimal measure. This measure is the only optimal one, the polynomial of
Lemma 3.3 is the only one of extremal growth, and the maximal growth is `Λ(z₀)`. No other `n + 1`
points of `[-1, 1]` with the weights (14) give an optimal measure. -/
theorem exists_isNodes (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧
      (∀ μ, IsOptimalMeasure (polyFun ℂ n) seg z₀ μ ↔ μ = nodeMeasure x (optWeight x z₀)) ∧
      (∀ p, IsExtremalPoly (polyFun ℂ n) seg z₀ p ↔
        p = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀) ∧
      growth (polyFun ℂ n) seg z₀ = ENNReal.ofReal (lebesgueFun x z₀) ∧
      ∀ y : Fin (n + 1) → ℝ, StrictMono y → (∀ i, y i ∈ Icc (-1 : ℝ) 1) →
        IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure y (optWeight y z₀)) → y = x := by
  obtain ⟨μ, hμ, -⟩ := exists_isOptimalMeasure (V := polyFun ℂ n) (continuous_polyFun n)
    isCompact_seg seg_nonempty z₀
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀) (continuous_polyFun n)
    isCompact_seg (exists_one n z₀)
  obtain ⟨x, hx, hr, -⟩ := exists_nodes_of_isExtremalPoly hn hz₀ hP hμ
  have hxinj := hx.strictMono.injective
  have hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1 := fun i ↦ by
    have h : x i ∈ range x := mem_range_self i
    rw [hr] at h
    exact h.1
  have hz := ne_node hx₁ hz₀
  -- every optimal measure is the measure with the weights (14) on these points
  have huniq : ∀ ν, IsOptimalMeasure (polyFun ℂ n) seg z₀ ν →
      ν = nodeMeasure x (optWeight x z₀) := by
    intro ν hν
    obtain ⟨y, hy, hry, w, hw, hw₁, hνw⟩ := exists_nodes_of_isExtremalPoly hn hz₀ hP hν
    obtain rfl : y = x :=
      (hy.strictMono.range_inj_of_wellFoundedLT hx.strictMono).1 (hry.trans hr.symm)
    have hνy : ν ∈ probOn (range fun i ↦ (y i : ℂ)) :=
      hνw ▸ nodeMeasure_mem_probOn (fun i ↦ (hw i).le) hw₁
    exact (isOptimalMeasure_range_iff hxinj hz).1
      ⟨hνy, fun ρ hρ ↦ hν.2 ρ (probOn_nodes_subset hx₁ hρ)⟩
  have hopt : IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀)) :=
    huniq μ hμ ▸ hμ
  have hext : ∀ Q, IsExtremalPoly (polyFun ℂ n) seg z₀ Q →
      Q = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀ := fun Q hQ ↦
    (isPredictionPoly_nodeMeasure_iff hxinj hz).1
      (hopt.of_isExtremalPoly (continuous_polyFun n) isCompact_seg hQ).1
  refine ⟨x, hx, fun ν ↦ ⟨huniq ν, fun h ↦ h ▸ hopt⟩, fun Q ↦ ⟨hext Q, fun h ↦ ?_⟩,
    (growth_le_lebesgueFun hxinj hx₁ hz₀).2.2 hopt, fun y hy hy₁ hyopt ↦ ?_⟩
  · rw [h, ← hext P hP]
    exact hP
  · have hsub : range y ⊆ range x := by
      rintro _ ⟨i, rfl⟩
      by_contra hni
      have h1 := nodeMeasure_singleton hy.injective (optWeight y z₀) i
      rw [huniq _ hyopt, nodeMeasure_apply _ _ (measurableSet_singleton _),
        Finset.sum_eq_zero] at h1
      · exact (ENNReal.ofReal_pos.2 (optWeight_pos hy.injective (ne_node hy₁ hz₀) i)).ne h1
      · intro j _
        have : (x j : ℂ) ≠ (y i : ℂ) := fun h ↦ hni ⟨j, Complex.ofReal_injective h⟩
        simp [Complex.ofReal_inj.not.1 this]
    have hcard : (range x).ncard ≤ (range y).ncard := by
      rw [ncard_range_of_injective hxinj, ncard_range_of_injective hy.injective]
    exact (hy.range_inj_of_wellFoundedLT hx.strictMono).1
      (Set.eq_of_subset_of_ncard_le hsub hcard (finite_range x))

/-- The optimal prediction measure for `[-1, 1]` is unique. -/
theorem existsUnique_isOptimalMeasure (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) :
    ∃! μ, IsOptimalMeasure (polyFun ℂ n) seg z₀ μ := by
  obtain ⟨x, -, h, -⟩ := exists_isNodes hn hz₀
  exact ⟨_, (h _).2 rfl, fun μ hμ ↦ (h μ).1 hμ⟩

/-- The polynomial of extremal growth for `[-1, 1]` is unique. -/
theorem existsUnique_isExtremalPoly (hz₀ : z₀ ∉ seg) :
    ∃! p, IsExtremalPoly (polyFun ℂ n) seg z₀ p := by
  have hV := continuous_polyFun n
  have h1 := exists_one n z₀
  obtain ⟨μ, hμ, -⟩ := exists_isOptimalMeasure (V := polyFun ℂ n) hV isCompact_seg
    seg_nonempty z₀
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀) hV isCompact_seg h1
  exact ⟨P, hP, fun Q hQ ↦
    ((hμ.isDefinite (polyFun_determining_seg n) hz₀).existsUnique_isPredictionPoly
      hV isCompact_seg hμ.1 h1).unique (hμ.of_isExtremalPoly hV isCompact_seg hQ).1
      (hμ.of_isExtremalPoly hV isCompact_seg hP).1⟩

end OptPred
