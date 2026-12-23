/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Nodes

/-!
# Section 3: a complex point external to `[-1, 1]`

The optimal prediction measure is unique. Its support has `n + 1` points, `-1` and `1` among them,
and its weights are proportional to the values `|ℓ_i(z₀)|` of the Lagrange polynomials (the file
`OptimalPrediction.Nodes` has the results on these weights).
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial

namespace OptPred

variable {n : ℕ} {z₀ : ℂ} {x : Fin (n + 1) → ℝ} {w : Fin (n + 1) → ℝ} {μ : Measure ℂ}

/-- The segment `[-1, 1]` of the complex plane is compact. -/
theorem isCompact_seg : IsCompact seg := by
  exact isCompact_Icc.image Complex.continuous_ofReal

/-- A polynomial that vanishes on `[-1, 1]` is zero. -/
theorem polyFun_determining_seg (n : ℕ) : ∀ p ∈ polyFun ℂ n, (∀ z ∈ seg, p z = 0) → p = 0 := by
  intro p hp h
  obtain ⟨q, -, rfl⟩ := mem_polyFun_iff.1 hp
  have hinf : seg.Infinite := (Icc_infinite (by norm_num)).image Complex.ofReal_injective.injOn
  have hq : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (hinf.mono h)
  subst hq
  funext z
  simp

/-- The segment is not empty. -/
private theorem seg_nonempty : seg.Nonempty := ⟨((0 : ℝ) : ℂ), 0, by simp, rfl⟩

/-! ### The maximal growth -/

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

/-! ### The points where a polynomial bounded by `1` has modulus `1` -/

/-- On the real line `1 - p p̄` is the function `1 - |p|²`. -/
private theorem eval_one_sub_mul_map_conj (p : ℂ[X]) (t : ℝ) :
    (1 - p * p.map (starRingEnd ℂ)).eval (t : ℂ) = ((1 - ‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h : (p.map (starRingEnd ℂ)).eval (t : ℂ) = conj (p.eval (t : ℂ)) := by
    conv_lhs => rw [← Complex.conj_ofReal t]
    rw [Polynomial.eval_map_apply]
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, h, Complex.mul_conj']
  push_cast
  ring

/-- For `p` of degree `m ≥ 1` the polynomial `1 - p p̄` has degree `2m` and leading coefficient
`-|lc p|²`. -/
private theorem natDegree_leadingCoeff_one_sub_mul_map_conj {p : ℂ[X]} (hp : p.natDegree ≠ 0) :
    (1 - p * p.map (starRingEnd ℂ)).natDegree = p.natDegree + p.natDegree ∧
      (1 - p * p.map (starRingEnd ℂ)).leadingCoeff =
        -((‖p.leadingCoeff‖ ^ 2 : ℝ) : ℂ) := by
  have hp0 : p ≠ 0 := fun h ↦ hp (by simp [h])
  have hmap : p.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).2 hp0
  have hdeg : (p * p.map (starRingEnd ℂ)).natDegree = p.natDegree + p.natDegree := by
    rw [Polynomial.natDegree_mul hp0 hmap, Polynomial.natDegree_map]
  have hlt : (1 : ℂ[X]).natDegree < (p * p.map (starRingEnd ℂ)).natDegree := by
    rw [Polynomial.natDegree_one, hdeg]
    lia
  refine ⟨by rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hdeg], ?_⟩
  rw [Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree hlt),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_map, Complex.mul_conj']
  push_cast
  ring

/-- A polynomial that is real on the real line has a double zero at every real zero that is a local
minimum. -/
private theorem sq_X_sub_C_dvd_of_isLocalMin {H : ℂ[X]} {f : ℝ → ℝ}
    (hf : ∀ s : ℝ, H.eval (s : ℂ) = f s) {t : ℝ} (hmin : IsLocalMin f t) (ht : f t = 0) :
    (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 ∣ H := by
  rcases eq_or_ne H 0 with rfl | hH0
  · exact dvd_zero _
  have hroot : H.IsRoot (t : ℂ) := by rw [Polynomial.IsRoot.def, hf, ht, Complex.ofReal_zero]
  have hd : HasDerivAt (fun s : ℝ ↦ H.eval (s : ℂ)) (H.derivative.eval (t : ℂ)) t :=
    (H.hasDerivAt (t : ℂ)).comp_ofReal
  have hfd : HasDerivAt f (H.derivative.eval (t : ℂ)).re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have e : (Complex.reCLM ∘ fun s : ℝ ↦ H.eval (s : ℂ)) = f := by
      funext s
      simp only [Function.comp_apply, hf, Complex.reCLM_apply, Complex.ofReal_re]
    rwa [e] at this
  have h0 : (H.derivative.eval (t : ℂ)).re = 0 := hmin.hasDerivAt_eq_zero hfd
  have hfd' : HasDerivAt (fun s : ℝ ↦ H.eval (s : ℂ)) ((0 : ℝ) : ℂ) t := by
    have e : (fun s : ℝ ↦ H.eval (s : ℂ)) = fun s ↦ (f s : ℂ) := funext hf
    rw [e, ← h0]
    exact hfd.ofReal_comp
  have hder : H.derivative.IsRoot (t : ℂ) := by
    rw [Polynomial.IsRoot.def, hd.unique hfd', Complex.ofReal_zero]
  exact (Polynomial.le_rootMultiplicity_iff hH0).1
    ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hH0).2 ⟨hroot, hder⟩)

/-- If `1 - p p̄` has double zeros at the points of `s`, all smaller than `1`, and `|p(1)| ≤ 1`,
then `s` has fewer than `deg p` points: with `deg p` points `1 - |p|²` would be negative at `1`. -/
private theorem card_lt_natDegree_of_sq_dvd {p : ℂ[X]} (hp : p.natDegree ≠ 0) {s : Finset ℝ}
    (hsq : ∀ t ∈ s, (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 ∣
      1 - p * p.map (starRingEnd ℂ))
    (hs : ∀ t ∈ s, t < 1) (h1p : ‖p.eval ((1 : ℝ) : ℂ)‖ ≤ 1) : s.card < p.natDegree := by
  set H : ℂ[X] := 1 - p * p.map (starRingEnd ℂ) with hH
  obtain ⟨hHdeg, hlc⟩ := natDegree_leadingCoeff_one_sub_mul_map_conj hp
  rw [← hH] at hHdeg hlc
  have hH0 : H ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hHdeg
    lia
  set Q : ℂ[X] := ∏ t ∈ s, (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 with hQ
  have hQdvd : Q ∣ H := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ (Polynomial.pairwise_coprime_X_sub_C Complex.ofReal_injective hab).pow) hsq
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun t _ ↦
    (Polynomial.monic_X_sub_C _).pow 2
  have hQdeg : Q.natDegree = 2 * s.card := by
    rw [hQ, Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hle : 2 * s.card ≤ p.natDegree + p.natDegree := by
    rw [← hQdeg, ← hHdeg]
    exact Polynomial.natDegree_le_of_dvd hQdvd hH0
  have hne : s.card ≠ p.natDegree := by
    intro hcard
    have heq : H = Polynomial.C H.leadingCoeff * Q :=
      Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hQm hQdvd (by lia)
    have h1 := congrArg (Polynomial.eval ((1 : ℝ) : ℂ)) heq
    rw [eval_one_sub_mul_map_conj, Polynomial.eval_mul, Polynomial.eval_C, hlc, hQ,
      Polynomial.eval_prod] at h1
    have h2 : (∏ t ∈ s, ((Polynomial.X - Polynomial.C (t : ℂ)) ^ 2).eval ((1 : ℝ) : ℂ)) =
        ((∏ t ∈ s, (1 - t) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp
    rw [h2, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
    have h3 : 0 < ∏ t ∈ s, (1 - t) ^ 2 :=
      Finset.prod_pos fun t ht ↦ pow_pos (sub_pos.2 (hs t ht)) 2
    have h4 : 0 < ‖p.leadingCoeff‖ ^ 2 := by
      have : p.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.2 fun h ↦ hp (by simp [h])
      positivity
    nlinarith [mul_pos h4 h3, norm_nonneg (p.eval ((1 : ℝ) : ℂ))]
  lia

/-- p. 441: a polynomial of degree at most `n`, not constant and bounded by `1` on `[-1, 1]`, has
modulus `1` in at most `n - 1` interior points. -/
theorem ncard_interior_le {p : ℂ[X]} (hp : p.natDegree ≤ n) (hp₀ : p.natDegree ≠ 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) :
    {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.Finite ∧
      {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.ncard ≤ n - 1 := by
  set T := {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}
  have hsq : ∀ t ∈ T,
      (Polynomial.X - Polynomial.C (t : ℂ)) ^ 2 ∣ 1 - p * p.map (starRingEnd ℂ) := by
    intro t ht
    refine sq_X_sub_C_dvd_of_isLocalMin (f := fun s ↦ 1 - ‖p.eval (s : ℂ)‖ ^ 2)
      (eval_one_sub_mul_map_conj p) ?_ (by simp [ht.2])
    filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with s hs
    have h1 := h s (Ioo_subset_Icc_self hs)
    have h2 := norm_nonneg (p.eval (s : ℂ))
    simp only [ht.2]
    nlinarith
  have hfin : T.Finite := by
    have hH0 : 1 - p * p.map (starRingEnd ℂ) ≠ 0 := fun h0 ↦ by
      have h1 := (natDegree_leadingCoeff_one_sub_mul_map_conj hp₀).1
      rw [h0, Polynomial.natDegree_zero] at h1
      lia
    refine ((Polynomial.finite_setOfPred_isRoot hH0).preimage
      Complex.ofReal_injective.injOn).subset fun t ht ↦ ?_
    exact Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans (hsq t ht))
  refine ⟨hfin, ?_⟩
  have := card_lt_natDegree_of_sq_dvd hp₀ (s := hfin.toFinset)
    (fun t ht ↦ hsq t (hfin.mem_toFinset.1 ht)) (fun t ht ↦ (hfin.mem_toFinset.1 ht).1.2)
    (h 1 (by norm_num))
  rw [Set.ncard_eq_toFinset_card T hfin]
  lia

/-! ### The Lebesgue function and the criterion for the support -/

/-- **Remark 3.2.** The Lebesgue function at `z₀` is at least the maximal growth, with equality
exactly for the support of the optimal measure. -/
theorem growth_le_lebesgueFun (hx : Function.Injective x) (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hz₀ : z₀ ∉ seg) :
    growth (polyFun ℂ n) seg z₀ ≤ ENNReal.ofReal (lebesgueFun x z₀) ∧
      (growth (polyFun ℂ n) seg z₀ = ENNReal.ofReal (lebesgueFun x z₀) ↔
        IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀))) := by
  have hz := ne_ofReal_of_notMem_seg hx₁ hz₀
  have hμ := probOn_range_subset_probOn_seg hx₁ (nodeMeasure_optWeight_mem_probOn hx hz)
  have hval : christoffel (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ =
      ENNReal.ofReal (lebesgueFun x z₀) ^ 2 := by
    rw [christoffel_nodeMeasure_optWeight hx hz,
      ENNReal.ofReal_pow (lebesgueFun_pos hx hz).le]
  have hle := growth_sq_le_christoffel (polyFun ℂ n) hμ z₀
  rw [hval] at hle
  refine ⟨(ENNReal.pow_le_pow_left_iff two_ne_zero).1 hle, ?_⟩
  rw [isOptimalMeasure_iff_christoffel_eq (fun _ ↦ continuous_of_mem_polyFun) isCompact_seg, hval,
    and_iff_right hμ, eq_comm]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective h⟩

/-- **Remark 3.4.** The criterion for the support. The paper has `max = 1`; it is the same, because
`|signPoly| = 1` at the points `x_i`. -/
theorem isOptimalMeasure_nodeMeasure_iff (hx : Function.Injective x)
    (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hz₀ : z₀ ∉ seg) :
    IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀)) ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖(signPoly x z₀).eval (t : ℂ)‖ ≤ 1 := by
  have hz := ne_ofReal_of_notMem_seg hx₁ hz₀
  have hμ := probOn_range_subset_probOn_seg hx₁ (nodeMeasure_optWeight_mem_probOn hx hz)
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
    obtain ⟨Q, hQ⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀)
      (fun _ ↦ continuous_of_mem_polyFun)
      isCompact_seg (exists_mem_polyFun_eq_one n z₀)
    obtain ⟨hQP, hQs⟩ := hopt.of_isExtremalPoly (fun _ ↦ continuous_of_mem_polyFun) isCompact_seg hQ
    have e : Q = P := (isPredictionPoly_nodeMeasure_iff hx hz).1 hQP
    rw [e, hsq] at hQs
    exact ((ENNReal.pow_right_strictMono two_ne_zero).injective hQs).le
  · intro h
    refine hP.isOptimalMeasure hμ (le_antisymm ?_ (sqInt_le_supNorm_sq hμ P))
    rw [hsq]
    gcongr

/-! ### The support of the optimal measures -/

/-- An extremal polynomial, divided by its norm on the segment, is a polynomial of degree between
`1` and `n`, bounded by `1` on `[-1, 1]`, with modulus `1` where the extremal polynomial attains its
norm. -/
private theorem exists_normalized_of_isExtremalPoly (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) {P : ℂ → ℂ}
    (hP : IsExtremalPoly (polyFun ℂ n) seg z₀ P) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.natDegree ≠ 0 ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧
      ∀ t : ℝ, ‖P t‖ₑ = supNorm seg P ↔ ‖p.eval (t : ℂ)‖ = 1 := by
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
  exact ⟨p, hpdeg, hpne, hpb, hiff⟩

/-- An extremal polynomial attains its norm on `[-1, 1]` only at `±1` and at most `n - 1` other
points. -/
private theorem exists_subset_insert_of_isExtremalPoly (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg)
    {P : ℂ → ℂ} (hP : IsExtremalPoly (polyFun ℂ n) seg z₀ P) :
    ∃ I : Set ℝ, I.Finite ∧ I.ncard ≤ n - 1 ∧
      {t ∈ Icc (-1 : ℝ) 1 | ‖P t‖ₑ = supNorm seg P} ⊆ insert (-1) (insert 1 I) := by
  obtain ⟨p, hpdeg, hpne, hpb, hiff⟩ := exists_normalized_of_isExtremalPoly hn hz₀ hP
  obtain ⟨hIfin, hIcard⟩ := ncard_interior_le hpdeg hpne hpb
  refine ⟨_, hIfin, hIcard, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1.1 with h1 | h1
  · exact Or.inl h1.symm
  rcases eq_or_lt_of_le ht.1.2 with h2 | h2
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨⟨h1, h2⟩, (hiff t).1 ht.2⟩)

/-- A measure that is definite on the polynomials of degree at most `n` is not carried by `n` or
fewer points. -/
private theorem lt_card_of_isDefinite (hμ : IsDefinite (polyFun ℂ n) μ) {s : Finset ℂ}
    (hs : ∀ᵐ z ∂μ, z ∈ s) : n < s.card := by
  by_contra! hcon
  set q : ℂ[X] := ∏ a ∈ s, (Polynomial.X - Polynomial.C a) with hq
  have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _
  have hqdeg : q.natDegree = s.card := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hqV : (fun z ↦ q.eval z) ∈ polyFun ℂ n := mem_polyFun_iff.2 ⟨q, hqdeg.trans_le hcon, rfl⟩
  have h0 : sqInt μ (fun z ↦ q.eval z) = 0 := by
    rw [sqInt, ← lintegral_zero (μ := μ)]
    refine lintegral_congr_ae ?_
    filter_upwards [hs] with z hz
    have : q.eval z = 0 := by
      rw [hq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    simp [this]
  have hdef := hμ _ hqV h0
  exact hqm.ne_zero (Polynomial.funext fun z ↦ by
    rw [Polynomial.eval_zero]
    exact congrFun hdef z)

/-- A set of at least `n + 1` points made of `a`, `b` and at most `n - 1` others has exactly
`n + 1` points, and `a` and `b` belong to it. -/
private theorem mem_mem_ncard_of_subset_insert {α : Type*} {T I : Set α} {a b : α} (hn : 1 ≤ n)
    (hI : I.Finite) (hIcard : I.ncard ≤ n - 1) (hT : T ⊆ insert a (insert b I))
    (hcard : n < T.ncard) : a ∈ T ∧ b ∈ T ∧ T.ncard = n + 1 := by
  have key : ∀ c d : α, T ⊆ insert c (insert d I) → c ∈ T := by
    intro c d h
    by_contra hc
    have h1 : T ⊆ insert d I := fun t ht ↦ (h ht).resolve_left fun e ↦ hc (e ▸ ht)
    have h2 := Set.ncard_le_ncard h1 (hI.insert _)
    have h3 := Set.ncard_insert_le d I
    lia
  refine ⟨key a b hT, key b a (by rwa [Set.insert_comm]), ?_⟩
  have h2 := Set.ncard_le_ncard hT ((hI.insert _).insert _)
  have h3 := Set.ncard_insert_le a (insert b I)
  have h4 := Set.ncard_insert_le b I
  lia

/-- The `n + 1` points of a set of `[-1, 1]` that contains `±1`, in increasing order, are nodes. -/
private theorem isNodes_orderEmbOfFin {F : Finset ℝ} (hF : F.card = n + 1)
    (hsub : ∀ t ∈ F, t ∈ Icc (-1 : ℝ) 1) (hneg : (-1 : ℝ) ∈ F) (hone : (1 : ℝ) ∈ F) :
    IsNodes (F.orderEmbOfFin hF) where
  strictMono := (F.orderEmbOfFin hF).strictMono
  first := by
    refine (Finset.orderEmbOfFin_zero hF (Nat.succ_pos n)).trans
      (le_antisymm (Finset.min'_le _ _ hneg) ?_)
    exact Finset.le_min' _ _ _ fun t ht ↦ (hsub t ht).1
  last := by
    refine (Finset.orderEmbOfFin_last hF (Nat.succ_pos n)).trans
      (le_antisymm ?_ (Finset.le_max' _ _ hone))
    exact Finset.max'_le _ _ _ fun t ht ↦ (hsub t ht).2

/-- The nodes of an optimal measure are the points of `[-1, 1]` where an extremal polynomial `P`
attains its norm. -/
private theorem exists_nodes_of_isExtremalPoly (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) {P : ℂ → ℂ}
    (hP : IsExtremalPoly (polyFun ℂ n) seg z₀ P)
    (hμ : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧
      range x = {t ∈ Icc (-1 : ℝ) 1 | ‖P t‖ₑ = supNorm seg P} ∧
      ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ μ = nodeMeasure x w := by
  have := hμ.1.1
  have := hμ.1.1
  obtain ⟨I, hIfin, hIcard, hsub⟩ := exists_subset_insert_of_isExtremalPoly hn hz₀ hP
  set T := {t ∈ Icc (-1 : ℝ) 1 | ‖P t‖ₑ = supNorm seg P} 
  have hTfin : T.Finite := ((hIfin.insert _).insert _).subset hsub
  set F := hTfin.toFinset with hF
  have hFmem : ∀ t, t ∈ F ↔ t ∈ T := fun t ↦ hTfin.mem_toFinset
  -- `μ` lives on `T`, and it is definite
  have hae : ∀ᵐ z ∂μ, z ∈ F.image (fun t : ℝ ↦ (t : ℂ)) := by
    have h1 : ∀ᵐ z ∂μ, z ∈ seg := mem_ae_iff.2 hμ.1.2
    have h2 : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
    filter_upwards [h1, h2] with z hz hzs
    obtain ⟨t, ht, rfl⟩ := hz
    exact Finset.mem_image_of_mem _ ((hFmem t).2
      ⟨ht, hμ.enorm_eq_of_mem_support (fun _ ↦ continuous_of_mem_polyFun) isCompact_seg hP hzs⟩)
  have hdef := hμ.isDefinite (polyFun_determining_seg n) hz₀
  have hFT : F.card = T.ncard := (Set.ncard_eq_toFinset_card T hTfin).symm
  have hlt : n < F.card :=
    (lt_card_of_isDefinite hdef hae).trans_le Finset.card_image_le
  obtain ⟨hneg, hone, hTcard⟩ :=
    mem_mem_ncard_of_subset_insert hn hIfin hIcard hsub (hFT ▸ hlt)
  have hFcard : F.card = n + 1 := hFT.trans hTcard
  set x : Fin (n + 1) → ℝ := ⇑(F.orderEmbOfFin hFcard) with hx
  have hrange : range x = T := by
    rw [hx, Finset.range_orderEmbOfFin, hF, Set.Finite.coe_toFinset]
  have hnodes : IsNodes x := isNodes_orderEmbOfFin hFcard (fun t ht ↦ ((hFmem t).1 ht).1)
    ((hFmem _).2 hneg) ((hFmem _).2 hone)
  have hxinj := hnodes.strictMono.injective
  have hμx : μ ∈ probOn (range fun i ↦ (x i : ℂ)) := by
    refine ⟨hμ.1.1, ?_⟩
    have e : (range fun i ↦ (x i : ℂ)) = (F.image fun t : ℝ ↦ (t : ℂ) : Set ℂ) := by
      rw [Finset.coe_image, hF, Set.Finite.coe_toFinset, ← hrange, ← range_comp]
      rfl
    rw [e]
    exact mem_ae_iff.1 hae
  set w : Fin (n + 1) → ℝ := fun i ↦ μ.real {(x i : ℂ)}
  have hμw : μ = nodeMeasure x w := eq_nodeMeasure hxinj hμx
  -- no point of `T` is a null set, as `μ` cannot live on the `n` others
  have hwpos : ∀ i, 0 < w i := by
    intro i
    have hi : μ {(x i : ℂ)} ≠ 0 := by
      intro h0
      have hmem : (x i : ℂ) ∈ F.image fun t : ℝ ↦ (t : ℂ) :=
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem F hFcard i)
      have hae' : ∀ᵐ z ∂μ, z ∈ (F.image fun t : ℝ ↦ (t : ℂ)).erase (x i : ℂ) := by
        filter_upwards [hae, compl_mem_ae_iff.2 h0] with z hz hzi
        exact Finset.mem_erase.2 ⟨hzi, hz⟩
      have h1 := lt_card_of_isDefinite hdef hae'
      rw [Finset.card_erase_of_mem hmem,
        Finset.card_image_of_injective _ Complex.ofReal_injective, hFcard] at h1
      lia
    exact ENNReal.toReal_pos hi (measure_ne_top _ _)
  have : IsProbabilityMeasure (nodeMeasure x w) := hμw ▸ hμ.1.1
  exact ⟨x, hnodes, hrange, w, hwpos,
    sum_eq_one_of_nodeMeasure (x := x) fun i ↦ (hwpos i).le, hμw⟩

/-- p. 442: an optimal prediction measure is `∑ w_i δ_{x_i}` with `-1 = x_0 < ⋯ < x_n = 1` and
`w_i > 0`. -/
theorem IsOptimalMeasure.exists_nodeMeasure (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg)
    (hμ : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧ ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      μ = nodeMeasure x w := by
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀)
    (fun _ ↦ continuous_of_mem_polyFun)
    isCompact_seg (exists_mem_polyFun_eq_one n z₀)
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
  obtain ⟨μ, hμ, -⟩ := exists_isOptimalMeasure (V := polyFun ℂ n)
    (fun _ ↦ continuous_of_mem_polyFun)
    isCompact_seg seg_nonempty z₀
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀)
    (fun _ ↦ continuous_of_mem_polyFun)
    isCompact_seg (exists_mem_polyFun_eq_one n z₀)
  obtain ⟨x, hx, hr, -⟩ := exists_nodes_of_isExtremalPoly hn hz₀ hP hμ
  have hxinj := hx.strictMono.injective
  have hx₁ := hx.mem_Icc
  have hz := ne_ofReal_of_notMem_seg hx₁ hz₀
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
      ⟨hνy, fun ρ hρ ↦ hν.2 ρ (probOn_range_subset_probOn_seg hx₁ hρ)⟩
  have hopt : IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀)) :=
    huniq μ hμ ▸ hμ
  have hext : ∀ Q, IsExtremalPoly (polyFun ℂ n) seg z₀ Q →
      Q = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀ := fun Q hQ ↦
    (isPredictionPoly_nodeMeasure_iff hxinj hz).1
      (hopt.of_isExtremalPoly (fun _ ↦ continuous_of_mem_polyFun) isCompact_seg hQ).1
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
      · exact (ENNReal.ofReal_pos.2 (optWeight_pos hy.injective
        (ne_ofReal_of_notMem_seg hy₁ hz₀) i)).ne h1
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
  have hV : ∀ p ∈ polyFun ℂ n, Continuous p := fun _ ↦ continuous_of_mem_polyFun
  have h1 := exists_mem_polyFun_eq_one n z₀
  obtain ⟨μ, hμ, -⟩ := exists_isOptimalMeasure (V := polyFun ℂ n) hV isCompact_seg
    seg_nonempty z₀
  obtain ⟨P, hP⟩ := exists_isExtremalPoly (V := polyFun ℂ n) (z₀ := z₀) hV isCompact_seg h1
  exact ⟨P, hP, fun Q hQ ↦
    ((hμ.isDefinite (polyFun_determining_seg n) hz₀).existsUnique_isPredictionPoly
      hV isCompact_seg hμ.1 h1).unique (hμ.of_isExtremalPoly hV isCompact_seg hQ).1
      (hμ.of_isExtremalPoly hV isCompact_seg hP).1⟩

end OptPred
