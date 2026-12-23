/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Interval

/-!
# The classical results quoted in the introduction

Hoel and Levine: for a real point outside `[-1, 1]` the support of the optimal measure is the set of
the extremal points of the Chebyshev polynomial. Erdős: for real polynomials and `|z₀| ≥ 1` the
Chebyshev polynomial has extremal growth.
-/

public section

open MeasureTheory Set Polynomial
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {n : ℕ}

/-- The extremal points of `T_n` in increasing order. -/
@[expose] noncomputable def chebNodes (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  -Real.cos (i * Real.pi / n)

theorem isNodes_chebNodes (hn : 1 ≤ n) : IsNodes (chebNodes n) where
  strictMono i j hij := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hmem : ∀ k : Fin (n + 1), (k : ℝ) * Real.pi / n ∈ Icc 0 Real.pi := fun k ↦ by
      have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn', mul_comm Real.pi]
      gcongr
    refine neg_lt_neg (Real.strictAntiOn_cos (hmem i) (hmem j) ?_)
    have : (i : ℝ) < j := by exact_mod_cast hij
    gcongr
  first := by simp [chebNodes]
  last := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
    simp [chebNodes, mul_div_cancel_left₀ _ hn']

private theorem chebNodes_mem_Icc (i : Fin (n + 1)) : chebNodes n i ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_le_neg (Real.cos_le_one _), neg_le.mp (Real.neg_one_le_cos _)⟩

private theorem eval_T_chebNodes (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (Chebyshev.T ℂ n).eval (chebNodes n i : ℂ) = (-1) ^ (n - i : ℕ) := by
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have h : chebNodes n i = Chebyshev.node n (n - i) := by
    rw [chebNodes, Chebyshev.node, ← Real.cos_pi_sub, Nat.cast_sub hi]
    congr 1
    field_simp
  rw [← Chebyshev.complex_ofReal_eval_T, h,
    Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le _ _))]
  push_cast
  rfl

private theorem norm_eval_T_le_one {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(Chebyshev.T ℂ n).eval (t : ℂ)‖ ≤ 1 := by
  rw [← Chebyshev.complex_ofReal_eval_T, Complex.norm_real]
  exact Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ht)

private theorem eval_ell (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (z : ℂ) :
    (ell x i).eval z = ∏ j ∈ Finset.univ.erase i, ((x i : ℂ) - x j)⁻¹ * (z - x j) := by
  simp [ell, Lagrange.basis, Lagrange.basisDivisor, eval_prod]

/-- The sign of `∏_{j ≠ i} (x_i - x_j)` is `(-1)^(n - i)`. -/
private theorem prod_sub_pos {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (i : Fin (n + 1)) :
    0 < (-1) ^ (n - i : ℕ) * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  have hf : (Finset.univ.erase i).filter (i < ·) = Finset.Ioi i := by
    ext j
    simpa using fun h : i < j ↦ h.ne'
  have h : ∏ j ∈ Finset.univ.erase i, (if i < j then (-1 : ℝ) else 1) = (-1) ^ (n - i : ℕ) := by
    rw [Finset.prod_ite, hf]
    simp
  rw [← h, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j hj ↦ ?_
  split_ifs with hij
  · linarith [hx hij]
  · have : j < i := lt_of_le_of_ne (not_lt.mp hij) (Finset.ne_of_mem_erase hj)
    linarith [hx this]

private theorem quad_nonneg {a b r s : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hr : 1 ≤ r) (hs : |s| ≤ r) : 0 ≤ r ^ 2 - (a + b) * s + a * b := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  rcases le_total 0 (a + b) with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hs₂),
      mul_nonneg (sub_nonneg.mpr (ha.2.trans hr)) (sub_nonneg.mpr (hb.2.trans hr))]
  · have ha' : 0 ≤ r + a := by linarith [ha.1]
    have hb' : 0 ≤ r + b := by linarith [hb.1]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (neg_le_iff_add_nonneg.mp hs₁), mul_nonneg ha' hb']

/-- The signs of `Re (ℓ_i(z) conj ℓ_j(z))` alternate when `|z| ≥ 1`. -/
private theorem sign_re_ell_nonneg {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : 1 ≤ ‖z‖) (hne : ∀ i, z ≠ x i)
    (i j : Fin (n + 1)) :
    0 ≤ (-1) ^ (n - i : ℕ) * (-1) ^ (n - j : ℕ) *
      ((ell x i).eval z * conj ((ell x j).eval z)).re := by
  set W : Fin (n + 1) → ℝ := fun k ↦ ∏ l ∈ Finset.univ.erase k, (x k - x l) with hW
  set ω : ℂ := ∏ l, (z - x l) with hω
  have hsub : ∀ k, z - x k ≠ 0 := fun k ↦ sub_ne_zero.mpr (hne k)
  have hell : ∀ k, (ell x k).eval z = ω / (W k) / (z - x k) := fun k ↦ by
    rw [eval_ell, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hω,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hW]
    push_cast
    rw [div_right_comm, mul_div_cancel_left₀ _ (hsub k), inv_mul_eq_div]
  have key : (ell x i).eval z * conj ((ell x j).eval z) =
      ((Complex.normSq ω / (W i * W j * Complex.normSq (z - x i) * Complex.normSq (z - x j)) :
        ℝ) : ℂ) * (conj (z - x i) * (z - x j)) := by
    have hi : conj (z - x i) ≠ 0 := (_root_.map_ne_zero _).mpr (hsub i)
    have hj : conj (z - x j) ≠ 0 := (_root_.map_ne_zero _).mpr (hsub j)
    have hi' := hsub i
    have hj' := hsub j
    rw [hell, hell, map_div₀, map_div₀, Complex.conj_ofReal]
    push_cast [Complex.normSq_eq_conj_mul_self]
    field_simp
  have hre : (conj (z - x i) * (z - x j)).re =
      ‖z‖ ^ 2 - (x i + x j) * z.re + x i * x j := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_sub, Complex.conj_ofReal, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [key, Complex.re_ofReal_mul, hre]
  have hq := quad_nonneg (hx₁ i) (hx₁ j) hz (Complex.abs_re_le_norm z)
  have hWi : 0 < (-1) ^ (n - i : ℕ) * W i := prod_sub_pos hx i
  have hWj : 0 < (-1) ^ (n - j : ℕ) * W j := prod_sub_pos hx j
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k)⁻¹ = (-1) ^ k := fun k ↦ by rw [← inv_pow, inv_neg_one]
  have hpos : 0 ≤ (-1) ^ (n - i : ℕ) * (-1) ^ (n - j : ℕ) / (W i * W j) := by
    have h := inv_nonneg.mpr (mul_pos hWi hWj).le
    rwa [mul_inv, mul_inv, mul_inv, hsq, hsq, mul_mul_mul_comm, ← mul_inv (W i),
      ← div_eq_mul_inv] at h
  have := mul_nonneg (mul_nonneg hpos (div_nonneg (Complex.normSq_nonneg ω)
    (mul_nonneg (Complex.normSq_nonneg (z - x i)) (Complex.normSq_nonneg (z - x j))))) hq
  refine this.trans_eq ?_
  ring

private theorem ofReal_notMem_seg {t : ℝ} (ht : 1 < |t|) : (t : ℂ) ∉ seg := by
  rintro ⟨s, hs, h⟩
  rw [Complex.ofReal_inj] at h
  exact ht.not_ge (h ▸ abs_le.mpr hs)

private theorem ofReal_ne_chebNodes {t : ℝ} (ht : 1 < |t|) (i : Fin (n + 1)) :
    (t : ℂ) ≠ chebNodes n i := by
  rw [Ne, Complex.ofReal_inj]
  rintro rfl
  exact ht.not_ge (abs_le.mpr (chebNodes_mem_Icc i))

/-- For a real point outside `[-1, 1]` the polynomial of Lemma 3.3 is `± T_n`. -/
private theorem exists_signPoly_eq (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ signPoly (chebNodes n) t = C s * Chebyshev.T ℂ n ∧
      s * (Chebyshev.T ℂ n).eval (t : ℂ) = lebesgueFun (chebNodes n) t := by
  set x := chebNodes n with hxdef
  have hx : IsNodes x := isNodes_chebNodes hn
  have hne : ∀ i, (t : ℂ) ≠ x i := ofReal_ne_chebNodes ht
  set r : Fin (n + 1) → ℝ :=
    fun i ↦ ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ * (t - x j) with hr
  have hell : ∀ i, (ell x i).eval (t : ℂ) = r i := fun i ↦ by
    rw [eval_ell, hr]
    push_cast
    rfl
  have hr₀ : ∀ i, r i ≠ 0 := fun i ↦ by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ mul_ne_zero (inv_ne_zero ?_) ?_
    · exact sub_ne_zero.mpr (hx.strictMono.injective.ne (Finset.ne_of_mem_erase hj).symm)
    · exact sub_ne_zero.mpr fun h ↦ hne j (by rw [h])
  have hsign : ∀ i, r i / |r i| = (-1) ^ (n - i : ℕ) * (r (Fin.last n) / |r (Fin.last n)|) := by
    intro i
    have h := sign_re_ell_nonneg hx.strictMono chebNodes_mem_Icc
      (z := t) (by rw [Complex.norm_real]; exact ht.le) hne i (Fin.last n)
    rw [hell, hell, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
    have h' : 0 < (-1) ^ (n - i : ℕ) * (r i * r (Fin.last n)) :=
      h.lt_of_ne' (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (hr₀ i) (hr₀ _)))
    have habs := abs_of_pos h'
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul] at habs
    have h₁ := abs_ne_zero.mpr (hr₀ i)
    have h₂ := abs_ne_zero.mpr (hr₀ (Fin.last n))
    field_simp
    exact mul_left_cancel₀ h₁ (by
      linear_combination r i * habs - (-1) ^ (n - i : ℕ) * r (Fin.last n) * sq_abs (r i))
  have hcsgn : ∀ i, csgn ((ell x i).eval (t : ℂ)) = ((r i / |r i| : ℝ) : ℂ) := fun i ↦ by
    rw [hell, csgn, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_div]
  set s : ℂ := ((r (Fin.last n) / |r (Fin.last n)| : ℝ) : ℂ) with hs
  have hs₂ : s ^ 2 = 1 := by
    rw [hs, ← Complex.ofReal_pow, div_pow, sq_abs, div_self (pow_ne_zero _ (hr₀ _)),
      Complex.ofReal_one]
  have hpoly : signPoly x t = C s * Chebyshev.T ℂ n := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i ↦ (x i : ℂ))
      (Complex.ofReal_injective.comp hx.strictMono.injective) (fun i ↦ ?_) ?_
    · rw [signPoly_eval_node hx.strictMono.injective, hcsgn, hsign, eval_mul, eval_C, hxdef,
        eval_T_chebNodes hn, hs]
      push_cast
      ring
    · rw [Fintype.card_fin, Nat.lt_succ_iff, max_le_iff]
      constructor
      · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_le _ _).trans ?_
        have hinj : InjOn (fun j ↦ (x j : ℂ)) (Finset.univ : Finset (Fin (n + 1))) :=
          (Complex.ofReal_injective.comp hx.strictMono.injective).injOn
        exact (Lagrange.natDegree_basis hinj (Finset.mem_univ i)).trans_le (by simp)
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  refine ⟨s, hs₂, hpoly, ?_⟩
  rw [← eval_C_mul, ← hpoly, signPoly, lebesgueFun, eval_finsetSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, hcsgn, hell, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
    div_mul_eq_mul_div, ← abs_mul_abs_self (r i), mul_self_div_self]

/-- p. 435 (Hoel–Levine): the optimal measure for a real point. -/
theorem isOptimalMeasure_ofReal_iff (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg t μ ↔
      μ = nodeMeasure (chebNodes n) (optWeight (chebNodes n) t) := by
  have hz := ofReal_notMem_seg ht
  obtain ⟨s, hs, hpoly, -⟩ := exists_signPoly_eq hn ht
  have hopt : IsOptimalMeasure (polyFun ℂ n) seg t
      (nodeMeasure (chebNodes n) (optWeight (chebNodes n) t)) := by
    refine (isOptimalMeasure_nodeMeasure_iff (isNodes_chebNodes hn).strictMono.injective
      chebNodes_mem_Icc hz).mpr fun u hu ↦ ?_
    have hs' : ‖s‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).mp (by rw [← norm_pow, hs, norm_one])
    rw [hpoly, eval_C_mul, norm_mul, hs', one_mul]
    exact norm_eval_T_le_one hu
  exact ⟨fun h ↦ (existsUnique_isOptimalMeasure hn hz).unique h hopt, fun h ↦ h ▸ hopt⟩

/-- (11) -/
theorem christoffel_ofReal (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) :
    christoffel (polyFun ℂ n) (nodeMeasure (chebNodes n) (optWeight (chebNodes n) t)) t =
      ENNReal.ofReal ((Chebyshev.T ℝ n).eval t ^ 2) := by
  obtain ⟨s, hs, -, hval⟩ := exists_signPoly_eq hn ht
  rw [christoffel_nodeMeasure_optWeight (isNodes_chebNodes hn).strictMono.injective
    (ofReal_ne_chebNodes ht)]
  congr 1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_pow, Chebyshev.complex_ofReal_eval_T, ← hval, mul_pow,
    hs, one_mul]

/-- p. 436: `T_n` has extremal growth at the real points outside `[-1, 1]`. -/
theorem isExtremalPoly_T_iff {t : ℝ} (ht : 1 < |t|) {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg t p ↔
      p = fun z ↦ (Chebyshev.T ℂ n).eval z / (Chebyshev.T ℂ n).eval (t : ℂ) := by
  have hz := ofReal_notMem_seg ht
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hone : ∀ q ∈ polyFun ℂ 0, q (t : ℂ) = 1 → q = fun _ ↦ 1 := by
      intro q hq hqt
      obtain ⟨P, hP, rfl⟩ := mem_polyFun_iff.mp hq
      rw [eq_C_of_natDegree_le_zero hP] at hqt ⊢
      simp only [eval_C] at hqt ⊢
      rw [hqt]
    simp only [Nat.cast_zero, Chebyshev.T_zero, eval_one, div_one]
    refine ⟨fun h ↦ hone p h.1 h.2.1, ?_⟩
    rintro rfl
    exact ⟨one_mem_polyFun 0, rfl, fun q hq hqt ↦ (congrArg _ (hone q hq hqt)).ge⟩
  · obtain ⟨s, hs, hpoly, hval⟩ := exists_signPoly_eq hn ht
    have hs₀ : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hfun : (fun z ↦ (signPoly (chebNodes n) t).eval z / lebesgueFun (chebNodes n) t) =
        fun z ↦ (Chebyshev.T ℂ n).eval z / (Chebyshev.T ℂ n).eval (t : ℂ) := by
      funext z
      rw [← hval, hpoly, eval_C_mul, mul_div_mul_left _ _ hs₀]
    have huniq := existsUnique_isExtremalPoly (n := n) hz
    obtain ⟨P, hP, -⟩ := huniq
    have hopt := (isOptimalMeasure_ofReal_iff hn ht).mpr rfl
    have hpred := (hopt.of_isExtremalPoly (fun _ ↦ continuous_of_mem_polyFun) isCompact_seg hP).1
    rw [isPredictionPoly_nodeMeasure_iff (isNodes_chebNodes hn).strictMono.injective
      (ofReal_ne_chebNodes ht), hfun] at hpred
    exact ⟨fun h ↦ (existsUnique_isExtremalPoly hz).unique h (hpred ▸ hP),
      fun h ↦ h ▸ hpred ▸ hP⟩

/-- p. 436 (Erdős): for real polynomials and `|z₀| ≥ 1` the maximum is `|T_n(z₀)|`. -/
theorem isGreatest_norm_aeval_real (n : ℕ) {z₀ : ℂ} (hz₀ : 1 ≤ ‖z₀‖) :
    IsGreatest {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) ∧
        M = ‖aeval z₀ p‖} ‖(Chebyshev.T ℂ n).eval z₀‖ := by
  constructor
  · refine ⟨Chebyshev.T ℝ n, ?_, fun t ht ↦ ?_, ?_⟩
    · rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    · exact Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ht)
    · rw [Chebyshev.aeval_T]
  rintro M ⟨p, hp, hbound, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_C_of_natDegree_le_zero hp] at hbound ⊢
    simpa using hbound 0 (by simp)
  have hx := isNodes_chebNodes hn
  set x := chebNodes n with hxdef
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ) with hPdef
  have hPx : ∀ i, P.eval (x i : ℂ) = ((p.eval (x i) : ℝ) : ℂ) := fun i ↦ by
    rw [hPdef, ← Complex.coe_algebraMap, eval_map_apply]
  rw [aeval_def, ← eval_map, ← hPdef]
  by_cases hnode : ∃ i, z₀ = x i
  · obtain ⟨i, rfl⟩ := hnode
    rw [hPx, Complex.norm_real, hxdef, eval_T_chebNodes hn, norm_pow, norm_neg, norm_one, one_pow]
    exact hbound _ (chebNodes_mem_Icc i)
  rw [not_exists] at hnode
  have hinj : InjOn (fun i ↦ (x i : ℂ)) (Finset.univ : Finset (Fin (n + 1))) :=
    (Complex.ofReal_injective.comp hx.strictMono.injective).injOn
  have hinterp : ∀ Q : ℂ[X], Q.natDegree ≤ n →
      Q.eval z₀ = ∑ i, Q.eval (x i : ℂ) * (ell x i).eval z₀ := fun Q hQ ↦ by
    have hdeg : Q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (degree_le_of_natDegree_le hQ).trans_lt (by exact_mod_cast n.lt_succ_self)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [ell, Lagrange.interpolate_apply, eval_finsetSum]
  have hsq : ∀ a : Fin (n + 1) → ℝ, ‖∑ i, (a i : ℂ) * (ell x i).eval z₀‖ ^ 2 =
      ∑ i, ∑ j, a i * a j * ((ell x i).eval z₀ * conj ((ell x j).eval z₀)).re := fun a ↦ by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hP : P.eval z₀ = ∑ i, ((p.eval (x i) : ℝ) : ℂ) * (ell x i).eval z₀ := by
    rw [hinterp P (natDegree_map_le.trans hp)]
    simp only [hPx]
  have hT : (Chebyshev.T ℂ n).eval z₀ =
      ∑ i : Fin (n + 1), (((-1) ^ (n - i : ℕ) : ℝ) : ℂ) * (ell x i).eval z₀ := by
    rw [hinterp _ (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hxdef, eval_T_chebNodes hn]
    push_cast
    rfl
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hP, hT, hsq,
    hsq fun i : Fin (n + 1) ↦ (-1) ^ (n - i : ℕ)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hsign := sign_re_ell_nonneg hx.strictMono chebNodes_mem_Icc hz₀ hnode i j
  rw [← abs_of_nonneg hsign]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_mul ((-1 : ℝ) ^ _ * _), abs_mul ((-1 : ℝ) ^ _), abs_neg_one_pow,
    abs_neg_one_pow]
  gcongr
  · exact hbound _ (chebNodes_mem_Icc i)
  · exact hbound _ (chebNodes_mem_Icc j)

end OptPred
