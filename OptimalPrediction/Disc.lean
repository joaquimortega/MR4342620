/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Equivalence

/-!
# Proposition 2.5: optimal prediction measures on the disc

For `K` the closed unit disc and `|z₀| > 1`, the Poisson kernel of the point `1/conj z₀` is an
optimal prediction measure of every order. The paper has the Poisson kernel of `1/z₀`, which is
optimal only for real `z₀`.

## Implementation notes

* The moments of the Poisson kernel come from the Poisson integral formula of Mathlib
  (`DiffContOnCl.circleAverage_poissonKernel_smul`), not from the term by term integration (12).
* NOTEBOOK (p. 440–441): Proposition 2.5 takes the Poisson kernel of `1/z₀`. It has to be the
  kernel of `1/conj z₀`; accordingly the quadratic form of `G⁻¹` is evaluated at the conjugate of
  the vector `(z₀ʲ)`. See `isOptimalMeasure_poissonMeasure_neg_arg_iff`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate Matrix

namespace OptPred

/-! ### The Toeplitz matrix `G(z)` -/

/-- The matrix `G(z)` of p. 440, with the entries `z^{j-i}` above and `conj z^{i-j}` below the
diagonal. -/
@[expose] noncomputable def toeplitz (n : ℕ) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ if i ≤ j then z ^ ((j : ℕ) - i) else conj z ^ ((i : ℕ) - j)

/-- The tridiagonal matrix of p. 440. -/
@[expose] noncomputable def toeplitzInv (n : ℕ) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ • Matrix.of fun i j ↦
    if i = j then (if i = 0 ∨ i = Fin.last n then -1 else -(1 + (‖z‖ : ℂ) ^ 2))
    else if (j : ℕ) = i + 1 then z else if (i : ℕ) = j + 1 then conj z else 0

/-- The entry `(i, j)` of `G(z)` for natural indices. -/
private noncomputable def tEntry (z : ℂ) (i j : ℕ) : ℂ :=
  if i ≤ j then z ^ (j - i) else conj z ^ (i - j)

private lemma tEntry_le {z : ℂ} {i j m : ℕ} (h : i + m = j) : tEntry z i j = z ^ m := by
  rw [tEntry, ite_eq_left (by lia), show j - i = m by lia]

private lemma tEntry_ge {z : ℂ} {i j m : ℕ} (h : j + m = i) : tEntry z i j = conj z ^ m := by
  unfold tEntry
  split_ifs with h'
  · obtain rfl : m = 0 := by lia
    rw [show j - i = 0 by lia, pow_zero, pow_zero]
  · rw [show i - j = m by lia]

private lemma sum_ite_val_eq {n m : ℕ} (hm : m < n + 1) (f : ℕ → ℂ) :
    ∑ k : Fin (n + 1), (if (k : ℕ) = m then f k else 0) = f m := by
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (n + 1))]
  · simp
  · exact fun k _ hk ↦ ite_eq_right fun h ↦ hk (Fin.ext h)
  · simp

private lemma sum_ite_val_succ {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℂ) :
    ∑ k : Fin (n + 1), (if m = (k : ℕ) + 1 then f k else 0) =
      if 0 < m then f (m - 1) else 0 := by
  split_ifs with h
  · rw [← sum_ite_val_eq (n := n) (m := m - 1) (by lia) f]
    exact Finset.sum_congr rfl fun k _ ↦ if_congr (by lia) rfl rfl
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by lia)

private lemma sum_ite_val_add_one {n m : ℕ} (f : ℕ → ℂ) :
    ∑ k : Fin (n + 1), (if (k : ℕ) = m + 1 then f k else 0) =
      if m < n then f (m + 1) else 0 := by
  split_ifs with h
  · exact sum_ite_val_eq (by lia) f
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by lia)

/-- The diagonal of the tridiagonal matrix, without the factor. -/
private noncomputable def dEntry (n : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  if i = 0 ∨ i = n then -1 else -(1 + (‖z‖ : ℂ) ^ 2)

private lemma toeplitzInv_apply (n : ℕ) (z : ℂ) (i j : Fin (n + 1)) :
    toeplitzInv n z i j = ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      ((if (i : ℕ) = j then dEntry n z i else 0) + (if (j : ℕ) = i + 1 then z else 0) +
        (if (i : ℕ) = j + 1 then conj z else 0)) := by
  simp only [toeplitzInv, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dEntry,
    Fin.ext_iff, Fin.val_zero, Fin.val_last]
  congr 1
  by_cases h : (i : ℕ) = j
  · simp [h]
  · by_cases h' : (j : ℕ) = i + 1
    · simp [h', show ¬ (i : ℕ) = i + 1 + 1 by lia]
    · simp [h, h']

private lemma norm_sq_sub_one_ne {z : ℂ} (hz : ‖z‖ ≠ 1) : (‖z‖ : ℂ) ^ 2 - 1 ≠ 0 := by
  rw [sub_ne_zero]
  norm_cast
  rwa [pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

private lemma toeplitz_row {n : ℕ} (hn : 1 ≤ n) (z : ℂ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    tEntry z i j * dEntry n z j + (if 0 < j then tEntry z i (j - 1) * z else 0) +
      (if j < n then tEntry z i (j + 1) * conj z else 0) =
        if i = j then (‖z‖ : ℂ) ^ 2 - 1 else 0 := by
  have hab : (‖z‖ : ℂ) ^ 2 = z * conj z := (Complex.mul_conj' z).symm
  unfold dEntry
  rw [hab]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [ite_eq_left (Or.inl rfl), ite_eq_right (lt_irrefl 0), ite_eq_left (show 0 < n by lia)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [tEntry_le (m := 0) (add_zero _), tEntry_le (m := 1) (by lia), ite_eq_left rfl]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by lia⟩
      rw [tEntry_ge (m := m + 1) (by lia), tEntry_ge (m := m) (by lia), ite_eq_right (by lia)]
      ring
  rcases hj.eq_or_lt with rfl | hjn
  · rw [ite_eq_left (Or.inr rfl), ite_eq_left hj0, ite_eq_right (lt_irrefl j)]
    rcases hi.eq_or_lt with rfl | hin
    · rw [tEntry_le (m := 0) (add_zero _), tEntry_ge (m := 1) (by lia), ite_eq_left rfl]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - i - 1, by lia⟩
      rw [tEntry_le (m := m + 1) (by lia), tEntry_le (m := m) (by lia), ite_eq_right (by lia)]
      ring
  rw [ite_eq_right (by lia), ite_eq_left hj0, ite_eq_left hjn]
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - i - 1, by lia⟩
    rw [tEntry_le (m := m + 1) (by lia), tEntry_le (m := m) (by lia),
      tEntry_le (m := m + 2) (by lia), ite_eq_right (by lia)]
    ring
  · rw [tEntry_le (m := 0) (add_zero _), tEntry_ge (m := 1) (by lia),
      tEntry_le (m := 1) (by lia), ite_eq_left rfl]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, i = j + 1 + m := ⟨i - j - 1, by lia⟩
    rw [tEntry_ge (m := m + 1) (by lia), tEntry_ge (m := m + 2) (by lia),
      tEntry_ge (m := m) (by lia), ite_eq_right (by lia)]
    ring

/-- p. 440, for `n ≥ 1`. -/
theorem toeplitz_mul_toeplitzInv {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    toeplitz n z * toeplitzInv n z = 1 := by
  ext i j
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  have hT : ∀ k : Fin (n + 1), toeplitz n z i k = tEntry z i k := fun k ↦ rfl
  have hsum : (toeplitz n z * toeplitzInv n z) i j = ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      (∑ k : Fin (n + 1), (if (k : ℕ) = j then tEntry z i k * dEntry n z k else 0) +
        ∑ k : Fin (n + 1), (if (j : ℕ) = k + 1 then tEntry z i k * z else 0) +
        ∑ k : Fin (n + 1), (if (k : ℕ) = j + 1 then tEntry z i k * conj z else 0)) := by
    rw [Matrix.mul_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hT, toeplitzInv_apply, mul_left_comm]
    congr 1
    rw [mul_add, mul_add, mul_ite, mul_ite, mul_ite, mul_zero]
  rw [hsum, sum_ite_val_eq j.isLt (fun k ↦ tEntry z i k * dEntry n z k),
    sum_ite_val_succ hj (fun k ↦ tEntry z i k * z),
    sum_ite_val_add_one (fun k ↦ tEntry z i k * conj z), toeplitz_row hn z hi hj,
    Matrix.one_apply]
  simp only [Fin.ext_iff]
  split_ifs
  · exact inv_mul_cancel₀ (norm_sq_sub_one_ne hz)
  · exact mul_zero _

private lemma toeplitz_zero (z : ℂ) : toeplitz 0 z = 1 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [toeplitz]

private lemma toeplitzInv_mulVec {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≠ 1) (hz₀ : z ≠ 0) :
    toeplitzInv n z *ᵥ (fun j : Fin (n + 1) ↦ z⁻¹ ^ (j : ℕ)) =
      Pi.single (Fin.last n) (z⁻¹ ^ n) := by
  ext i
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
  have hsum : (toeplitzInv n z *ᵥ fun j : Fin (n + 1) ↦ z⁻¹ ^ (j : ℕ)) i =
      ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      (∑ k : Fin (n + 1), (if (k : ℕ) = i then dEntry n z i * z⁻¹ ^ (k : ℕ) else 0) +
        ∑ k : Fin (n + 1), (if (k : ℕ) = i + 1 then z * z⁻¹ ^ (k : ℕ) else 0) +
        ∑ k : Fin (n + 1), (if (i : ℕ) = k + 1 then conj z * z⁻¹ ^ (k : ℕ) else 0)) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toeplitzInv_apply, mul_assoc, add_mul, add_mul, ite_mul, ite_mul, ite_mul, zero_mul]
    simp only [eq_comm (a := (i : ℕ)) (b := (k : ℕ))]
  rw [hsum, sum_ite_val_eq i.isLt (fun k ↦ dEntry n z i * z⁻¹ ^ k),
    sum_ite_val_add_one (fun k ↦ z * z⁻¹ ^ k), sum_ite_val_succ hi (fun k ↦ conj z * z⁻¹ ^ k),
    Pi.single_apply]
  simp only [Fin.ext_iff, Fin.val_last]
  have hab : (‖z‖ : ℂ) ^ 2 = z * conj z := (Complex.mul_conj' z).symm
  have hc := norm_sq_sub_one_ne hz
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz₀
  rw [inv_mul_eq_iff_eq_mul₀ hc]
  unfold dEntry
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
  · rw [h0, ite_eq_left (Or.inl rfl), ite_eq_left (show 0 < n by lia), ite_eq_right (lt_irrefl 0),
      ite_eq_right (show ¬ 0 = n by lia)]
    linear_combination hzz
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨i - 1, by lia⟩
  rw [hm, ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
  rcases (hm ▸ hi : m + 1 ≤ n).eq_or_lt with h | h
  · rw [ite_eq_left (Or.inr h), ite_eq_right (show ¬ m + 1 < n by lia), ite_eq_left h, ← h, hab]
    linear_combination (-(conj z) * z⁻¹ ^ m) * hzz
  · rw [ite_eq_right (show ¬ (m + 1 = 0 ∨ m + 1 = n) by lia), ite_eq_left h, ite_eq_right h.ne, hab]
    linear_combination (z⁻¹ ^ (m + 1) - conj z * z⁻¹ ^ m) * hzz

/-- p. 441: `P*(z) G(z)⁻¹ P(z) = |z|^{-2n}` for the vector `P(z) = (1, z⁻¹, …, z⁻ⁿ)`. -/
theorem dotProduct_toeplitz_inv {n : ℕ} {z : ℂ} (hz : ‖z‖ ≠ 1) (hz₀ : z ≠ 0) :
    (fun j : Fin (n + 1) ↦ conj ((z ^ (j : ℕ))⁻¹)) ⬝ᵥ
      (toeplitz n z)⁻¹ *ᵥ (fun j : Fin (n + 1) ↦ (z ^ (j : ℕ))⁻¹) = ((‖z‖ : ℂ) ^ (2 * n))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [toeplitz_zero, dotProduct]
  have hP : (fun j : Fin (n + 1) ↦ (z ^ (j : ℕ))⁻¹) = fun j : Fin (n + 1) ↦ z⁻¹ ^ (j : ℕ) := by
    simp only [inv_pow]
  rw [Matrix.inv_eq_right_inv (toeplitz_mul_toeplitzInv hn hz), hP,
    toeplitzInv_mulVec hn hz hz₀, dotProduct_single, Fin.val_last, inv_pow, ← inv_pow,
    map_pow, ← mul_pow, map_inv₀, ← mul_inv, mul_comm (conj z), Complex.mul_conj', inv_pow,
    ← pow_mul]

/-! ### The Poisson kernel -/

theorem poissonDensity_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    poissonDensity r φ θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := by
  set α : ℝ := θ - φ with hα
  set q : ℂ := r * Complex.exp (α * Complex.I) with hq
  have hqn : ‖q‖ < 1 := by
    rwa [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr₀]
  have hqc : ‖conj q‖ < 1 := by rwa [RCLike.norm_conj]
  have hcq : conj q = r * Complex.exp (-(α * Complex.I)) := by
    rw [hq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  have hsum : HasSum (fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ) *
      Complex.exp (k * (θ - φ) * Complex.I)) ((1 - q)⁻¹ + conj q * (1 - conj q)⁻¹) := by
    have hθ : (θ : ℂ) - φ = α := by rw [hα, Complex.ofReal_sub]
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · refine (hasSum_geometric_of_norm_lt_one hqn).congr_fun fun k ↦ ?_
      rw [hq, mul_pow, ← Complex.exp_natCast_mul, Int.natAbs_natCast, Complex.ofReal_pow, hθ,
        Int.cast_natCast, mul_assoc]
    · refine ((hasSum_geometric_of_norm_lt_one hqc).mul_left (conj q)).congr_fun fun k ↦ ?_
      rw [← pow_succ', hcq, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow, hθ,
        show (-((k : ℤ) + 1)).natAbs = k + 1 by lia]
      push_cast
      ring_nf
  have h1 : 1 - q ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hqn
  have h2 : 1 - conj q ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hqc
  have hN : Complex.normSq (1 - q) = 1 - 2 * r * Real.cos α + r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [hq, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α
  have hM : Complex.normSq q = r ^ 2 := by
    rw [hq, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I]
    ring
  have hval : (1 - q)⁻¹ + conj q * (1 - conj q)⁻¹ =
      (((1 - r ^ 2) / (1 - 2 * r * Real.cos α + r ^ 2) : ℝ) : ℂ) := by
    have hc : 1 - conj q = conj (1 - q) := by rw [map_sub, map_one]
    rw [← hN, ← hM, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.mul_conj, ← Complex.mul_conj, ← hc]
    field_simp
    ring
  rw [poissonDensity, hsum.tsum_eq, hval, Complex.ofReal_re]

private lemma poissonDenom_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : ℝ) :
    0 < 1 - 2 * r * Real.cos x + r ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one x) hr₀,
    mul_pos (sub_pos.2 hr₁) (sub_pos.2 hr₁)]

private lemma poissonDensity_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    0 ≤ poissonDensity r φ θ := by
  rw [poissonDensity_eq hr₀ hr₁]
  exact div_nonneg (by nlinarith) (poissonDenom_pos hr₀ hr₁ _).le

private lemma measurable_poissonDensity {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    Measurable (poissonDensity r φ) := by
  rw [funext (poissonDensity_eq hr₀ hr₁ φ)]
  fun_prop

private lemma measurable_expMulI : Measurable fun θ : ℝ ↦ Complex.exp (θ * Complex.I) :=
  (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (θ * Complex.I)).measurable

private lemma poissonDensity_eq_poissonKernel {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    poissonDensity r φ θ =
      poissonKernel 0 (r * Complex.exp (φ * Complex.I)) (circleMap 0 1 θ) := by
  have hw : ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr₀]
  have hz : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul]
  simp only [poissonKernel_def, sub_zero]
  rw [poissonDensity_eq hr₀ hr₁, hw, hz,
    Complex.norm_exp_ofReal_mul_I, one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  linear_combination -(Real.sin_sq_add_cos_sq θ) - r ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The Poisson integral formula for `poissonMeasure`. -/
private lemma integral_poissonMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    ∫ z, f z ∂poissonMeasure r φ = f (r * Complex.exp (φ * Complex.I)) := by
  have hw : (r : ℂ) * Complex.exp (φ * Complex.I) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hr₀]
  rw [← hf.diffContOnCl.circleAverage_poissonKernel_smul hw, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, poissonMeasure,
    integral_map measurable_expMulI.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_poissonDensity hr₀ hr₁ φ).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have h0 : 0 ≤ poissonDensity r φ θ / (2 * Real.pi) :=
    div_nonneg (poissonDensity_nonneg hr₀ hr₁ φ θ) Real.two_pi_pos.le
  simp only [ENNReal.toReal_ofReal h0, Pi.smul_apply']
  rw [smul_smul, inv_mul_eq_div, ← poissonDensity_eq_poissonKernel hr₀ hr₁, circleMap_zero,
    Complex.ofReal_one, one_mul]

theorem poissonMeasure_mem_probOn {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    poissonMeasure r φ ∈ probOn (sphere (0 : ℂ) 1) := by
  refine ⟨⟨?_⟩, ?_⟩
  · have h := integral_poissonMeasure hr₀ hr₁ φ (f := fun _ ↦ 1) (differentiable_const 1)
    rw [integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h
  · rw [poissonMeasure, Measure.map_apply measurable_expMulI isClosed_sphere.measurableSet.compl]
    refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
    exact (hθ (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ))).elim

/-- (12), for `j ≥ 0`. -/
theorem integral_pow_poissonMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) (j : ℕ) :
    ∫ z, z ^ j ∂poissonMeasure r φ = (r * Complex.exp (φ * Complex.I)) ^ j := by
  exact integral_poissonMeasure hr₀ hr₁ φ (differentiable_pow j)

/-- The Gram matrix of the monomials for a measure on the circle with the moments `w^j`, `j ≤ n`. -/
theorem gram_pow_eq_toeplitz {n : ℕ} {ν : Measure ℂ} (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) {w : ℂ}
    (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = w ^ j) :
    gram (fun (i : Fin (n + 1)) (z : ℂ) ↦ z ^ (i : ℕ)) ν = toeplitz n w := by
  ext i j
  have := hν.1
  have hae : ∀ᵐ z ∂ν, conj z * z = 1 := by
    filter_upwards [mem_ae_iff.2 hν.2] with z hz
    rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_pow]
  simp only [gram, toeplitz, Matrix.of_apply]
  split_ifs with h
  · have h' : (i : ℕ) ≤ j := h
    rw [← hw _ (show (j : ℕ) - i ≤ n by lia)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h'
    rw [hm, Nat.add_sub_cancel_left, pow_add, map_pow, ← mul_assoc, ← mul_pow, hz, one_pow,
      one_mul]
  · have h' : (j : ℕ) ≤ i := (not_le.1 h).le
    rw [← map_pow, ← hw _ (show (i : ℕ) - j ≤ n by lia), ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h'
    rw [hm, Nat.add_sub_cancel_left, pow_add, map_mul, map_pow, map_pow, mul_right_comm,
      ← mul_pow, hz, one_pow, one_mul]

/-! ### Optimal measures -/

variable {n : ℕ} {z₀ : ℂ}

private lemma norm_inv_conj_lt_one (hz₀ : 1 < ‖z₀‖) : ‖(conj z₀)⁻¹‖ < 1 := by
  rw [norm_inv, RCLike.norm_conj]
  exact inv_lt_one_of_one_lt₀ hz₀

private lemma ne_zero_of_one_lt_norm (hz₀ : 1 < ‖z₀‖) : z₀ ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans hz₀)

private lemma probOn_sphere_subset :
    probOn (sphere (0 : ℂ) 1) ⊆ probOn (closedBall (0 : ℂ) 1) := fun _ hμ ↦
  ⟨hμ.1, measure_mono_null (compl_subset_compl.2 sphere_subset_closedBall) hμ.2⟩

private lemma polar_inv_conj (hz₀ : z₀ ≠ 0) :
    ((‖z₀‖⁻¹ : ℝ) : ℂ) * Complex.exp (z₀.arg * Complex.I) = (conj z₀)⁻¹ := by
  have h := Complex.norm_mul_exp_arg_mul_I z₀
  have h0 : (‖z₀‖ : ℂ) ≠ 0 := by simpa using hz₀
  have h1 : (conj z₀) ≠ 0 := by simpa using hz₀
  have h2 : z₀ * conj z₀ = (‖z₀‖ : ℂ) ^ 2 := Complex.mul_conj' z₀
  have h3 : Complex.exp (z₀.arg * Complex.I) = z₀ / ‖z₀‖ := by
    rw [eq_div_iff h0, mul_comm]
    exact h
  rw [h3]
  push_cast
  field_simp
  linear_combination h2

private lemma poisson_moments (hz₀ : 1 < ‖z₀‖) (j : ℕ) :
    ∫ z, z ^ j ∂poissonMeasure ‖z₀‖⁻¹ z₀.arg = (conj z₀)⁻¹ ^ j := by
  rw [integral_pow_poissonMeasure (by positivity) (inv_lt_one_of_one_lt₀ hz₀),
    polar_inv_conj (ne_zero_of_one_lt_norm hz₀)]

private lemma poisson_mem (hz₀ : 1 < ‖z₀‖) (φ : ℝ) :
    poissonMeasure ‖z₀‖⁻¹ φ ∈ probOn (sphere (0 : ℂ) 1) :=
  poissonMeasure_mem_probOn (by positivity) (inv_lt_one_of_one_lt₀ hz₀) φ

/-- p. 441: every probability measure on the circle with the moments of the Poisson kernel up to
the order `n` has the variance `|z₀|^{2n}`. -/
theorem christoffel_eq_of_moments (hz₀ : 1 < ‖z₀‖) {ν : Measure ℂ}
    (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) :
    christoffel (polyFun ℂ n) ν z₀ = ‖z₀‖ₑ ^ (2 * n) := by
  set w : ℂ := (conj z₀)⁻¹ with hwdef
  have hw1 : ‖w‖ ≠ 1 := (norm_inv_conj_lt_one hz₀).ne
  have hw0 : w ≠ 0 := by simpa [hwdef] using ne_zero_of_one_lt_norm hz₀
  obtain ⟨b, hb⟩ := exists_monomialBasis ℂ n
  have hV : ∀ p ∈ polyFun ℂ n, Continuous p := fun p hp ↦ continuous_of_mem_polyFun hp
  have hK : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere _ _
  have hG : gram (fun i ↦ (b i : ℂ → ℂ)) ν = toeplitz n w := by
    rw [funext hb]
    exact gram_pow_eq_toeplitz hν hw
  have hdet : (toeplitz n w).det ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [toeplitz_zero]
    · exact Matrix.det_ne_zero_of_right_inverse (toeplitz_mul_toeplitzInv hn hw1)
  have hdef : IsDefinite (polyFun ℂ n) ν :=
    (isDefinite_iff_det_gram hV hK hν b).2 (hG ▸ hdet)
  rw [hdef.christoffel_eq_gram hV hK hν b z₀, hG]
  have h1 : (fun i ↦ (b i : ℂ → ℂ) z₀) = fun j : Fin (n + 1) ↦ conj ((w ^ (j : ℕ))⁻¹) := by
    funext j
    rw [hb, hwdef, inv_pow, inv_inv, map_pow, Complex.conj_conj]
  have h2 : (fun i ↦ conj ((b i : ℂ → ℂ) z₀)) = fun j : Fin (n + 1) ↦ (w ^ (j : ℕ))⁻¹ := by
    funext j
    rw [hb, hwdef, inv_pow, inv_inv, map_pow]
  rw [h1, h2, dotProduct_toeplitz_inv hw1 hw0]
  have h3 : ((‖w‖ : ℂ) ^ (2 * n))⁻¹ = ((‖z₀‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [hwdef, norm_inv, RCLike.norm_conj, Complex.ofReal_inv, inv_pow, inv_inv,
      Complex.ofReal_pow]
  rw [h3, RCLike.re_to_complex, Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private lemma growth_le_pow (hz₀ : 1 < ‖z₀‖) :
    growth (polyFun ℂ n) (closedBall 0 1) z₀ ≤ ‖z₀‖ₑ ^ n := by
  have hμ := poisson_mem hz₀ z₀.arg
  have h := growth_sq_le_christoffel (polyFun ℂ n) (probOn_sphere_subset hμ) z₀
  rw [christoffel_eq_of_moments hz₀ hμ fun j _ ↦ poisson_moments hz₀ j, mul_comm,
    pow_mul] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

private lemma pow_div_mem (n : ℕ) (z₀ : ℂ) : (fun z ↦ (z / z₀) ^ n) ∈ polyFun ℂ n := by
  refine mem_polyFun_iff.2 ⟨(Polynomial.C z₀⁻¹ * Polynomial.X) ^ n, ?_, ?_⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    exact (Nat.mul_le_mul_left n ((Polynomial.natDegree_C_mul_le _ _).trans
      Polynomial.natDegree_X_le)).trans_eq (mul_one n)
  · funext z
    simp [div_eq_inv_mul]

private lemma supNorm_pow_div_le (hz₀ : 1 < ‖z₀‖) :
    supNorm (closedBall (0 : ℂ) 1) (fun z ↦ (z / z₀) ^ n) ≤ (‖z₀‖ₑ ^ n)⁻¹ := by
  refine iSup₂_le fun z hz ↦ ?_
  rw [eNorm_pow, div_eq_mul_inv, eNorm_mul, eNorm_inv (ne_zero_of_one_lt_norm hz₀),
    ENNReal.inv_pow]
  refine pow_le_pow_left (mul_le_of_le_one_left' ?_) n
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (mem_closedBall_zero_iff.1 hz)

/-- The polynomial `z^n` has extremal growth, quoted from [2] in the paper. -/
theorem isExtremalPoly_pow (hz₀ : 1 < ‖z₀‖) :
    IsExtremalPoly (polyFun ℂ n) (closedBall 0 1) z₀ fun z ↦ (z / z₀) ^ n := by
  refine ⟨pow_div_mem n z₀, ?_, fun q hq hq1 ↦ ?_⟩
  · simp [ne_zero_of_one_lt_norm hz₀]
  refine (supNorm_pow_div_le hz₀).trans (ENNReal.inv_le_iff_inv_le.1 ?_)
  refine le_trans ?_ (growth_le_pow hz₀)
  exact le_iSup₂_of_le q hq (le_iSup_of_le hq1 le_rfl)

theorem growth_closedBall (hz₀ : 1 < ‖z₀‖) :
    growth (polyFun ℂ n) (closedBall 0 1) z₀ = ‖z₀‖ₑ ^ n := by
  refine le_antisymm (growth_le_pow hz₀) ?_
  rw [(isExtremalPoly_pow hz₀).growth_eq]
  exact ENNReal.le_inv_iff_le_inv.1 (supNorm_pow_div_le hz₀)

/-- p. 441: every such measure is optimal. -/
theorem isOptimalMeasure_of_moments (hz₀ : 1 < ‖z₀‖) {ν : Measure ℂ}
    (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ ν := by
  have hV : ∀ p ∈ polyFun ℂ n, Continuous p := fun p hp ↦ continuous_of_mem_polyFun hp
  refine (isOptimalMeasure_iff_christoffel_eq hV (isCompact_closedBall _ _)).2
    ⟨probOn_sphere_subset hν, ?_⟩
  rw [christoffel_eq_of_moments hz₀ hν hw, growth_closedBall hz₀, ← pow_mul, mul_comm]

/-- **Proposition 2.5**, corrected: the Poisson kernel of `1/conj z₀` is optimal for all degrees. -/
theorem isOptimalMeasure_poissonMeasure (hz₀ : 1 < ‖z₀‖) (n : ℕ) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ (poissonMeasure ‖z₀‖⁻¹ z₀.arg) := by
  exact isOptimalMeasure_of_moments hz₀ (poisson_mem hz₀ _) fun j _ ↦ poisson_moments hz₀ j

/-- The measure printed in Proposition 2.5, the Poisson kernel of `1/z₀`, is optimal only for real
`z₀`. -/
theorem isOptimalMeasure_poissonMeasure_neg_arg_iff (hz₀ : 1 < ‖z₀‖) (hn : 1 ≤ n) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ (poissonMeasure ‖z₀‖⁻¹ (-z₀.arg)) ↔
      z₀.im = 0 := by
  have hz0 := ne_zero_of_one_lt_norm hz₀
  have hmom : ∀ j, ∫ z, z ^ j ∂poissonMeasure ‖z₀‖⁻¹ (-z₀.arg) = z₀⁻¹ ^ j := by
    intro j
    rw [integral_pow_poissonMeasure (by positivity) (inv_lt_one_of_one_lt₀ hz₀)]
    have h := congrArg conj (polar_inv_conj hz0)
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, map_inv₀, Complex.conj_conj] at h
    rw [Complex.ofReal_neg, neg_mul, h]
  have hν := poisson_mem hz₀ (-z₀.arg)
  refine ⟨fun hopt ↦ ?_, fun him ↦ ?_⟩
  swap
  · refine isOptimalMeasure_of_moments hz₀ hν fun j _ ↦ ?_
    rw [hmom, Complex.conj_eq_iff_im.2 him]
  have hV : ∀ p ∈ polyFun ℂ n, Continuous p := fun p hp ↦ continuous_of_mem_polyFun hp
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hP := (hopt.of_isExtremalPoly hV hK (isExtremalPoly_pow hz₀)).1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hh : (fun z : ℂ ↦ z ^ m * (z - z₀)) ∈ polyFun ℂ (m + 1) := by
    refine mem_polyFun_iff.2 ⟨Polynomial.X ^ m * (Polynomial.X - Polynomial.C z₀), ?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_sub_C]
    · simp
  have h0 := hP.integral_conj_mul_eq_zero hV hK (probOn_sphere_subset hν) hh (by simp)
  set μ := poissonMeasure ‖z₀‖⁻¹ (-z₀.arg) with hμ
  have := hν.1
  have hint : Integrable (fun z : ℂ ↦ z) μ := by
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [mem_ae_iff.2 hν.2] with z hz
    exact (mem_sphere_zero_iff_norm.1 hz).le
  have hintc : Integrable (fun z : ℂ ↦ conj z) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint
  have hae : (fun z : ℂ ↦ conj ((z / z₀) ^ (m + 1)) * (z ^ m * (z - z₀))) =ᵐ[μ]
      fun z ↦ conj (z₀⁻¹ ^ (m + 1)) * (1 - z₀ * conj z) := by
    filter_upwards [mem_ae_iff.2 hν.2] with z hz
    have h1 : conj z * z = 1 := by
      rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_pow]
    have h2 : conj z ^ m * z ^ m = 1 := by rw [← mul_pow, h1, one_pow]
    rw [div_eq_inv_mul, mul_pow, map_mul, map_pow conj z, pow_succ (conj z)]
    linear_combination (conj (z₀⁻¹ ^ (m + 1)) * conj z * (z - z₀)) * h2 +
      conj (z₀⁻¹ ^ (m + 1)) * h1
  have h1 : ∫ z, z ∂μ = z₀⁻¹ := by simpa using hmom 1
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub (integrable_const _) (hintc.const_mul _), integral_const_mul, integral_conj,
    h1, integral_const, probReal_univ, one_smul] at h0
  have h2 := (mul_eq_zero.1 h0).resolve_left (by simpa using hz0)
  rw [sub_eq_zero, map_inv₀, eq_comm, mul_inv_eq_one₀ (by simpa using hz0)] at h2
  exact Complex.conj_eq_iff_im.1 h2.symm

/-- p. 441: there are also discrete optimal measures, so optimal measures are not unique. -/
theorem exists_isOptimalMeasure_finite (hz₀ : 1 < ‖z₀‖) (n : ℕ) :
    ∃ ν, IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ ν ∧
      ν ≠ poissonMeasure ‖z₀‖⁻¹ z₀.arg ∧ (∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) ∧
      ∃ s : Finset ℂ, ↑s ⊆ sphere (0 : ℂ) 1 ∧ ν (↑s)ᶜ = 0 := by
  set b : Fin (n + 1) → ℂ → ℂ := fun i z ↦ z ^ (i : ℕ) with hb
  have hbc : ∀ i, Continuous (b i) := fun i ↦ continuous_pow _
  have hμ := poisson_mem hz₀ z₀.arg
  obtain ⟨ν, hν, hG, s, hs, hνs⟩ := exists_gram_eq_of_mem_convexHull
    (gram_mem_convexHull hbc (isCompact_sphere _ _) hμ)
  have hmom : ∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j := by
    intro j hj
    have h := congrFun (congrFun hG 0) ⟨j, Nat.lt_succ_of_le hj⟩
    simpa [gram, hb, poisson_moments hz₀] using h
  refine ⟨ν, isOptimalMeasure_of_moments hz₀ hν hmom, fun h ↦ ?_, hmom, s, hs, hνs⟩
  have hs0 : poissonMeasure ‖z₀‖⁻¹ z₀.arg s = 0 := by
    rw [poissonMeasure, Measure.map_apply measurable_expMulI s.measurableSet]
    refine withDensity_absolutelyContinuous _ _ (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self ?_)
    have hc := s.countable_toSet.preimage_circleMap 0 (one_ne_zero (α := ℝ))
    have he : (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) = circleMap 0 1 := by
      funext θ
      rw [circleMap_zero, Complex.ofReal_one, one_mul]
    rw [he]
    exact hc.measure_zero _
  have := hμ.1
  rw [h] at hνs
  have h1 := measure_add_measure_compl (μ := poissonMeasure ‖z₀‖⁻¹ z₀.arg) s.measurableSet
  rw [hs0, hνs, add_zero, measure_univ] at h1
  exact zero_ne_one h1

end OptPred
