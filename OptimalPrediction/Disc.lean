/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Equivalence
public import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Proposition 2.5: optimal prediction measures on the disc

For `K` the closed unit disc and `|z₀| > 1`, the Poisson kernel of the point `1/conj z₀` is an
optimal prediction measure of every order. The paper has the Poisson kernel of `1/z₀`, which is
optimal only for real `z₀`.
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

/-- Above the diagonal the entries of `G(z)` are the powers of `z`. -/
private lemma tEntry_le {z : ℂ} {i j m : ℕ} (h : i + m = j) : tEntry z i j = z ^ m := by
  rw [tEntry, ite_eq_left (by lia), show j - i = m by lia]

/-- Below the diagonal the entries of `G(z)` are the powers of `conj z`. -/
private lemma tEntry_ge {z : ℂ} {i j m : ℕ} (h : j + m = i) : tEntry z i j = conj z ^ m := by
  unfold tEntry
  split_ifs with h'
  · obtain rfl : m = 0 := by lia
    rw [show j - i = 0 by lia, pow_zero, pow_zero]
  · rw [show i - j = m by lia]

/-- The diagonal of the tridiagonal matrix, without the factor. -/
private noncomputable def dEntry (n : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  if i = 0 ∨ i = n then -1 else -(1 + (‖z‖ : ℂ) ^ 2)

/-- The tridiagonal matrix is a diagonal matrix plus two shifts. -/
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

/-- The transpose of the tridiagonal matrix of `z` is the one of `conj z`. -/
private lemma transpose_toeplitzInv (n : ℕ) (z : ℂ) :
    (toeplitzInv n z)ᵀ = toeplitzInv n (conj z) := by
  ext i j
  have hd : (if (j : ℕ) = i then dEntry n z j else 0) =
      if (i : ℕ) = j then dEntry n z i else 0 := by
    split_ifs with h h' h'
    · rw [h]
    all_goals lia
  have hd' : dEntry n (conj z) i = dEntry n z i := by rw [dEntry, dEntry, RCLike.norm_conj]
  rw [Matrix.transpose_apply, toeplitzInv_apply, toeplitzInv_apply, RCLike.norm_conj,
    Complex.conj_conj, hd, hd', add_right_comm]

/-- A column of the tridiagonal matrix has at most three entries, so the product of a row vector
with it has at most three terms. -/
private lemma sum_mul_toeplitzInv {n : ℕ} (z : ℂ) (f : ℕ → ℂ) (j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), f k * toeplitzInv n z k j = ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      (f j * dEntry n z j + (if 0 < (j : ℕ) then f (j - 1) * z else 0) +
        (if (j : ℕ) < n then f (j + 1) * conj z else 0)) := by
  have hterm : ∀ k : ℕ, f k * (((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      ((if k = j then dEntry n z k else 0) + (if (j : ℕ) = k + 1 then z else 0) +
        (if k = j + 1 then conj z else 0))) = ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      ((if k = j then f k * dEntry n z k else 0) +
        (if k = j - 1 then (if 0 < (j : ℕ) then f k * z else 0) else 0) +
        (if k = j + 1 then f k * conj z else 0)) := fun k ↦ by
    have h : (if (j : ℕ) = k + 1 then f k * z else 0) =
        if k = j - 1 then (if 0 < (j : ℕ) then f k * z else 0) else 0 := by
      rw [← ite_and]
      exact if_congr (by lia) rfl rfl
    rw [mul_left_comm]
    congr 1
    simp only [mul_add, mul_ite, mul_zero, h]
  simp only [toeplitzInv_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f k * (((‖z‖ : ℂ) ^ 2 - 1)⁻¹ *
      ((if k = j then dEntry n z k else 0) + (if (j : ℕ) = k + 1 then z else 0) +
        (if k = j + 1 then conj z else 0)))),
    Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 j.isLt),
    ite_eq_left (Finset.mem_range.2 (by lia : (j : ℕ) - 1 < n + 1))]
  simp only [Finset.mem_range, Nat.add_lt_add_iff_right]

/-- The factor of the tridiagonal matrix is defined off the unit circle. -/
private lemma norm_sq_sub_one_ne {z : ℂ} (hz : ‖z‖ ≠ 1) : (‖z‖ : ℂ) ^ 2 - 1 ≠ 0 := by
  rw [sub_ne_zero]
  norm_cast
  rwa [pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- The entry `(i, j)` of the product of `G(z)` with the tridiagonal matrix, without the factor. -/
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

/-- p. 440: the tridiagonal matrix is the inverse of `G(z)`, for `n ≥ 1`. -/
theorem toeplitz_mul_toeplitzInv {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    toeplitz n z * toeplitzInv n z = 1 := by
  ext i j
  have h : (toeplitz n z * toeplitzInv n z) i j =
      ∑ k : Fin (n + 1), tEntry z i k * toeplitzInv n z k j := rfl
  rw [h, sum_mul_toeplitzInv z (tEntry z i), toeplitz_row hn z i.is_le j.is_le, Matrix.one_apply]
  simp only [Fin.ext_iff]
  split_ifs
  · exact inv_mul_cancel₀ (norm_sq_sub_one_ne hz)
  · exact mul_zero _

/-- `G(z)` is the identity for `n = 0`. -/
private lemma toeplitz_zero (z : ℂ) : toeplitz 0 z = 1 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [toeplitz]

/-- The tridiagonal matrix maps the vector `(z⁻ʲ)` to a multiple of the last basis vector. -/
private lemma toeplitzInv_mulVec {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≠ 1) (hz₀ : z ≠ 0) :
    toeplitzInv n z *ᵥ (fun j : Fin (n + 1) ↦ z⁻¹ ^ (j : ℕ)) =
      Pi.single (Fin.last n) (z⁻¹ ^ n) := by
  ext i
  have hi : (i : ℕ) ≤ n := i.is_le
  rw [← Matrix.vecMul_transpose, transpose_toeplitzInv]
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_mul_toeplitzInv (conj z) (z⁻¹ ^ ·), Pi.single_apply, Complex.conj_conj,
    RCLike.norm_conj]
  simp only [Fin.ext_iff, Fin.val_last]
  have hab : (‖z‖ : ℂ) ^ 2 = z * conj z := (Complex.mul_conj' z).symm
  have hc := norm_sq_sub_one_ne hz
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz₀
  rw [inv_mul_eq_iff_eq_mul₀ hc, dEntry, RCLike.norm_conj]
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

/-- The parametrization of the unit circle used in `poissonMeasure` is `circleMap 0 1`. -/
private lemma circleMap_zero_one (θ : ℝ) : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul]

/-- The modulus of a number in polar form. -/
private lemma norm_polar {r : ℝ} (hr₀ : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr₀]

/-- The series defining `poissonDensity` sums to Mathlib's Poisson kernel of the point
`r e^{iφ}`. -/
private lemma poissonDensity_eq_poissonKernel {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    poissonDensity r φ θ =
      poissonKernel 0 (r * Complex.exp (φ * Complex.I)) (circleMap 0 1 θ) := by
  set w : ℂ := r * Complex.exp (φ * Complex.I) with hw
  set z : ℂ := circleMap 0 1 θ with hz
  set q : ℂ := conj w * z with hq
  have hw1 : ‖w‖ < 1 := by rwa [hw, norm_polar hr₀]
  have hz1 : ‖z‖ = 1 := by rw [hz, circleMap_zero_one, Complex.norm_exp_ofReal_mul_I]
  have hqn : ‖q‖ < 1 := by rwa [hq, norm_mul, RCLike.norm_conj, hz1, mul_one]
  have hqc : ‖conj q‖ < 1 := by rwa [RCLike.norm_conj]
  have hqe : q = r * Complex.exp ((θ - φ) * Complex.I) := by
    rw [hq, hw, hz, circleMap_zero_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_assoc, ← Complex.exp_add]
    ring_nf
  have hcq : conj q = r * Complex.exp (-((θ - φ) * Complex.I)) := by
    rw [hqe, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_sub,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hsum : HasSum (fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ) *
      Complex.exp (k * (θ - φ) * Complex.I)) ((1 - q)⁻¹ + conj q * (1 - conj q)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · refine (hasSum_geometric_of_norm_lt_one hqn).congr_fun fun k ↦ ?_
      rw [hqe, mul_pow, ← Complex.exp_natCast_mul, Int.natAbs_natCast, Complex.ofReal_pow,
        Int.cast_natCast, mul_assoc]
    · refine ((hasSum_geometric_of_norm_lt_one hqc).mul_left (conj q)).congr_fun fun k ↦ ?_
      rw [← pow_succ', hcq, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow,
        show (-((k : ℤ) + 1)).natAbs = k + 1 by lia]
      push_cast
      ring_nf
  have h : 1 - conj q ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hqc
  have hval : (1 - q)⁻¹ + conj q * (1 - conj q)⁻¹ = (poissonKernel 0 w z : ℂ) := by
    have hcq' : w * conj z = conj q := by rw [hq, map_mul, Complex.conj_conj]
    rw [TauCeti.ofReal_poissonKernel_eq hz1 hw1, hcq', ← hq]
    field_simp
    ring
  rw [poissonDensity, hsum.tsum_eq, hval, Complex.ofReal_re]

/-- The closed form of the Poisson kernel of the disc. -/
theorem poissonDensity_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    poissonDensity r φ θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := by
  have hre : (circleMap 0 1 θ * conj (r * Complex.exp (φ * Complex.I))).re =
      r * Real.cos (θ - φ) := by
    rw [circleMap_zero_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_left_comm, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + φ * -Complex.I = ((θ - φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [poissonDensity_eq_poissonKernel hr₀ hr₁, poissonKernel_def]
  simp only [sub_zero]
  rw [Complex.sq_norm (_ - _), Complex.normSq_sub, hre, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_polar hr₀, circleMap_zero_one, Complex.norm_exp_ofReal_mul_I]
  ring

/-- The density of `poissonMeasure` is nonnegative. -/
private lemma poissonDensity_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    0 ≤ poissonDensity r φ θ := by
  rw [poissonDensity_eq_poissonKernel hr₀ hr₁]
  refine TauCeti.poissonKernel_nonneg ?_
  rw [sub_zero, sub_zero, norm_polar hr₀, circleMap_zero_one, Complex.norm_exp_ofReal_mul_I]
  exact hr₁.le

/-- The density of `poissonMeasure` is measurable. -/
private lemma measurable_poissonDensity {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    Measurable (poissonDensity r φ) := by
  rw [funext (poissonDensity_eq hr₀ hr₁ φ)]
  fun_prop

/-- The Poisson integral formula for `poissonMeasure`. -/
private lemma integral_poissonMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    ∫ z, f z ∂poissonMeasure r φ = f (r * Complex.exp (φ * Complex.I)) := by
  have hw : (r : ℂ) * Complex.exp (φ * Complex.I) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_polar hr₀]
  rw [← hf.diffContOnCl.circleAverage_poissonKernel_smul hw, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, poissonMeasure,
    integral_map (by fun_prop) hf.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_poissonDensity hr₀ hr₁ φ).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have h0 : 0 ≤ poissonDensity r φ θ / (2 * Real.pi) :=
    div_nonneg (poissonDensity_nonneg hr₀ hr₁ φ θ) Real.two_pi_pos.le
  simp only [ENNReal.toReal_ofReal h0, Pi.smul_apply']
  rw [smul_smul, inv_mul_eq_div, ← poissonDensity_eq_poissonKernel hr₀ hr₁, circleMap_zero_one]

/-- `poissonMeasure` has no atoms: the countable sets are null. -/
private lemma poissonMeasure_countable (r φ : ℝ) {s : Set ℂ} (hs : s.Countable) :
    poissonMeasure r φ s = 0 := by
  rw [poissonMeasure, Measure.map_apply (by fun_prop) hs.measurableSet]
  refine (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous ?_
  simpa only [preimage, circleMap_zero_one] using
    (hs.preimage_circleMap 0 one_ne_zero).measure_zero volume

/-- `poissonMeasure` is a probability measure on the unit circle. -/
theorem poissonMeasure_mem_probOn {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    poissonMeasure r φ ∈ probOn (sphere (0 : ℂ) 1) := by
  refine ⟨⟨?_⟩, ?_⟩
  · have h := integral_poissonMeasure hr₀ hr₁ φ (f := fun _ ↦ 1) (differentiable_const 1)
    rw [integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h
  · rw [poissonMeasure, Measure.map_apply (by fun_prop) isClosed_sphere.measurableSet.compl]
    refine measure_mono_null (fun θ hθ ↦ ?_) measure_empty
    exact (hθ (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ))).elim

/-- (12), for `j ≥ 0`. -/
theorem integral_pow_poissonMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) (j : ℕ) :
    ∫ z, z ^ j ∂poissonMeasure r φ = (r * Complex.exp (φ * Complex.I)) ^ j :=
  integral_poissonMeasure hr₀ hr₁ φ (differentiable_pow j)

/-- A measure on the unit circle has `conj z * z = 1` almost everywhere. -/
private lemma ae_conj_mul_self {ν : Measure ℂ} (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) :
    ∀ᵐ z ∂ν, conj z * z = 1 := by
  filter_upwards [mem_ae_iff.2 hν.2] with z hz
  rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_pow]

/-- The Gram matrix of the monomials for a measure on the circle with the moments `w^j`, `j ≤ n`. -/
theorem gram_pow_eq_toeplitz {n : ℕ} {ν : Measure ℂ} (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) {w : ℂ}
    (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = w ^ j) :
    gram (fun (i : Fin (n + 1)) (z : ℂ) ↦ z ^ (i : ℕ)) ν = toeplitz n w := by
  ext i j
  have := hν.1
  have hae := ae_conj_mul_self hν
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

/-- The point `1/conj z₀` lies in the open disc. -/
private lemma norm_inv_conj_lt_one (hz₀ : 1 < ‖z₀‖) : ‖(conj z₀)⁻¹‖ < 1 := by
  rw [norm_inv, RCLike.norm_conj]
  exact inv_lt_one_of_one_lt₀ hz₀

/-- A point outside the closed disc is not zero. -/
private lemma ne_zero_of_one_lt_norm (hz₀ : 1 < ‖z₀‖) : z₀ ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans hz₀)

/-- A probability measure on a set is one on every larger set. -/
private lemma probOn_mono {E : Type*} [MeasurableSpace E] {K L : Set E} (h : K ⊆ L) :
    probOn K ⊆ probOn L := fun _ hμ ↦
  ⟨hμ.1, measure_mono_null (compl_subset_compl.2 h) hμ.2⟩

/-- The polar form of `1/conj z₀`. -/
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

/-- The moments of the Poisson kernel of `1/conj z₀`. -/
private lemma poisson_moments (hz₀ : 1 < ‖z₀‖) (j : ℕ) :
    ∫ z, z ^ j ∂poissonMeasure ‖z₀‖⁻¹ z₀.arg = (conj z₀)⁻¹ ^ j := by
  rw [integral_pow_poissonMeasure (by positivity) (inv_lt_one_of_one_lt₀ hz₀),
    polar_inv_conj (ne_zero_of_one_lt_norm hz₀)]

/-- The Poisson kernels of radius `1/|z₀|` are probability measures on the circle. -/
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

/-- The bound `growth ≤ |z₀|ⁿ`, from the variance of the Poisson measure. -/
private lemma growth_le_pow (hz₀ : 1 < ‖z₀‖) :
    growth (polyFun ℂ n) (closedBall 0 1) z₀ ≤ ‖z₀‖ₑ ^ n := by
  have hμ := poisson_mem hz₀ z₀.arg
  have h := growth_sq_le_christoffel (polyFun ℂ n) (probOn_mono sphere_subset_closedBall hμ) z₀
  rw [christoffel_eq_of_moments hz₀ hμ fun j _ ↦ poisson_moments hz₀ j, mul_comm,
    pow_mul] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- The monomials of degree at most `n` belong to `polyFun ℂ n`. -/
private lemma pow_mem_polyFun {k : ℕ} (h : k ≤ n) : (fun z : ℂ ↦ z ^ k) ∈ polyFun ℂ n :=
  mem_polyFun_iff.2 ⟨Polynomial.X ^ k, (Polynomial.natDegree_X_pow_le k).trans h, by simp⟩

/-- The sup norm of `(z/z₀)ⁿ` on the disc is at most `|z₀|⁻ⁿ`. -/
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
  have hmem : (fun z ↦ (z / z₀) ^ n) ∈ polyFun ℂ n := by
    have h := (polyFun ℂ n).smul_mem (z₀⁻¹ ^ n) (pow_mem_polyFun le_rfl)
    simpa only [Pi.smul_def, smul_eq_mul, ← mul_pow, ← div_eq_inv_mul] using h
  refine ⟨hmem, ?_, fun q hq hq1 ↦ ?_⟩
  · simp [ne_zero_of_one_lt_norm hz₀]
  refine (supNorm_pow_div_le hz₀).trans (ENNReal.inv_le_iff_inv_le.1 ?_)
  refine le_trans ?_ (growth_le_pow hz₀)
  exact le_iSup₂_of_le q hq (le_iSup_of_le hq1 le_rfl)

/-- The maximal growth at `z₀` relative to the closed unit disc is `|z₀|ⁿ`. -/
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
    ⟨probOn_mono sphere_subset_closedBall hν, ?_⟩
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
    have h := sub_mem (pow_mem_polyFun (le_refl (m + 1)))
      ((polyFun ℂ (m + 1)).smul_mem z₀ (pow_mem_polyFun m.le_succ))
    convert h using 1
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 := hP.integral_conj_mul_eq_zero hV hK (probOn_mono sphere_subset_closedBall hν) hh
    (by simp)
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
    filter_upwards [ae_conj_mul_self hν] with z h1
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
  have hs0 := poissonMeasure_countable ‖z₀‖⁻¹ z₀.arg s.countable_toSet
  have := hμ.1
  rw [h] at hνs
  have h1 := measure_add_measure_compl (μ := poissonMeasure ‖z₀‖⁻¹ z₀.arg) s.measurableSet
  rw [hs0, hνs, add_zero, measure_univ] at h1
  exact zero_ne_one h1

end OptPred
