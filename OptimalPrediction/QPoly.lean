/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Interval

/-!
# Section 4: the polynomials `Q_n` and `R_n`

For a purely imaginary point `ai`: the extremal problem in degrees one and two, the polynomials
`Q_n` and `R_n` in terms of Chebyshev polynomials, the identity
`|Q_n(t)|² - (t² - 1) R_{n-1}(t)² = 1`, the zeros of `R_n` and the values at `ai`.
-/

public section

open MeasureTheory Set Polynomial
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {a : ℝ} {n : ℕ}

/-- `√(a² + 1)² = a² + 1`, as an identity of complex numbers. -/
lemma ofReal_sqrt_sq_add_one_sq (a : ℝ) : (√(a ^ 2 + 1) : ℂ) ^ 2 = (a : ℂ) ^ 2 + 1 := by
  exact_mod_cast Real.sq_sqrt (show 0 ≤ a ^ 2 + 1 by positivity)

/-! ### Degrees one and two -/

/-- The point `ai`, `a ≠ 0`, is not on the segment. -/
lemma mul_I_notMem_seg (ha : a ≠ 0) : (a * Complex.I : ℂ) ∉ seg := by
  rintro ⟨t, -, h⟩
  have := congrArg Complex.im h
  simp at this
  exact ha this.symm

/-- `|1 + ai| = √(a² + 1)`. -/
lemma norm_one_add_ofReal_mul_I (a : ℝ) : ‖(1 : ℂ) + a * Complex.I‖ = √(a ^ 2 + 1) := by
  rw [show (1 : ℂ) + a * Complex.I = ((1 : ℝ) : ℂ) + (a : ℝ) * Complex.I by simp,
    Complex.norm_add_mul_I]
  ring_nf

/-- `|1 - ai| = √(a² + 1)`. -/
lemma norm_one_sub_ofReal_mul_I (a : ℝ) : ‖(1 : ℂ) - a * Complex.I‖ = √(a ^ 2 + 1) := by
  rw [show (1 : ℂ) - a * Complex.I = 1 + ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_one_add_ofReal_mul_I, neg_sq]

/-- Section 4.1: the polynomial `signPoly` at `ai` for the two nodes `-1, 1`. -/
theorem signPoly_one (a : ℝ) :
    signPoly ![-1, 1] (a * Complex.I) =
      C ((√(a ^ 2 + 1) : ℂ)⁻¹) * (1 - C (Complex.I * a) * X) := by
  have n1 := norm_one_add_ofReal_mul_I a
  have n2 := norm_one_sub_ofReal_mul_I a
  have e0 : ell ![-1, 1] 0 = C (1 / 2) * (1 - X) := by
    have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp [ell, Lagrange.basis, this, Lagrange.basisDivisor]
    norm_num
    ring
  have e1 : ell ![-1, 1] 1 = C (1 / 2) * (1 + X) := by
    have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp [ell, Lagrange.basis, this, Lagrange.basisDivisor]
    norm_num
    ring
  have e2 : signPoly ![-1, 1] (a * Complex.I) =
      C (csgn ((ell ![-1, 1] 0).eval (a * Complex.I))) * ell ![-1, 1] 0 +
      C (csgn ((ell ![-1, 1] 1).eval (a * Complex.I))) * ell ![-1, 1] 1 := Fin.sum_univ_two _
  apply Polynomial.funext
  intro z
  have hs' : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  simp only [e2, e0, e1, csgn, eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X,
    norm_mul, n1, n2, map_mul, map_add, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal,
    h2, h3]
  push_cast
  field_simp
  ring

/-- `sign a * |a| = a`. -/
private lemma sign_mul_abs' (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- `sign a ^ 2 = 1` for `a ≠ 0`. -/
private lemma sign_sq' (ha : a ≠ 0) : Real.sign a ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]

/-- Section 4.2: the polynomial `signPoly` at `ai` for the three nodes `-1, 0, 1`. -/
theorem signPoly_two (ha : a ≠ 0) :
    signPoly ![-1, 0, 1] (a * Complex.I) = C ((Real.sign a : ℂ) * (√(a ^ 2 + 1) : ℂ)⁻¹) *
      (-C ((a : ℂ) + Real.sign a * √(a ^ 2 + 1)) * X ^ 2 - C Complex.I * X +
        C ((Real.sign a : ℂ) * √(a ^ 2 + 1))) := by
  have e0 : ell ![-1, 0, 1] 0 = C (1 / 2) * (X * (X - 1)) := by
    have : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [ell, Lagrange.basis, this, Finset.prod_pair (by decide)]
    apply Polynomial.funext
    intro z
    simp [Lagrange.basisDivisor]
    ring
  have e1 : ell ![-1, 0, 1] 1 = 1 - X ^ 2 := by
    have : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [ell, Lagrange.basis, this, Finset.prod_pair (by decide)]
    apply Polynomial.funext
    intro z
    simp [Lagrange.basisDivisor]
    ring
  have e2 : ell ![-1, 0, 1] 2 = C (1 / 2) * (X * (X + 1)) := by
    have : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [ell, Lagrange.basis, this, Finset.prod_pair (by decide)]
    apply Polynomial.funext
    intro z
    simp [Lagrange.basisDivisor]
    norm_num
    ring
  have es : signPoly ![-1, 0, 1] (a * Complex.I) =
      C (csgn ((ell ![-1, 0, 1] 0).eval (a * Complex.I))) * ell ![-1, 0, 1] 0 +
      C (csgn ((ell ![-1, 0, 1] 1).eval (a * Complex.I))) * ell ![-1, 0, 1] 1 +
      C (csgn ((ell ![-1, 0, 1] 2).eval (a * Complex.I))) * ell ![-1, 0, 1] 2 :=
    Fin.sum_univ_three _
  have hs' : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hb : ((|a| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 ha).ne'
  have hσ : ((Real.sign a : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq' ha
  have hab : (a : ℂ) = (Real.sign a : ℂ) * ((|a| : ℝ) : ℂ) := by
    exact_mod_cast (sign_mul_abs' a).symm
  have h2 : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hI : ‖(a : ℂ) * Complex.I‖ = |a| := by simp
  have n1 : ‖(a : ℂ) * Complex.I - 1‖ = √(a ^ 2 + 1) := by
    rw [norm_sub_rev, norm_one_sub_ofReal_mul_I]
  have n2 : ‖(a : ℂ) * Complex.I + 1‖ = √(a ^ 2 + 1) := by rw [add_comm, norm_one_add_ofReal_mul_I]
  have c0 : csgn ((ell ![-1, 0, 1] 0).eval (a * Complex.I)) =
      (Real.sign a : ℂ) * Complex.I * (a * Complex.I + 1) / √(a ^ 2 + 1) := by
    simp only [e0, csgn, eval_mul, eval_C, eval_sub, eval_one, eval_X, norm_mul, h3, hI, n1,
      map_mul, map_sub, map_one, h2, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp
    linear_combination ((a : ℂ) * Complex.I + 1) * hab
  have c1 : csgn ((ell ![-1, 0, 1] 1).eval (a * Complex.I)) = 1 := by
    have : (ell ![-1, 0, 1] 1).eval (a * Complex.I) = ((a ^ 2 + 1 : ℝ) : ℂ) := by
      rw [e1]
      simp [mul_pow, add_comm]
    have h0 : (0 : ℝ) < a ^ 2 + 1 := by positivity
    rw [this, csgn, Complex.conj_ofReal, Complex.norm_of_nonneg h0.le, div_self]
    exact_mod_cast h0.ne'
  have c2 : csgn ((ell ![-1, 0, 1] 2).eval (a * Complex.I)) =
      -((Real.sign a : ℂ) * Complex.I * (1 - a * Complex.I)) / √(a ^ 2 + 1) := by
    simp only [e2, csgn, eval_mul, eval_C, eval_add, eval_one, eval_X, norm_mul, h3, hI, n2,
      map_mul, map_add, map_one, h2, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp
    linear_combination ((a : ℂ) * Complex.I - 1) * hab
  apply Polynomial.funext
  intro z
  rw [es, c0, c1, c2, e0, e1, e2]
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow, eval_neg]
  field_simp
  linear_combination (2 * (√(a ^ 2 + 1) : ℂ) * z ^ 2 - 2 * √(a ^ 2 + 1)) * hσ +
    (2 * (a : ℂ) * z ^ 2 * (Real.sign a : ℂ)) * Complex.I_sq

/-- **Lemma 4.1**: the squared modulus of the polynomial of degree two on the real line. -/
theorem norm_sq_signPoly_two (ha : a ≠ 0) (t : ℝ) :
    ‖(signPoly ![-1, 0, 1] (a * Complex.I)).eval (t : ℂ)‖ ^ 2 =
      1 + (|a| + √(a ^ 2 + 1)) ^ 2 / (a ^ 2 + 1) * (t ^ 2 * (t ^ 2 - 1)) := by
  have hσ := sign_sq' ha
  have hb : |a| ^ 2 = a ^ 2 := sq_abs a
  have hab := sign_mul_abs' a
  have hsq : √(a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have key : (signPoly ![-1, 0, 1] (a * Complex.I)).eval (t : ℂ) =
      (Real.sign a / √(a ^ 2 + 1) : ℝ) *
        (((-(a + Real.sign a * √(a ^ 2 + 1)) * t ^ 2 + Real.sign a * √(a ^ 2 + 1) : ℝ) : ℂ) +
          ((-t : ℝ) : ℂ) * Complex.I) := by
    rw [signPoly_two ha]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow, eval_neg]
    push_cast
    ring
  rw [key, norm_mul, mul_pow, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity),
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hσ, hsq]
  have : (-(a + Real.sign a * √(a ^ 2 + 1)) * t ^ 2 + Real.sign a * √(a ^ 2 + 1)) ^ 2 =
      ((|a| + √(a ^ 2 + 1)) * t ^ 2 - √(a ^ 2 + 1)) ^ 2 := by
    have : -(a + Real.sign a * √(a ^ 2 + 1)) * t ^ 2 + Real.sign a * √(a ^ 2 + 1) =
        -Real.sign a * ((|a| + √(a ^ 2 + 1)) * t ^ 2 - √(a ^ 2 + 1)) := by
      linear_combination t ^ 2 * hab
    rw [this, mul_pow, neg_sq, hσ, one_mul]
  rw [this]
  field_simp
  linear_combination (1 - t ^ 2) * hsq + t ^ 2 * hb

/-- Section 4.2: in degree two the support of the optimal measure is `-1, 0, 1`. -/
theorem isOptimalMeasure_two (ha : a ≠ 0) :
    IsOptimalMeasure (polyFun ℂ 2) seg (a * Complex.I)
      (nodeMeasure ![-1, 0, 1] (optWeight ![-1, 0, 1] (a * Complex.I))) := by
  have hz := mul_I_notMem_seg ha
  rw [isOptimalMeasure_nodeMeasure_iff _ _ hz]
  · intro t ht
    have h := norm_sq_signPoly_two ha t
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h3 : (|a| + √(a ^ 2 + 1)) ^ 2 / (a ^ 2 + 1) * (t ^ 2 * (t ^ 2 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h
  · intro i
    fin_cases i <;> simp

/-! ### The polynomials `Q_n` and `R_n` -/

/-- **Lemma 4.3**: `Q_n` in terms of the Chebyshev polynomials `T_{n-1}` and `U_{n-2}`. -/
theorem QPoly_eq (a : ℝ) (hn : 1 ≤ n) :
    QPoly a n = C ((√(a ^ 2 + 1) : ℂ)⁻¹) * (-(C (a : ℂ) * X + C Complex.I) *
      Chebyshev.T ℂ (n - 1) + C (√(a ^ 2 + 1) : ℂ) * (1 - X ^ 2) * Chebyshev.U ℂ (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have e : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) - 1 = k ∧ ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by
    intro k; push_cast; constructor <;> ring
  rw [(e m).1, (e m).2]
  induction m using Nat.twoStepInduction with
  | zero => simp [QPoly]; ring
  | one =>
    simp only [QPoly, Nat.cast_one, Chebyshev.T_one, sub_self, Chebyshev.U_zero,
      C_add]
    ring
  | more k ih1 ih2 =>
    have hT := Chebyshev.T_add_two ℂ (k : ℤ)
    have hU := Chebyshev.U_add_two ℂ ((k : ℤ) - 1)
    rw [show ((k : ℤ) - 1 + 2) = k + 1 by ring, show ((k : ℤ) - 1 + 1) = k by ring] at hU
    rw [show k + 2 + 1 = k + 3 by omega, QPoly, show k + 2 = k + 1 + 1 by omega, ih2, ih1]
    rw [show (((k + 1 + 1 : ℕ)) : ℤ) = k + 2 by push_cast; ring,
      show (k : ℤ) + 2 - 1 = k + 1 by ring, show (((k + 1 : ℕ)) : ℤ) = k + 1 by push_cast; ring,
      show (k : ℤ) + 1 - 1 = k by ring, hT, hU]
    ring

/-- **Lemma 4.4**: `R_n` in terms of the Chebyshev polynomials `U_{n-1}` and `T_n`. -/
theorem RPoly_eq (a : ℝ) (n : ℕ) :
    RPoly a n = C ((√(a ^ 2 + 1))⁻¹) * (C (√(a ^ 2 + 1)) * X * Chebyshev.U ℝ (n - 1) +
      C a * Chebyshev.T ℝ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [RPoly, div_eq_inv_mul]
  | one =>
    simp only [RPoly, Nat.cast_one, Chebyshev.T_one, sub_self, Chebyshev.U_zero, div_eq_inv_mul,
      C_mul, C_add]
    ring
  | more k ih1 ih2 =>
    have hT := Chebyshev.T_add_two ℝ (k : ℤ)
    have hU := Chebyshev.U_add_two ℝ ((k : ℤ) - 1)
    rw [show ((k : ℤ) - 1 + 2) = k + 1 by ring, show ((k : ℤ) - 1 + 1) = k by ring] at hU
    rw [RPoly, ih2, ih1]
    rw [show (((k + 2 : ℕ)) : ℤ) = k + 2 by push_cast; ring,
      show (k : ℤ) + 2 - 1 = k + 1 by ring, show (((k + 1 : ℕ)) : ℤ) = k + 1 by push_cast; ring,
      show (k : ℤ) + 1 - 1 = k by ring, hT, hU]
    ring

/-- (17), the Pell identity of the Chebyshev polynomials. -/
theorem chebyshev_pell {R : Type*} [CommRing R] (n : ℤ) :
    Chebyshev.T R n ^ 2 - (X ^ 2 - 1) * Chebyshev.U R (n - 1) ^ 2 = 1 := by
  have key : ∀ n : ℤ, Chebyshev.U R (n + 1) ^ 2 -
      2 * X * Chebyshev.U R (n + 1) * Chebyshev.U R n + Chebyshev.U R n ^ 2 = 1 := by
    intro n
    have h := congrArg (fun p : R[X] ↦ p.comp (2 * X)) (Chebyshev.S_sq_add_S_sq R n)
    simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp,
      Chebyshev.S_comp_two_mul_X] at h
    linear_combination h
  have h := key (n - 1)
  rw [show n - 1 + 1 = n by ring] at h
  rw [Chebyshev.T_eq_U_sub_X_mul_U]
  linear_combination h

/-- The value of `Q_n` at a real point, through real Chebyshev polynomials. -/
lemma eval_QPoly_ofReal (a : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    (QPoly a n).eval (t : ℂ) = (√(a ^ 2 + 1) : ℂ)⁻¹ *
      (-((a : ℂ) * t + Complex.I) * (((Chebyshev.T ℝ (n - 1)).eval t : ℝ) : ℂ) +
        √(a ^ 2 + 1) * (1 - (t : ℂ) ^ 2) * (((Chebyshev.U ℝ (n - 2)).eval t : ℝ) : ℂ)) := by
  have hT := Chebyshev.algebraMap_eval_T (R' := ℂ) t (n - 1)
  have hU := Chebyshev.algebraMap_eval_U (R' := ℂ) t (n - 2)
  simp only [Complex.coe_algebraMap] at hT hU
  rw [QPoly_eq a hn, hT, hU]
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_neg, eval_sub, eval_pow, eval_one]

/-- The value of `R_n` through the Chebyshev polynomials. -/
lemma eval_RPoly (a : ℝ) (n : ℕ) (t : ℝ) :
    (RPoly a n).eval t = (√(a ^ 2 + 1))⁻¹ *
      (√(a ^ 2 + 1) * t * (Chebyshev.U ℝ (n - 1)).eval t + a * (Chebyshev.T ℝ n).eval t) := by
  rw [RPoly_eq a n]
  simp only [eval_mul, eval_C, eval_add, eval_X]

/-- **Proposition 4.5**: `|Q_n(t)|² - (t² - 1) R_{n-1}(t)² = 1` for real `t`. -/
theorem norm_sq_QPoly_sub (a : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(QPoly a n).eval (t : ℂ)‖ ^ 2 - (t ^ 2 - 1) * (RPoly a (n - 1)).eval t ^ 2 = 1 := by
  set T := (Chebyshev.T ℝ (n - 1)).eval t with hT
  set U := (Chebyshev.U ℝ (n - 2)).eval t with hU
  have hs : √(a ^ 2 + 1) ≠ 0 := by positivity
  have hsq : √(a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have e : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have e' : (n : ℤ) - 1 - 1 = n - 2 := by ring
  have P := congrArg (Polynomial.eval t) (chebyshev_pell (R := ℝ) ((n : ℤ) - 1))
  simp only [e', eval_sub, eval_mul, eval_pow, eval_X, eval_one, ← hT, ← hU] at P
  have hR : (RPoly a (n - 1)).eval t = (√(a ^ 2 + 1))⁻¹ * (√(a ^ 2 + 1) * t * U + a * T) := by
    rw [eval_RPoly, e, e']
  have hQ : (QPoly a n).eval (t : ℂ) = ((√(a ^ 2 + 1))⁻¹ : ℝ) *
      (((-(a * t * T) + √(a ^ 2 + 1) * (1 - t ^ 2) * U : ℝ) : ℂ) +
        ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [eval_QPoly_ofReal a hn, ← hT, ← hU]
    push_cast
    ring
  rw [hQ, hR, norm_mul, mul_pow, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  linear_combination √(a ^ 2 + 1) ^ 2 * P - T ^ 2 * hsq

/-- **Corollary 4.6**: `|Q_n| ≤ 1` on `[-1, 1]`. -/
theorem norm_QPoly_le_one (a : ℝ) (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(QPoly a n).eval (t : ℂ)‖ ≤ 1 := by
  have h := norm_sq_QPoly_sub a hn t
  have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h3 : (t ^ 2 - 1) * (RPoly a (n - 1)).eval t ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

/-- **Corollary 4.6**: `|Q_n(t)| = 1` exactly at `±1` and at the zeros of `R_{n-1}`. -/
theorem norm_QPoly_eq_one_iff (a : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(QPoly a n).eval (t : ℂ)‖ = 1 ↔ t = -1 ∨ t = 1 ∨ (RPoly a (n - 1)).eval t = 0 := by
  have h := norm_sq_QPoly_sub a hn t
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    show ‖(QPoly a n).eval (t : ℂ)‖ ^ 2 = 1 ↔ (t ^ 2 - 1) * (RPoly a (n - 1)).eval t ^ 2 = 0 by
      constructor <;> intro h' <;> linarith,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]
  tauto

/-- The degree bound preserved by the three term recursion `2Xp - q`. -/
private lemma natDegree_two_X_mul_sub_le {R : Type*} [CommRing R] {p q : R[X]} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) (hq : q.natDegree ≤ m) : (2 * X * p - q).natDegree ≤ m + 2 := by
  have h2 : (2 * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simpa using natDegree_X_le)
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
  exact natDegree_mul_le.trans (by omega)

/-- `R_n` has degree at most `n`. -/
lemma natDegree_RPoly_le (a : ℝ) (n : ℕ) : (RPoly a n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [RPoly]
  | one =>
    rw [RPoly]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  | more k ih1 ih2 =>
    rw [RPoly]
    exact natDegree_two_X_mul_sub_le ih2 ih1

/-- `Q_n` has degree at most `n`. -/
lemma natDegree_QPoly_le (a : ℝ) (n : ℕ) : (QPoly a n).natDegree ≤ n := by
  have h : ∀ m, (QPoly a (m + 1)).natDegree ≤ m + 1 := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
      simp only [QPoly, zero_add]
      compute_degree
    | one =>
      simp only [QPoly, Nat.reduceAdd]
      compute_degree
    | more k ih1 ih2 =>
      rw [show k + 2 + 1 = k + 3 by omega, QPoly]
      exact natDegree_two_X_mul_sub_le ih2 ih1
  cases n with
  | zero => simp [QPoly]
  | succ m => exact h m

/-- The sign of `R_n` at the point `cos(kπ/n)` is `(-1)^k`, for `a > 0`. -/
lemma neg_one_pow_mul_eval_RPoly_cos_pos (ha : 0 < a) (hn : 1 ≤ n) {k : ℕ}
    (hk : k ≤ n) : 0 < (-1) ^ k * (RPoly a n).eval (Real.cos (k * Real.pi / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (√(a ^ 2 + 1))⁻¹ * (√(a ^ 2 + 1) * n + a) := by positivity
  have e : (n : ℤ) - 1 + 1 = n := by ring
  rw [eval_RPoly]
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [Chebyshev.U_eval_one, Chebyshev.T_eval_one] using hpos
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have h1 : (k : ℝ) * Real.pi / k = Real.pi := by field_simp
    have h2 : ((k : ℤ).negOnePow : ℝ) = (-1) ^ k := by
      rw [Int.cast_negOnePow_natCast]
    have h3 : (((k : ℤ) - 1).negOnePow : ℝ) = -(-1) ^ k := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]
      push_cast
      rw [h2]
      ring
    have h4 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [h1, Real.cos_pi, Chebyshev.U_eval_neg_one, Chebyshev.T_eval_neg_one, h2, h3]
    refine lt_of_lt_of_eq hpos ?_
    push_cast
    linear_combination -(√(a ^ 2 + 1))⁻¹ * (√(a ^ 2 + 1) * k + a) * h4
  · set θ := (k : ℝ) * Real.pi / n with hθ
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hθ0 : 0 < θ := by positivity
    have hθπ : θ < Real.pi := by
      rw [hθ, div_lt_iff₀ hn', mul_comm]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hkn) Real.pi_pos
    have hnθ : (n : ℝ) * θ = k * Real.pi := by rw [hθ]; field_simp
    have hU : (Chebyshev.U ℝ (n - 1)).eval (Real.cos θ) = 0 := by
      have := Chebyshev.U_real_cos θ (n - 1)
      rw [show (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = n by push_cast; ring, hnθ, Real.sin_nat_mul_pi]
        at this
      exact (mul_eq_zero.1 this).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
    have hT : (Chebyshev.T ℝ n).eval (Real.cos θ) = (-1) ^ k := by
      rw [Chebyshev.T_real_cos, Int.cast_natCast, hnθ, Real.cos_nat_mul_pi]
    have h4 : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [hU, hT]
    have : (0 : ℝ) < (√(a ^ 2 + 1))⁻¹ * a := by positivity
    refine lt_of_lt_of_eq this ?_
    linear_combination -(√(a ^ 2 + 1))⁻¹ * a * h4

/-- `R_n(1) > 0` for `a > 0`. -/
lemma eval_one_RPoly_pos (ha : 0 < a) (n : ℕ) : 0 < (RPoly a n).eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [RPoly, eval_C]
    positivity
  · simpa using neg_one_pow_mul_eval_RPoly_cos_pos ha hn (Nat.zero_le n)

/-- `R_n` is not the zero polynomial for `a > 0`. -/
lemma RPoly_ne_zero (ha : 0 < a) (n : ℕ) : RPoly a n ≠ 0 := fun h ↦ by
  simpa [h] using eval_one_RPoly_pos ha n

/-- **Lemma 4.7**: the zeros of `R_n` are `n` points that interlace the points `cos(kπ/n)`. -/
theorem exists_zeros_RPoly (ha : 0 < a) (n : ℕ) :
    ∃ y : Fin n → ℝ, (∀ k : Fin n, y k ∈ Ioo (Real.cos ((k + 1) * Real.pi / n))
        (Real.cos (k * Real.pi / n))) ∧ StrictAnti y ∧
      (RPoly a n).roots = Finset.univ.val.map y := by
  have key : ∀ k : Fin n, ∃ y ∈ Ioo (Real.cos ((k + 1) * Real.pi / n))
      (Real.cos (k * Real.pi / n)), (RPoly a n).eval y = 0 := by
    intro k
    have hn : 1 ≤ n := by have := k.isLt; omega
    have h1 := neg_one_pow_mul_eval_RPoly_cos_pos ha hn k.isLt.le
    have h2 := neg_one_pow_mul_eval_RPoly_cos_pos ha hn (Nat.succ_le_of_lt k.isLt)
    rw [pow_succ, Nat.cast_succ] at h2
    have hle : Real.cos ((k + 1) * Real.pi / n) ≤ Real.cos (k * Real.pi / n) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right hk Real.pi_pos.le
      · gcongr
        linarith
    have hc : ContinuousOn (fun t ↦ (-1) ^ (k : ℕ) * (RPoly a n).eval t)
        (Icc (Real.cos ((k + 1) * Real.pi / n)) (Real.cos (k * Real.pi / n))) :=
      (continuous_const.mul (RPoly a n).continuous).continuousOn
    obtain ⟨y, hy, h0⟩ := intermediate_value_Ioo hle hc
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith, h1⟩)
    exact ⟨y, hy, (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose y hy h0 using key
  have hanti : StrictAnti y := by
    intro k l hkl
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
    have hk : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hkl
    have hl : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast l.isLt.le
    refine (hy l).2.trans_le (le_trans ?_ (hy k).1.le)
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
    rw [div_le_iff₀ hn, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right hl Real.pi_pos.le
  refine ⟨y, hy, hanti, ?_⟩
  symm
  refine Multiset.eq_of_le_of_card_le ?_ ?_
  · refine (Multiset.le_iff_subset (Finset.univ.nodup.map hanti.injective)).2 fun t ht ↦ ?_
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 ht
    exact (mem_roots (RPoly_ne_zero ha n)).2 (h0 k)
  · rw [Multiset.card_map]
    exact ((card_roots' _).trans (natDegree_RPoly_le a n)).trans (by simp)

/-! ### Values at `ai` -/

/-- The value of `T_n` at `ai`, through the roots `a ± √(a² + 1)` of `X² - 2aX - 1`. -/
theorem eval_T_mul_I (a : ℝ) (n : ℕ) :
    (Chebyshev.T ℂ n).eval (a * Complex.I) = Complex.I ^ n / 2 *
      ((a + √(a ^ 2 + 1)) ^ n + (a - √(a ^ 2 + 1)) ^ n) := by
  have hs := ofReal_sqrt_sq_add_one_sq a
  have hα : ((a : ℂ) + √(a ^ 2 + 1)) ^ 2 = 2 * a * (a + √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  have hβ : ((a : ℂ) - √(a ^ 2 + 1)) ^ 2 = 2 * a * (a - √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  have h2 : ((a : ℂ) + √(a ^ 2 + 1)) + (a - √(a ^ 2 + 1)) = 2 * a := by ring
  generalize (a : ℂ) + √(a ^ 2 + 1) = α at hα h2 ⊢
  generalize (a : ℂ) - √(a ^ 2 + 1) = β at hβ h2 ⊢
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
    linear_combination -(Complex.I / 2) * h2
  | more k ih1 ih2 =>
    rw [Nat.cast_add, Nat.cast_two, Chebyshev.T_add_two]
    rw [Nat.cast_add, Nat.cast_one] at ih2
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    simp only [pow_add, pow_one]
    linear_combination -(Complex.I ^ k / 2 * Complex.I ^ 2 * α ^ k) * hα -
      (Complex.I ^ k / 2 * Complex.I ^ 2 * β ^ k) * hβ -
      (Complex.I ^ k / 2 * (α ^ k + β ^ k)) * Complex.I_sq

/-- The value of `U_n` at `ai`. -/
theorem eval_U_mul_I (a : ℝ) (n : ℕ) :
    (Chebyshev.U ℂ n).eval (a * Complex.I) = Complex.I ^ n / (2 * √(a ^ 2 + 1)) *
      ((a + √(a ^ 2 + 1)) ^ (n + 1) - (a - √(a ^ 2 + 1)) ^ (n + 1)) := by
  have hs := ofReal_sqrt_sq_add_one_sq a
  have hs' : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hα : ((a : ℂ) + √(a ^ 2 + 1)) ^ 2 = 2 * a * (a + √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  have hβ : ((a : ℂ) - √(a ^ 2 + 1)) ^ 2 = 2 * a * (a - √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [CharP.cast_eq_zero, Chebyshev.U_zero, eval_one, pow_zero, zero_add, pow_one]
    field_simp
    ring
  | one =>
    simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, pow_one]
    field_simp
    ring
  | more k ih1 ih2 =>
    rw [Nat.cast_add, Nat.cast_two, Chebyshev.U_add_two]
    rw [Nat.cast_add, Nat.cast_one] at ih2
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    generalize (a : ℂ) + √(a ^ 2 + 1) = α at hα ⊢
    generalize (a : ℂ) - √(a ^ 2 + 1) = β at hβ ⊢
    simp only [pow_add, pow_one]
    field_simp
    linear_combination -(Complex.I ^ 2 * α ^ k * α) * hα +
      (Complex.I ^ 2 * β ^ k * β) * hβ - (α ^ k * α - β ^ k * β) * Complex.I_sq

/-- The value of `R_n` at `ai`. -/
theorem eval_RPoly_mul_I (a : ℝ) (n : ℕ) :
    ((RPoly a n).map (algebraMap ℝ ℂ)).eval (a * Complex.I) =
      Complex.I ^ n * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ n := by
  have hs := ofReal_sqrt_sq_add_one_sq a
  have hs' : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hα : ((a : ℂ) + √(a ^ 2 + 1)) ^ 2 = 2 * a * (a + √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  induction n using Nat.twoStepInduction with
  | zero => simp [RPoly]
  | one =>
    simp only [RPoly, Polynomial.map_mul, map_C, map_X, eval_mul, eval_C, eval_X, pow_one,
      Complex.coe_algebraMap]
    push_cast
    field_simp
  | more k ih1 ih2 =>
    simp only [RPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
      eval_sub, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    generalize (a : ℂ) + √(a ^ 2 + 1) = α at hα ⊢
    simp only [pow_add, pow_one]
    linear_combination -(Complex.I ^ k * (a / √(a ^ 2 + 1)) * α ^ k * Complex.I ^ 2) * hα -
      (Complex.I ^ k * (a / √(a ^ 2 + 1)) * α ^ k) * Complex.I_sq

/-- p. 452: the value of `Q_n` at `ai`. -/
theorem eval_QPoly_mul_I (a : ℝ) (hn : 1 ≤ n) :
    (QPoly a n).eval (a * Complex.I) =
      -Complex.I ^ n * √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ (n - 1) := by
  have hs := ofReal_sqrt_sq_add_one_sq a
  have hs' : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hα : ((a : ℂ) + √(a ^ 2 + 1)) ^ 2 = 2 * a * (a + √(a ^ 2 + 1)) + 1 := by
    linear_combination hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [QPoly, zero_add, eval_mul, eval_neg, eval_C, eval_add, eval_X, pow_one, pow_zero,
      mul_one]
    field_simp
    linear_combination hs
  | one =>
    simp only [QPoly, Nat.reduceAdd, eval_mul, eval_neg, eval_C, eval_add, eval_sub, eval_X,
      eval_pow, pow_one]
    field_simp
    linear_combination ((a : ℂ) + √(a ^ 2 + 1)) * Complex.I ^ 2 * hs +
      (√(a ^ 2 + 1) : ℂ) * Complex.I_sq
  | more k ih1 ih2 =>
    rw [show k + 2 + 1 = k + 3 by omega, QPoly, show k + 2 = k + 1 + 1 by omega]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    generalize (a : ℂ) + √(a ^ 2 + 1) = α at hα ⊢
    simp only [pow_add, pow_one]
    linear_combination (Complex.I ^ k * Complex.I * √(a ^ 2 + 1) * α ^ k * Complex.I ^ 2) * hα +
      (Complex.I ^ k * Complex.I * √(a ^ 2 + 1) * α ^ k) * Complex.I_sq

end OptPred
