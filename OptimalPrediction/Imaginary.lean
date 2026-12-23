/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Interval

/-!
# Section 4: a purely imaginary point external to `[-1, 1]`

For `z₀ = ai` the polynomial of extremal growth is `Q_n`, up to a factor of modulus `1`, and the
support of the optimal measure is `±1` and the zeros of `R_{n-1}`.
-/

public section

open MeasureTheory Set Polynomial
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {a : ℝ} {n : ℕ}

/-! ### Degrees one and two -/

/-- Section 4.1 -/
theorem signPoly_one (a : ℝ) :
    signPoly ![-1, 1] (a * Complex.I) =
      C ((√(a ^ 2 + 1) : ℂ)⁻¹) * (1 - C (Complex.I * a) * X) := sorry

/-- Section 4.2 -/
theorem signPoly_two (ha : a ≠ 0) :
    signPoly ![-1, 0, 1] (a * Complex.I) = C ((Real.sign a : ℂ) * (√(a ^ 2 + 1) : ℂ)⁻¹) *
      (-C ((a : ℂ) + Real.sign a * √(a ^ 2 + 1)) * X ^ 2 - C Complex.I * X +
        C ((Real.sign a : ℂ) * √(a ^ 2 + 1))) := sorry

/-- **Lemma 4.1** -/
theorem norm_sq_signPoly_two (ha : a ≠ 0) (t : ℝ) :
    ‖(signPoly ![-1, 0, 1] (a * Complex.I)).eval (t : ℂ)‖ ^ 2 =
      1 + (|a| + √(a ^ 2 + 1)) ^ 2 / (a ^ 2 + 1) * (t ^ 2 * (t ^ 2 - 1)) := sorry

/-- Section 4.2: in degree two the support of the optimal measure is `-1, 0, 1`. -/
theorem isOptimalMeasure_two (ha : a ≠ 0) :
    IsOptimalMeasure (polyFun ℂ 2) seg (a * Complex.I)
      (nodeMeasure ![-1, 0, 1] (optWeight ![-1, 0, 1] (a * Complex.I))) := sorry

/-! ### The polynomials `Q_n` and `R_n` -/

/-- **Lemma 4.3** -/
theorem QPoly_eq (a : ℝ) (hn : 1 ≤ n) :
    QPoly a n = C ((√(a ^ 2 + 1) : ℂ)⁻¹) * (-(C (a : ℂ) * X + C Complex.I) *
      Chebyshev.T ℂ (n - 1) + C (√(a ^ 2 + 1) : ℂ) * (1 - X ^ 2) * Chebyshev.U ℂ (n - 2)) := sorry

/-- **Lemma 4.4** -/
theorem RPoly_eq (a : ℝ) (n : ℕ) :
    RPoly a n = C ((√(a ^ 2 + 1))⁻¹) * (C (√(a ^ 2 + 1)) * X * Chebyshev.U ℝ (n - 1) +
      C a * Chebyshev.T ℝ n) := sorry

/-- (17), the Pell identity of the Chebyshev polynomials. -/
theorem chebyshev_pell {R : Type*} [CommRing R] (n : ℤ) :
    Chebyshev.T R n ^ 2 - (X ^ 2 - 1) * Chebyshev.U R (n - 1) ^ 2 = 1 := sorry

/-- **Proposition 4.5** -/
theorem norm_sq_QPoly_sub (a : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(QPoly a n).eval (t : ℂ)‖ ^ 2 - (t ^ 2 - 1) * (RPoly a (n - 1)).eval t ^ 2 = 1 := sorry

/-- **Corollary 4.6** -/
theorem norm_QPoly_le_one (a : ℝ) (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(QPoly a n).eval (t : ℂ)‖ ≤ 1 := sorry

/-- **Corollary 4.6** -/
theorem norm_QPoly_eq_one_iff (a : ℝ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(QPoly a n).eval (t : ℂ)‖ = 1 ↔ t = -1 ∨ t = 1 ∨ (RPoly a (n - 1)).eval t = 0 := sorry

/-- **Lemma 4.7**: the zeros of `R_n` are `n` points that interlace the points `cos(kπ/n)`. -/
theorem exists_zeros_RPoly (ha : 0 < a) (n : ℕ) :
    ∃ y : Fin n → ℝ, (∀ k : Fin n, y k ∈ Ioo (Real.cos ((k + 1) * Real.pi / n))
        (Real.cos (k * Real.pi / n))) ∧ StrictAnti y ∧
      (RPoly a n).roots = Finset.univ.val.map y := sorry

/-! ### Values at `ai` -/

theorem eval_T_mul_I (a : ℝ) (n : ℕ) :
    (Chebyshev.T ℂ n).eval (a * Complex.I) = Complex.I ^ n / 2 *
      ((a + √(a ^ 2 + 1)) ^ n + (a - √(a ^ 2 + 1)) ^ n) := sorry

theorem eval_U_mul_I (a : ℝ) (n : ℕ) :
    (Chebyshev.U ℂ n).eval (a * Complex.I) = Complex.I ^ n / (2 * √(a ^ 2 + 1)) *
      ((a + √(a ^ 2 + 1)) ^ (n + 1) - (a - √(a ^ 2 + 1)) ^ (n + 1)) := sorry

theorem eval_RPoly_mul_I (a : ℝ) (n : ℕ) :
    ((RPoly a n).map (algebraMap ℝ ℂ)).eval (a * Complex.I) =
      Complex.I ^ n * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ n := sorry

/-- p. 452 -/
theorem eval_QPoly_mul_I (a : ℝ) (hn : 1 ≤ n) :
    (QPoly a n).eval (a * Complex.I) =
      -Complex.I ^ n * √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ (n - 1) := sorry

/-! ### The extremal polynomial and the optimal measure -/

/-- The points `x` are `±1` and the zeros of `R_{n-1}`. -/
@[expose] def IsRNodes (a : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  IsNodes x ∧ ∀ k, k ≠ 0 → k ≠ Fin.last n → (RPoly a (n - 1)).eval (x k) = 0

theorem existsUnique_isRNodes (ha : 0 < a) (hn : 1 ≤ n) :
    ∃! x : Fin (n + 1) → ℝ, IsRNodes a x := sorry

variable {x : Fin (n + 1) → ℝ}

/-- p. 444: for `n ≥ 3` the support of the optimal measure depends on the point `ai`. -/
theorem IsRNodes.eq_of_isRNodes {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ n)
    (hx : IsRNodes a x) (hx' : IsRNodes b x) : a = b := sorry

/-- p. 451: the signs of `R'_{n-1}` at its zeros. -/
theorem IsRNodes.sign_derivative (ha : 0 < a) (hx : IsRNodes a x) {k : Fin (n + 1)} (hk : k ≠ 0)
    (hk' : k ≠ Fin.last n) : 0 < (-1) ^ (n - 1 - (k : ℕ)) *
      (derivative (RPoly a (n - 1))).eval (x k) := sorry

/-- p. 451: the signs of `U_{n-2}` at the zeros of `R_{n-1}`. -/
theorem IsRNodes.sign_U (ha : 0 < a) (hx : IsRNodes a x) {k : Fin (n + 1)} (hk : k ≠ 0)
    (hk' : k ≠ Fin.last n) : 0 < (-1) ^ (n - 1 - (k : ℕ)) *
      (Chebyshev.U ℝ (n - 2)).eval (x k) := sorry

/-- Proof of Proposition 4.8: the values of `Q_n` at the points of the support. -/
theorem IsRNodes.eval_QPoly (ha : 0 < a) (hn : 1 ≤ n) (hx : IsRNodes a x) (k : Fin (n + 1)) :
    (QPoly a n).eval (x k : ℂ) = -Complex.I ^ n * csgn ((ell x k).eval (a * Complex.I)) := sorry

/-- **Proposition 4.8**: `Q_n = -iⁿ P_n` for the polynomial `P_n` of Lemma 3.3. -/
theorem IsRNodes.QPoly_eq (ha : 0 < a) (hn : 1 ≤ n) (hx : IsRNodes a x) :
    QPoly a n = C (-Complex.I ^ n) * signPoly x (a * Complex.I) := sorry

/-- The optimal prediction measure for `ai` is the measure on `±1` and the zeros of `R_{n-1}` with
the weights (14). -/
theorem IsRNodes.isOptimalMeasure_iff (ha : 0 < a) (hn : 1 ≤ n) (hx : IsRNodes a x)
    {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg (a * Complex.I) μ ↔
      μ = nodeMeasure x (optWeight x (a * Complex.I)) := sorry

/-- **Proposition 4.8**: `Q_n`, normalized at `ai`, is the polynomial of extremal growth. -/
theorem isExtremalPoly_QPoly_iff (ha : 0 < a) (hn : 1 ≤ n) {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg (a * Complex.I) p ↔
      p = fun z ↦ (QPoly a n).eval z / (QPoly a n).eval (a * Complex.I) := sorry

/-- The symmetry that reduces `a < 0` to `a > 0`, p. 445. -/
theorem isExtremalPoly_neg_iff {z₀ : ℂ} {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg (-z₀) (fun z ↦ p (-z)) ↔
      IsExtremalPoly (polyFun ℂ n) seg z₀ p := sorry

theorem isOptimalMeasure_map_neg_iff {z₀ : ℂ} {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg (-z₀) (μ.map fun z ↦ -z) ↔
      IsOptimalMeasure (polyFun ℂ n) seg z₀ μ := sorry

/-- **Proposition 4.9**, also for `a = 0`. -/
theorem isGreatest_norm_eval_mul_I (a : ℝ) (hn : 1 ≤ n) :
    IsGreatest {M : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧ M = ‖p.eval (a * Complex.I)‖}
      (√(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1)) := sorry

/-- **Proposition 4.9**: the maximum is attained by `Q_n`. -/
theorem norm_eval_QPoly_mul_I (ha : 0 ≤ a) (hn : 1 ≤ n) :
    ‖(QPoly a n).eval (a * Complex.I)‖ = √(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1) := sorry

/-- p. 452: comparison with the Chebyshev polynomial. -/
theorem sub_norm_eval_T_mul_I (a : ℝ) (hn : 1 ≤ n) :
    √(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1) - ‖(Chebyshev.T ℂ n).eval (a * Complex.I)‖ =
      (√(a ^ 2 + 1) - |a|) * ‖(Chebyshev.T ℂ (n - 1)).eval (a * Complex.I)‖ := sorry

end OptPred
