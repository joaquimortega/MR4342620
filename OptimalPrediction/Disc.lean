/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Kernel
public import OptimalPrediction.Minimax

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

/-- p. 440, for `n ≥ 1`. -/
theorem toeplitz_mul_toeplitzInv {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    toeplitz n z * toeplitzInv n z = 1 := sorry

/-- p. 441: `P*(z) G(z)⁻¹ P(z) = |z|^{-2n}` for the vector `P(z) = (1, z⁻¹, …, z⁻ⁿ)`. -/
theorem dotProduct_toeplitz_inv {n : ℕ} {z : ℂ} (hz : ‖z‖ ≠ 1) (hz₀ : z ≠ 0) :
    (fun j : Fin (n + 1) ↦ conj ((z ^ (j : ℕ))⁻¹)) ⬝ᵥ
      (toeplitz n z)⁻¹ *ᵥ (fun j : Fin (n + 1) ↦ (z ^ (j : ℕ))⁻¹) = ((‖z‖ : ℂ) ^ (2 * n))⁻¹ := sorry

/-! ### The Poisson kernel -/

theorem poissonDensity_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ θ : ℝ) :
    poissonDensity r φ θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := sorry

theorem poissonMeasure_mem_probOn {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    poissonMeasure r φ ∈ probOn (sphere (0 : ℂ) 1) := sorry

/-- (12), for `j ≥ 0`. -/
theorem integral_pow_poissonMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) (j : ℕ) :
    ∫ z, z ^ j ∂poissonMeasure r φ = (r * Complex.exp (φ * Complex.I)) ^ j := sorry

/-- The Gram matrix of the monomials for a measure on the circle with the moments `w^j`, `j ≤ n`. -/
theorem gram_pow_eq_toeplitz {n : ℕ} {ν : Measure ℂ} (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) {w : ℂ}
    (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = w ^ j) :
    gram (fun (i : Fin (n + 1)) (z : ℂ) ↦ z ^ (i : ℕ)) ν = toeplitz n w := sorry

/-! ### Optimal measures -/

variable {n : ℕ} {z₀ : ℂ}

/-- p. 441: every probability measure on the circle with the moments of the Poisson kernel up to
the order `n` has the variance `|z₀|^{2n}`. -/
theorem christoffel_eq_of_moments (hz₀ : 1 < ‖z₀‖) {ν : Measure ℂ}
    (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) :
    christoffel (polyFun ℂ n) ν z₀ = ‖z₀‖ₑ ^ (2 * n) := sorry

/-- The polynomial `z^n` has extremal growth, quoted from [2] in the paper. -/
theorem isExtremalPoly_pow (hz₀ : 1 < ‖z₀‖) :
    IsExtremalPoly (polyFun ℂ n) (closedBall 0 1) z₀ fun z ↦ (z / z₀) ^ n := sorry

theorem growth_closedBall (hz₀ : 1 < ‖z₀‖) :
    growth (polyFun ℂ n) (closedBall 0 1) z₀ = ‖z₀‖ₑ ^ n := sorry

/-- p. 441: every such measure is optimal. -/
theorem isOptimalMeasure_of_moments (hz₀ : 1 < ‖z₀‖) {ν : Measure ℂ}
    (hν : ν ∈ probOn (sphere (0 : ℂ) 1)) (hw : ∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ ν := sorry

/-- **Proposition 2.5**, corrected: the Poisson kernel of `1/conj z₀` is optimal for all degrees. -/
theorem isOptimalMeasure_poissonMeasure (hz₀ : 1 < ‖z₀‖) (n : ℕ) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ (poissonMeasure ‖z₀‖⁻¹ z₀.arg) := sorry

/-- The measure printed in Proposition 2.5, the Poisson kernel of `1/z₀`, is optimal only for real
`z₀`. -/
theorem isOptimalMeasure_poissonMeasure_neg_arg_iff (hz₀ : 1 < ‖z₀‖) (hn : 1 ≤ n) :
    IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ (poissonMeasure ‖z₀‖⁻¹ (-z₀.arg)) ↔
      z₀.im = 0 := sorry

/-- p. 441: there are also discrete optimal measures, so optimal measures are not unique. -/
theorem exists_isOptimalMeasure_finite (hz₀ : 1 < ‖z₀‖) (n : ℕ) :
    ∃ ν, IsOptimalMeasure (polyFun ℂ n) (closedBall 0 1) z₀ ν ∧
      ν ≠ poissonMeasure ‖z₀‖⁻¹ z₀.arg ∧ (∀ j ≤ n, ∫ z, z ^ j ∂ν = (conj z₀)⁻¹ ^ j) ∧
      ∃ s : Finset ℂ, ↑s ⊆ sphere (0 : ℂ) 1 ∧ ν (↑s)ᶜ = 0 := sorry

end OptPred
