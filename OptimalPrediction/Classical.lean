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
open scoped ENNReal

namespace OptPred

variable {n : ℕ}

/-- The extremal points of `T_n` in increasing order. -/
@[expose] noncomputable def chebNodes (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  -Real.cos (i * Real.pi / n)

theorem isNodes_chebNodes (hn : 1 ≤ n) : IsNodes (chebNodes n) := sorry

/-- p. 435 (Hoel–Levine): the optimal measure for a real point. -/
theorem isOptimalMeasure_ofReal_iff (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg t μ ↔
      μ = nodeMeasure (chebNodes n) (optWeight (chebNodes n) t) := sorry

/-- (11) -/
theorem christoffel_ofReal (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) :
    christoffel (polyFun ℂ n) (nodeMeasure (chebNodes n) (optWeight (chebNodes n) t)) t =
      ENNReal.ofReal ((Chebyshev.T ℝ n).eval t ^ 2) := sorry

/-- p. 436: `T_n` has extremal growth at the real points outside `[-1, 1]`. -/
theorem isExtremalPoly_T_iff (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg t p ↔
      p = fun z ↦ (Chebyshev.T ℂ n).eval z / (Chebyshev.T ℂ n).eval (t : ℂ) := sorry

/-- p. 436 (Erdős): for real polynomials and `|z₀| ≥ 1` the maximum is `|T_n(z₀)|`. -/
theorem isGreatest_norm_aeval_real (n : ℕ) {z₀ : ℂ} (hz₀ : 1 ≤ ‖z₀‖) :
    IsGreatest {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) ∧
        M = ‖aeval z₀ p‖} ‖(Chebyshev.T ℂ n).eval z₀‖ := sorry

end OptPred
