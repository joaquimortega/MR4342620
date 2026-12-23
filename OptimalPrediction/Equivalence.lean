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
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {P : E → 𝕜}
  [MeasurableSpace E] {μ : Measure E}

/-- Theorem 2.2, sufficiency: a prediction polynomial whose sup norm is its `L²` norm. -/
theorem IsPredictionPoly.isOptimalMeasure (hμ : μ ∈ probOn K) (hP : IsPredictionPoly V μ z₀ P)
    (h : supNorm K P ^ 2 = sqInt μ P) : IsOptimalMeasure V K z₀ μ := sorry

/-- Theorem 2.2: such a prediction polynomial has extremal growth. -/
theorem IsPredictionPoly.isExtremalPoly (hμ : μ ∈ probOn K) (hP : IsPredictionPoly V μ z₀ P)
    (h : supNorm K P ^ 2 = sqInt μ P) : IsExtremalPoly V K z₀ P := sorry

variable [TopologicalSpace E] [T2Space E] [BorelSpace E]

section FiniteDimensional

variable [FiniteDimensional 𝕜 V]

/-- Theorem 2.2, necessity: for an optimal measure every polynomial of extremal growth is a
prediction polynomial, and its sup norm is its `L²` norm. -/
theorem IsOptimalMeasure.of_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : IsOptimalMeasure V K z₀ μ) (hP : IsExtremalPoly V K z₀ P) :
    IsPredictionPoly V μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := sorry

/-- **Theorem 2.2** (first criterion). -/
theorem isOptimalMeasure_iff_exists (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : IsOptimalMeasure V K z₀ μ ↔
      μ ∈ probOn K ∧ ∃ P, IsPredictionPoly V μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := sorry

/-- **Theorem 2.2** (second criterion, corrected): the prediction polynomial has extremal growth
*and* its modulus is `‖P‖_K` almost everywhere. (The last condition implies the extremal growth, by
`IsPredictionPoly.isExtremalPoly`.) -/
theorem isOptimalMeasure_iff_exists_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : IsOptimalMeasure V K z₀ μ ↔
      μ ∈ probOn K ∧ ∃ P, IsPredictionPoly V μ z₀ P ∧ IsExtremalPoly V K z₀ P ∧
        ∀ᵐ z ∂μ, ‖P z‖ₑ = supNorm K P := sorry

/-- **Remark 2.3.** On the support of an optimal measure `|P| = ‖P‖_K`. -/
theorem IsOptimalMeasure.enorm_eq_of_mem_support (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : IsOptimalMeasure V K z₀ μ) (hP : IsExtremalPoly V K z₀ P) {z : E} (hz : z ∈ μ.support) :
    ‖P z‖ₑ = supNorm K P := sorry

end FiniteDimensional

/-- **Remark 2.3**: `‖P‖_K² - |P|²` is a real polynomial of degree at most `2n` in the real and
imaginary parts. By `enorm_eq_of_mem_support` it vanishes on the support of every optimal
measure. -/
theorem exists_mvPolynomial_eq_supNorm_sub {d n : ℕ} {P : (Fin d → ℂ) → ℂ}
    (hP : P ∈ mvPolyFun ℂ d n) (c : ℝ) :
    ∃ R : MvPolynomial (Fin d ⊕ Fin d) ℝ, R.totalDegree ≤ 2 * n ∧
      ∀ z : Fin d → ℂ,
        MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) R = c - ‖P z‖ ^ 2 := sorry

/-- **Lemma 1.2.** In one variable every optimal prediction measure is definite. -/
theorem IsOptimalMeasure.isDefinite {n : ℕ} {K : Set ℂ} {z₀ : ℂ} {μ : Measure ℂ}
    (hK : ∀ p ∈ polyFun ℂ n, (∀ z ∈ K, p z = 0) → p = 0) (hz₀ : z₀ ∉ K)
    (hμ : IsOptimalMeasure (polyFun ℂ n) K z₀ μ) : IsDefinite (polyFun ℂ n) μ := sorry

/-! ### The counterexample to the second criterion -/

/-- For `K = [-1, 1]`, `n = 1` and `z₀ = 2`, the polynomial `z/2` is a prediction polynomial for
`5/8 δ_{1/2} + 3/8 δ_{-1/2}` and it has extremal growth, but this measure, which is definite, is not
optimal. -/
theorem exists_isPredictionPoly_isExtremalPoly_not_isOptimalMeasure :
    ∃ μ ∈ probOn seg, IsDefinite (polyFun ℂ 1) μ ∧
      IsPredictionPoly (polyFun ℂ 1) μ 2 (fun z ↦ z / 2) ∧
      IsExtremalPoly (polyFun ℂ 1) seg 2 (fun z ↦ z / 2) ∧
      ¬ IsOptimalMeasure (polyFun ℂ 1) seg 2 μ := sorry

/-! ### Examples 1.1 and 2.4 -/

/-- The square `[-1, 1]²` in `ℂ²`. -/
@[expose] def square : Set (Fin 2 → ℂ) := {z | ∀ i, z i ∈ seg}

/-- The measure `1/4 δ_{(-1,0)} + 3/4 δ_{(1,0)}` of Example 1.1. -/
@[expose] noncomputable def exampleMeasure : Measure (Fin 2 → ℂ) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, 0] + (3 / 4 : ℝ≥0∞) • Measure.dirac ![1, 0]

/-- Example 1.1: the prediction polynomials are `x/2 + cy`. -/
theorem isPredictionPoly_exampleMeasure_iff {p : (Fin 2 → ℂ) → ℂ} :
    IsPredictionPoly (mvPolyFun ℂ 2 1) exampleMeasure ![2, 0] p ↔
      ∃ c : ℂ, p = fun z ↦ z 0 / 2 + c * z 1 := sorry

/-- Example 2.4: the measure is optimal. -/
theorem isOptimalMeasure_exampleMeasure :
    IsOptimalMeasure (mvPolyFun ℂ 2 1) square ![2, 0] exampleMeasure := sorry

/-- Example 1.1: the measure is not definite. -/
theorem not_isDefinite_exampleMeasure : ¬ IsDefinite (mvPolyFun ℂ 2 1) exampleMeasure := sorry

end OptPred
