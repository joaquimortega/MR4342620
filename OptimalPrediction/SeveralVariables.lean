/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module


public import OptimalPrediction.Equivalence

/-!
# Proposition 2.1 and Theorem 2.2 for the polynomials in `ℂ^d`

The results of Section 2 in the setting of the paper: `K ⊂ ℂ^d` is compact, and `V` is the space of
the polynomials of degree at most `n`.
-/

public section

open MeasureTheory Set

namespace OptPred

variable {d n : ℕ} {K : Set (Fin d → ℂ)} {z₀ : Fin d → ℂ} {μ : Measure (Fin d → ℂ)}

/-- **Proposition 2.1** in `ℂ^d`: the minimum of the variance, the maximal growth, and that both are
attained. -/
theorem minimal_variance_eq (n : ℕ) (hK : IsCompact K) (hne : K.Nonempty) (z₀ : Fin d → ℂ) :
    (∃ μ, IsOptimalMeasure (mvPolyFun ℂ d n) K z₀ μ) ∧
      (∃ p, IsExtremalPoly (mvPolyFun ℂ d n) K z₀ p) ∧
      ⨅ μ ∈ probOn K, ⨆ p ∈ mvPolyFun ℂ d n, ⨆ _ : p z₀ = 1, (sqInt μ p)⁻¹ =
        ⨆ p ∈ mvPolyFun ℂ d n, ⨆ _ : p z₀ = 1, (supNorm K p ^ 2)⁻¹ := sorry

/-- **Theorem 2.2** in `ℂ^d`, first criterion. -/
theorem isOptimalMeasure_mvPolyFun_iff (hK : IsCompact K) :
    IsOptimalMeasure (mvPolyFun ℂ d n) K z₀ μ ↔ μ ∈ probOn K ∧
      ∃ P, IsPredictionPoly (mvPolyFun ℂ d n) μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := sorry

/-- **Theorem 2.2** in `ℂ^d`: for an optimal measure every polynomial of extremal growth is a
prediction polynomial. -/
theorem isPredictionPoly_of_isExtremalPoly (hK : IsCompact K)
    (hμ : IsOptimalMeasure (mvPolyFun ℂ d n) K z₀ μ) {P : (Fin d → ℂ) → ℂ}
    (hP : IsExtremalPoly (mvPolyFun ℂ d n) K z₀ P) :
    IsPredictionPoly (mvPolyFun ℂ d n) μ z₀ P ∧ supNorm K P ^ 2 = sqInt μ P := sorry

/-- **Theorem 2.2** in `ℂ^d`, second criterion, corrected. -/
theorem isOptimalMeasure_mvPolyFun_iff_isExtremalPoly (hK : IsCompact K) :
    IsOptimalMeasure (mvPolyFun ℂ d n) K z₀ μ ↔ μ ∈ probOn K ∧
      ∃ P, IsPredictionPoly (mvPolyFun ℂ d n) μ z₀ P ∧ IsExtremalPoly (mvPolyFun ℂ d n) K z₀ P ∧
        ∀ᵐ z ∂μ, ‖P z‖ₑ = supNorm K P := sorry

/-- **Remark 2.3**: the supports of all the optimal measures are in one real algebraic subset of `K`
of degree at most `2n`. (The polynomial `R` can be `0`, if the modulus of the extremal polynomial is
constant.) -/
theorem exists_mvPolynomial_eval_eq_zero (hK : IsCompact K) (z₀ : Fin d → ℂ) :
    ∃ P, IsExtremalPoly (mvPolyFun ℂ d n) K z₀ P ∧
      ∃ R : MvPolynomial (Fin d ⊕ Fin d) ℝ, R.totalDegree ≤ 2 * n ∧
        (∀ z : Fin d → ℂ, MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) R =
          (supNorm K P).toReal ^ 2 - ‖P z‖ ^ 2) ∧
        ∀ μ, IsOptimalMeasure (mvPolyFun ℂ d n) K z₀ μ → ∀ z ∈ μ.support,
          MvPolynomial.eval (Sum.elim (fun i ↦ (z i).re) fun i ↦ (z i).im) R = 0 := sorry

end OptPred
