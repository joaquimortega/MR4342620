/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Equivalence

/-!
# Section 3: a complex point external to `[-1, 1]`

The optimal prediction measure is unique. Its support has `n + 1` points, `-1` and `1` among them,
and its weights are proportional to the values `|ℓ_i(z₀)|` of the Lagrange polynomials.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial

namespace OptPred

variable {n : ℕ} {z₀ : ℂ} {x : Fin (n + 1) → ℝ} {w : Fin (n + 1) → ℝ} {μ : Measure ℂ}

theorem isCompact_seg : IsCompact seg := sorry

theorem polyFun_determining_seg (n : ℕ) : ∀ p ∈ polyFun ℂ n, (∀ z ∈ seg, p z = 0) → p = 0 := sorry

/-! ### The support -/

/-- For `n ≥ 1` the maximal growth is greater than `1`, so extremal polynomials are not constant. -/
theorem one_lt_growth_seg (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) : 1 < growth (polyFun ℂ n) seg z₀ := sorry

/-- p. 441: a polynomial of degree at most `n`, not constant and bounded by `1` on `[-1, 1]`, has
modulus `1` in at most `n - 1` interior points. -/
theorem ncard_interior_le {p : ℂ[X]} (hp : p.natDegree ≤ n) (hp₀ : p.natDegree ≠ 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) :
    {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.Finite ∧
      {t ∈ Ioo (-1 : ℝ) 1 | ‖p.eval (t : ℂ)‖ = 1}.ncard ≤ n - 1 := sorry

/-- p. 442: an optimal prediction measure is `∑ w_i δ_{x_i}` with `-1 = x_0 < ⋯ < x_n = 1` and
`w_i > 0`. -/
theorem IsOptimalMeasure.exists_nodeMeasure (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg)
    (hμ : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    ∃ x : Fin (n + 1) → ℝ, IsNodes x ∧ ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      μ = nodeMeasure x w := sorry

/-! ### The weights -/

/-- The probability measures on the points `x_i` are the measures `∑ w_i δ_{x_i}`. -/
theorem eq_nodeMeasure (hx : Function.Injective x)
    (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
    μ = nodeMeasure x fun i ↦ μ.real {(x i : ℂ)} := sorry

theorem nodeMeasure_mem_probOn (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    nodeMeasure x w ∈ probOn (range fun i ↦ (x i : ℂ)) := sorry

/-- Proof of Lemma 3.1: the functions `ℓ_i/√w_i` are an orthonormal basis. -/
theorem isOrthonormalBasis_ell (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x w) fun i z ↦ (ell x i).eval z / √(w i) := sorry

/-- (15) -/
theorem christoffel_nodeMeasure (hx : Function.Injective x) (hw : ∀ i, 0 < w i)
    (hw₁ : ∑ i, w i = 1) (z₀ : ℂ) :
    christoffel (polyFun ℂ n) (nodeMeasure x w) z₀ =
      ENNReal.ofReal (∑ i, ‖(ell x i).eval z₀‖ ^ 2 / w i) := sorry

/-- (16) -/
theorem christoffel_nodeMeasure_optWeight (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    christoffel (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ =
      ENNReal.ofReal (lebesgueFun x z₀ ^ 2) := sorry

/-- **Lemma 3.1** (Hoel–Levine): among the probability measures on the points `x_i` the one with the
weights (14) is the only one that minimizes the variance. -/
theorem isOptimalMeasure_range_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    IsOptimalMeasure (polyFun ℂ n) (range fun i ↦ (x i : ℂ)) z₀ μ ↔
      μ = nodeMeasure x (optWeight x z₀) := sorry

/-! ### The prediction polynomial -/

/-- **Lemma 3.3.** With the normalization `p(z₀) = 1` the prediction polynomial of the measure with
optimal weights is `Λ(z₀)⁻¹ ∑ sgn(ℓ_i(z₀)) ℓ_i`. -/
theorem isPredictionPoly_nodeMeasure_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {p : ℂ → ℂ} :
    IsPredictionPoly (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ p ↔
      p = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀ := sorry

/-- **Lemma 3.3**, with the normalization `K(z₀, z)/√K(z₀, z₀)` of Section 3. -/
theorem bergmanKernel_div_sqrt_eq (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℂ → ℂ}
    (hq : IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) q) (z : ℂ) :
    bergmanKernel q z₀ z / √(bergmanKernel q z₀ z₀).re = (signPoly x z₀).eval z := sorry

theorem signPoly_eval_node (hx : Function.Injective x) (z₀ : ℂ) (i : Fin (n + 1)) :
    (signPoly x z₀).eval (x i : ℂ) = csgn ((ell x i).eval z₀) := sorry

/-- **Remark 3.2.** The Lebesgue function at `z₀` is at least the maximal growth, with equality
exactly for the support of the optimal measure. -/
theorem growth_le_lebesgueFun (hx : Function.Injective x) (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hz₀ : z₀ ∉ seg) :
    growth (polyFun ℂ n) seg z₀ ≤ ENNReal.ofReal (lebesgueFun x z₀) ∧
      (growth (polyFun ℂ n) seg z₀ = ENNReal.ofReal (lebesgueFun x z₀) ↔
        IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀))) := sorry

/-- **Remark 3.4.** The criterion for the support. The paper has `max = 1`; it is the same, because
`|signPoly| = 1` at the points `x_i`. -/
theorem isOptimalMeasure_nodeMeasure_iff (hx : Function.Injective x)
    (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hz₀ : z₀ ∉ seg) :
    IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure x (optWeight x z₀)) ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖(signPoly x z₀).eval (t : ℂ)‖ ≤ 1 := sorry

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
        IsOptimalMeasure (polyFun ℂ n) seg z₀ (nodeMeasure y (optWeight y z₀)) → y = x := sorry

/-- The optimal prediction measure for `[-1, 1]` is unique. -/
theorem existsUnique_isOptimalMeasure (hn : 1 ≤ n) (hz₀ : z₀ ∉ seg) :
    ∃! μ, IsOptimalMeasure (polyFun ℂ n) seg z₀ μ := sorry

/-- The polynomial of extremal growth for `[-1, 1]` is unique. -/
theorem existsUnique_isExtremalPoly (hz₀ : z₀ ∉ seg) :
    ∃! p, IsExtremalPoly (polyFun ℂ n) seg z₀ p := sorry

end OptPred
