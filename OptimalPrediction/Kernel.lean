/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Basic

/-!
# The kernel of a definite measure

For a definite measure, `K_n^μ(z₀, z₀)` is the value of the Bergman kernel and of the quadratic form
of the inverse of the Gram matrix, and the prediction polynomial is unique.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Matrix

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {p : E → 𝕜}
  [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] {μ : Measure E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → E → 𝕜}

/-- A definite measure has an orthonormal basis of polynomials. -/
theorem IsDefinite.exists_isOrthonormalBasis [FiniteDimensional 𝕜 V] (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ) :
    ∃ q : Fin (Module.finrank 𝕜 V) → E → 𝕜, IsOrthonormalBasis V μ q := sorry

/-- The variational form (9) agrees with the value of the kernel. -/
theorem IsOrthonormalBasis.christoffel_eq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (hq : IsOrthonormalBasis V μ q) (z₀ : E) :
    christoffel V μ z₀ = ENNReal.ofReal (RCLike.re (bergmanKernel q z₀ z₀)) := sorry

/-- p. 435: the prediction polynomial is unique, and it is `K(z₀, z)/K(z₀, z₀)`. -/
theorem IsOrthonormalBasis.isPredictionPoly_iff (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (hq : IsOrthonormalBasis V μ q) (h1 : ∃ p ∈ V, p z₀ = 1) :
    IsPredictionPoly V μ z₀ p ↔ p = fun z ↦ bergmanKernel q z₀ z / bergmanKernel q z₀ z₀ := sorry

/-- For a definite measure the prediction polynomial is unique. -/
theorem IsDefinite.existsUnique_isPredictionPoly [FiniteDimensional 𝕜 V]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ)
    (h1 : ∃ p ∈ V, p z₀ = 1) : ∃! p, IsPredictionPoly V μ z₀ p := sorry

/-- A prediction polynomial is orthogonal to the functions of `V` that vanish at `z₀`. -/
theorem IsPredictionPoly.integral_conj_mul_eq_zero (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : IsPredictionPoly V μ z₀ p) {h : E → 𝕜}
    (hh : h ∈ V) (h₀ : h z₀ = 0) : ∫ z, conj (p z) * h z ∂μ = 0 := sorry

/-- p. 433: the kernel in terms of the Gram matrix of any basis. -/
theorem IsOrthonormalBasis.bergmanKernel_eq_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K)
    (hq : IsOrthonormalBasis V μ q) (b : Module.Basis κ 𝕜 V) (w z : E) :
    bergmanKernel q w z = (fun i ↦ (b i : E → 𝕜) z) ⬝ᵥ
      (gram (fun i ↦ (b i : E → 𝕜)) μ)⁻¹ *ᵥ fun i ↦ conj ((b i : E → 𝕜) w) := sorry

/-- The value `K(z₀, z₀)` in terms of the Gram matrix of any basis. -/
theorem IsDefinite.christoffel_eq_gram (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) (h : IsDefinite V μ) (b : Module.Basis ι 𝕜 V) (z₀ : E) :
    christoffel V μ z₀ = ENNReal.ofReal (RCLike.re ((fun i ↦ (b i : E → 𝕜) z₀) ⬝ᵥ
      (gram (fun i ↦ (b i : E → 𝕜)) μ)⁻¹ *ᵥ fun i ↦ conj ((b i : E → 𝕜) z₀))) := sorry

end OptPred
