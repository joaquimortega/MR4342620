/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Proposition 2.1: the minimal variance is the square of the maximal growth

The minimax theorem is applied to the convex hull of the Gram matrices of the point masses, a
compact convex set in a space of finite dimension.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace OptPred

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E}
  [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E] {μ : Measure E}

/-- The Gram matrix of a probability measure on `K` is in the convex hull of the Gram matrices of
the point masses of `K`. -/
theorem gram_mem_convexHull {ι : Type*} [Finite ι] {b : ι → E → 𝕜} (hb : ∀ i, Continuous (b i))
    (hK : IsCompact K) (hμ : μ ∈ probOn K) :
    gram b μ ∈ convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K) := sorry

/-- Every matrix in this convex hull is the Gram matrix of a probability measure with finite
support in `K`. -/
theorem exists_gram_eq_of_mem_convexHull {ι : Type*} {b : ι → E → 𝕜}
    {G : Matrix ι ι 𝕜} (hG : G ∈ convexHull ℝ ((fun x ↦ gram b (Measure.dirac x)) '' K)) :
    ∃ ν ∈ probOn K, gram b ν = G ∧ ∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0 := sorry

variable [FiniteDimensional 𝕜 V]

/-- There is a probability measure with finite support in `K` whose variance is the square of the
maximal growth. -/
theorem exists_christoffel_eq_growth_sq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ∃ ν ∈ probOn K, (∃ s : Finset E, ↑s ⊆ K ∧ ν (↑s)ᶜ = 0) ∧
      christoffel V ν z₀ = growth V K z₀ ^ 2 := sorry

/-- **Proposition 2.1.** The minimal variance is the square of the maximal polynomial growth. The
two extrema are attained: `exists_isOptimalMeasure`, `exists_isExtremalPoly`. -/
theorem iInf_christoffel_eq_growth_sq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ⨅ μ ∈ probOn K, christoffel V μ z₀ = growth V K z₀ ^ 2 := sorry

/-- There is an optimal prediction measure, and one with finite support. -/
theorem exists_isOptimalMeasure (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hne : K.Nonempty) (z₀ : E) :
    ∃ μ, IsOptimalMeasure V K z₀ μ ∧ ∃ s : Finset E, ↑s ⊆ K ∧ μ (↑s)ᶜ = 0 := sorry

/-- A measure is optimal if and only if its variance is the square of the maximal growth. -/
theorem isOptimalMeasure_iff_christoffel_eq (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) :
    IsOptimalMeasure V K z₀ μ ↔ μ ∈ probOn K ∧ christoffel V μ z₀ = growth V K z₀ ^ 2 := sorry

end OptPred
