/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Kernel

/-!
# The variance of the least squares predictor

The statistical motivation of the introduction, (3)–(6): the variance of the least squares estimate
of an observed real polynomial is proportional to `K_n^μ(z, z)` for the measure `μ_X` of the
observation points.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace OptPred

variable {m : ℕ} {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- (6), first line: the errors `ε_j` are uncorrelated with variance `σ²`, the observations are
`Aθ + ε`, and the least squares estimate of `θ` is `(AᵗA)⁻¹Aᵗ(Aθ + ε)`. -/
theorem variance_leastSquares [Fintype ι] [DecidableEq ι] {ε : Fin m → Ω → ℝ} {σ : ℝ}
    (hε : ∀ j, MemLp (ε j) 2 P)
    (hcov : ∀ i j, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0) (A : Matrix (Fin m) ι ℝ)
    (hA : (Aᵀ * A).det ≠ 0) (θ v : ι → ℝ) :
    Var[fun ω ↦ v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ + fun j ↦ ε j ω)); P] =
      σ ^ 2 * (v ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ v) := sorry

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The measure `μ_X` of (3). -/
@[expose] noncomputable def empiricalMeasure (x : Fin m → E) : Measure E :=
  (m : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (x j)

/-- p. 433: `(1/m) VᵗV = G_n(μ_X)`. -/
theorem gram_empiricalMeasure (x : Fin m → E) (b : ι → E → ℝ) :
    gram b (empiricalMeasure x) =
      (m : ℝ)⁻¹ • ((Matrix.of fun j i ↦ b i (x j))ᵀ * Matrix.of fun j i ↦ b i (x j)) := sorry

/-- (6) and p. 434: the variance at `z` is `(σ²/m) K_n^{μ_X}(z, z)`. -/
theorem variance_leastSquares_eq_christoffel [Fintype ι] [DecidableEq ι] [TopologicalSpace E]
    [T2Space E] [BorelSpace E] {V : Submodule ℝ (E → ℝ)} (hV : ∀ p ∈ V, Continuous p)
    (b : Module.Basis ι ℝ V)
    {x : Fin m → E} (hx : IsDefinite V (empiricalMeasure x)) (hm : m ≠ 0)
    {ε : Fin m → Ω → ℝ} {σ : ℝ}
    (hε : ∀ j, MemLp (ε j) 2 P) (hcov : ∀ i j, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0)
    {A : Matrix (Fin m) ι ℝ} (hA : A = Matrix.of fun j i ↦ (b i : E → ℝ) (x j))
    (θ : ι → ℝ) (z : E) :
    ENNReal.ofReal Var[fun ω ↦ (fun i ↦ (b i : E → ℝ) z) ⬝ᵥ
        (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ + fun j ↦ ε j ω)); P] =
      ENNReal.ofReal (σ ^ 2 / m) * christoffel V (empiricalMeasure x) z := sorry

end OptPred
