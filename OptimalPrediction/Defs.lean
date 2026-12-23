/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Optimal prediction measures and polynomials of extremal growth: definitions

L. Bos, N. Levenberg, J. Ortega-Cerdà, *Optimal polynomial prediction measures and extremal
polynomial growth*, Constr. Approx. 54 (2021), 431–453.

The space of polynomials `ℂ_n[z]` enters the definitions only as a space `V` of functions on a space
`E`: `polyFun 𝕜 n` for one variable and `mvPolyFun 𝕜 d n` for `d` variables. The sizes `1/‖p‖_K` and
`1/∫|p|²dμ` are extended nonnegative numbers, with `1/0 = ∞` as in the paper.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial

namespace OptPred

/-! ### Polynomials as functions -/

/-- The polynomials of degree at most `n` in one variable, as functions. -/
def polyFun (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Submodule 𝕜 (𝕜 → 𝕜) :=
  (Polynomial.degreeLE 𝕜 n).map (LinearMap.pi fun z ↦ Polynomial.leval z)

/-- The polynomials of total degree at most `n` in `d` variables, as functions. -/
def mvPolyFun (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) : Submodule 𝕜 ((Fin d → 𝕜) → 𝕜) :=
  (MvPolynomial.restrictTotalDegree (Fin d) 𝕜 n).map
    (LinearMap.pi fun z ↦ (MvPolynomial.aeval z).toLinearMap)

/-! ### The two extremal problems -/

section General

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- The supremum norm `‖p‖_K`. -/
def supNorm (K : Set E) (p : E → 𝕜) : ℝ≥0∞ := ⨆ z ∈ K, ‖p z‖ₑ

/-- The maximal growth at `z₀` relative to `K`: the supremum of `1/‖p‖_K` over the `p` in `V` with
`p(z₀) = 1`, (2). -/
def growth (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) : ℝ≥0∞ :=
  ⨆ p ∈ V, ⨆ _ : p z₀ = 1, (supNorm K p)⁻¹

/-- `p` has extremal growth at `z₀` relative to `K`, normalized by `p(z₀) = 1`, (2). -/
def IsExtremalPoly (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) (p : E → 𝕜) : Prop :=
  p ∈ V ∧ p z₀ = 1 ∧ ∀ q ∈ V, q z₀ = 1 → supNorm K p ≤ supNorm K q

/-- The kernel `K(w, z) = ∑ conj(q_k(w)) q_k(z)` of a finite family of functions. -/
def bergmanKernel {ι : Type*} [Fintype ι] (q : ι → E → 𝕜) (w z : E) : 𝕜 :=
  ∑ k, conj (q k w) * q k z

variable [MeasurableSpace E]

/-- The integral `∫ |p|² dμ`. -/
def sqInt (μ : Measure E) (p : E → 𝕜) : ℝ≥0∞ := ∫⁻ z, ‖p z‖ₑ ^ 2 ∂μ

/-- The set `𝓜(K)` of the probability measures on `K`. -/
def probOn (K : Set E) : Set (Measure E) := {μ | IsProbabilityMeasure μ ∧ μ Kᶜ = 0}

/-- The value `K_n^μ(z₀, z₀)` in its variational form (9): the supremum of `1/∫|p|²dμ` over the `p`
in `V` with `p(z₀) = 1`. It can be `∞`. -/
def christoffel (V : Submodule 𝕜 (E → 𝕜)) (μ : Measure E) (z₀ : E) : ℝ≥0∞ :=
  ⨆ p ∈ V, ⨆ _ : p z₀ = 1, (sqInt μ p)⁻¹

/-- `μ` is an optimal prediction measure for `z₀` relative to `K`, (8). -/
def IsOptimalMeasure (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) (μ : Measure E) : Prop :=
  μ ∈ probOn K ∧ ∀ ν ∈ probOn K, christoffel V μ z₀ ≤ christoffel V ν z₀

/-- `p` is a prediction polynomial for `μ` at `z₀`, (10). -/
def IsPredictionPoly (V : Submodule 𝕜 (E → 𝕜)) (μ : Measure E) (z₀ : E) (p : E → 𝕜) : Prop :=
  p ∈ V ∧ p z₀ = 1 ∧ ∀ q ∈ V, q z₀ = 1 → sqInt μ p ≤ sqInt μ q

/-- The Gram matrix `∫ conj(b_i) b_j dμ` of a finite family of functions, (4) and (7). -/
def gram {ι : Type*} (b : ι → E → 𝕜) (μ : Measure E) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ ∫ z, conj (b i z) * b j z ∂μ

/-- `μ` is definite on `V`: only the zero function has `∫ |p|² dμ = 0`. This says that the Gram
matrix is non-singular, see `isDefinite_iff_det_gram`. -/
def IsDefinite (V : Submodule 𝕜 (E → 𝕜)) (μ : Measure E) : Prop :=
  ∀ p ∈ V, sqInt μ p = 0 → p = 0

/-- `q` is a `μ`-orthonormal basis of `V`. -/
structure IsOrthonormalBasis {ι : Type*} [DecidableEq ι] (V : Submodule 𝕜 (E → 𝕜))
    (μ : Measure E) (q : ι → E → 𝕜) : Prop where
  span_eq : Submodule.span 𝕜 (range q) = V
  gram_eq : gram q μ = 1

end General

/-! ### The disc -/

/-- The sum `∑ r^{|k|} e^{ik(θ-φ)}` over the integers. -/
def poissonDensity (r φ θ : ℝ) : ℝ :=
  (∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * Complex.exp (k * (θ - φ) * Complex.I)).re

/-- The measure `poissonDensity r φ θ dθ/2π` on the unit circle, the Poisson kernel of the point
`r e^{iφ}`. -/
def poissonMeasure (r φ : ℝ) : Measure ℂ :=
  ((volume.restrict (Ioc 0 (2 * Real.pi))).withDensity fun θ ↦
    ENNReal.ofReal (poissonDensity r φ θ / (2 * Real.pi))).map
      fun θ : ℝ ↦ Complex.exp (θ * Complex.I)

/-! ### The interval -/

/-- The interval `[-1, 1]` in the complex plane. -/
def seg : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Icc (-1) 1

/-- The complex sign of the paper, `conj z / |z|`. -/
def csgn (z : ℂ) : ℂ := conj z / ‖z‖

variable {n : ℕ}

/-- The points are `-1 = x_0 < x_1 < ⋯ < x_n = 1`. -/
structure IsNodes (x : Fin (n + 1) → ℝ) : Prop where
  strictMono : StrictMono x
  first : x 0 = -1
  last : x (Fin.last n) = 1

/-- The fundamental Lagrange polynomial `ℓ_i` of the points `x`. -/
def ell (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℂ[X] :=
  Lagrange.basis Finset.univ (fun j ↦ (x j : ℂ)) i

/-- The Lebesgue function `Λ(z) = ∑ |ℓ_i(z)|`. -/
def lebesgueFun (x : Fin (n + 1) → ℝ) (z : ℂ) : ℝ := ∑ i, ‖(ell x i).eval z‖

/-- The optimal weights (14). -/
def optWeight (x : Fin (n + 1) → ℝ) (z₀ : ℂ) (i : Fin (n + 1)) : ℝ :=
  ‖(ell x i).eval z₀‖ / lebesgueFun x z₀

/-- The measure `∑ w_i δ_{x_i}`. -/
def nodeMeasure (x : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ) : Measure ℂ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i : ℂ)

/-- The polynomial `∑ sgn(ℓ_i(z₀)) ℓ_i(z)` of Lemma 3.3. -/
def signPoly (x : Fin (n + 1) → ℝ) (z₀ : ℂ) : ℂ[X] :=
  ∑ i, Polynomial.C (csgn ((ell x i).eval z₀)) * ell x i

/-! ### A purely imaginary point -/

/-- The polynomials `Q_n` of Definition 4.2. The value for `n = 0` is not used. -/
def QPoly (a : ℝ) : ℕ → ℂ[X]
  | 0 => 0
  | 1 => -Polynomial.C ((√(a ^ 2 + 1) : ℂ)⁻¹) *
      (Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C Complex.I)
  | 2 => Polynomial.C ((√(a ^ 2 + 1) : ℂ)⁻¹) *
      (-Polynomial.C ((a : ℂ) + √(a ^ 2 + 1)) * Polynomial.X ^ 2 -
        Polynomial.C Complex.I * Polynomial.X + Polynomial.C (√(a ^ 2 + 1) : ℂ))
  | n + 3 => 2 * Polynomial.X * QPoly a (n + 2) - QPoly a (n + 1)

/-- The polynomials `R_n` of Definition 4.2. -/
def RPoly (a : ℝ) : ℕ → ℝ[X]
  | 0 => Polynomial.C (a / √(a ^ 2 + 1))
  | 1 => Polynomial.C ((a + √(a ^ 2 + 1)) / √(a ^ 2 + 1)) * Polynomial.X
  | n + 2 => 2 * Polynomial.X * RPoly a (n + 1) - RPoly a n

end OptPred
