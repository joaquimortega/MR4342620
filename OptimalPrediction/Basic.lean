/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Defs

/-!
# The two extremal problems: first properties

The several forms of (1), (2) and (9), existence of the extremal and of the prediction polynomials,
and the Gram matrix.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial Matrix

namespace OptPred

/-! ### Polynomials -/

theorem mem_polyFun_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f : 𝕜 → 𝕜} :
    f ∈ polyFun 𝕜 n ↔ ∃ p : 𝕜[X], p.natDegree ≤ n ∧ f = fun z ↦ p.eval z := sorry

theorem mem_mvPolyFun_iff {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {f : (Fin d → 𝕜) → 𝕜} :
    f ∈ mvPolyFun 𝕜 d n ↔
      ∃ p : MvPolynomial (Fin d) 𝕜, p.totalDegree ≤ n ∧ f = fun z ↦ MvPolynomial.eval z p := sorry

instance {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : FiniteDimensional 𝕜 (polyFun 𝕜 n) := sorry

instance {𝕜 : Type*} [RCLike 𝕜] (d n : ℕ) : FiniteDimensional 𝕜 (mvPolyFun 𝕜 d n) := sorry

theorem continuous_of_mem_polyFun {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f : 𝕜 → 𝕜}
    (hf : f ∈ polyFun 𝕜 n) : Continuous f := sorry

theorem continuous_of_mem_mvPolyFun {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {f : (Fin d → 𝕜) → 𝕜}
    (hf : f ∈ mvPolyFun 𝕜 d n) : Continuous f := sorry

theorem one_mem_polyFun {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : (fun _ ↦ 1) ∈ polyFun 𝕜 n := sorry

theorem one_mem_mvPolyFun {𝕜 : Type*} [RCLike 𝕜] (d n : ℕ) : (fun _ ↦ 1) ∈ mvPolyFun 𝕜 d n := sorry

/-- The monomials `1, z, …, zⁿ` are a basis of the polynomials of degree at most `n`. -/
theorem exists_monomialBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ b : Module.Basis (Fin (n + 1)) 𝕜 (polyFun 𝕜 n),
      ∀ i, (b i : 𝕜 → 𝕜) = fun z ↦ z ^ (i : ℕ) := sorry

/-- p. 432: the dimension of the space of the polynomials of degree at most `n`. -/
theorem finrank_mvPolyFun (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    Module.finrank 𝕜 (mvPolyFun 𝕜 d n) = (n + d).choose d := sorry

variable {𝕜 E : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (E → 𝕜)} {K : Set E} {z₀ : E} {p q : E → 𝕜}

/-! ### Growth -/

/-- (1) and (2) have the same value. -/
theorem growth_eq_iSup_div (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ = ⨆ p ∈ V, ‖p z₀‖ₑ / supNorm K p := sorry

/-- The maximal growth is the supremum of `|p(z₀)|` over the `p` with `‖p‖_K ≤ 1`. -/
theorem growth_eq_iSup_enorm (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ = ⨆ p ∈ V, ⨆ _ : supNorm K p ≤ 1, ‖p z₀‖ₑ := sorry

/-- The right-hand side of Proposition 2.1. -/
theorem growth_sq_eq (V : Submodule 𝕜 (E → 𝕜)) (K : Set E) (z₀ : E) :
    growth V K z₀ ^ 2 = ⨆ p ∈ V, ⨆ _ : p z₀ = 1, (supNorm K p ^ 2)⁻¹ := sorry

theorem IsExtremalPoly.growth_eq (hp : IsExtremalPoly V K z₀ p) :
    growth V K z₀ = (supNorm K p)⁻¹ := sorry

theorem isExtremalPoly_iff : IsExtremalPoly V K z₀ p ↔
    p ∈ V ∧ p z₀ = 1 ∧ growth V K z₀ = (supNorm K p)⁻¹ := sorry

section Topology

variable [TopologicalSpace E] [FiniteDimensional 𝕜 V]

/-- There is a polynomial of extremal growth. The set `K` need not be determining. -/
theorem exists_isExtremalPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (h1 : ∃ p ∈ V, p z₀ = 1) : ∃ p, IsExtremalPoly V K z₀ p := sorry

end Topology

/-! ### Variance -/

variable [MeasurableSpace E] {μ : Measure E}

/-- The two lines of (9) agree. -/
theorem christoffel_eq_iSup_div (V : Submodule 𝕜 (E → 𝕜)) (μ : Measure E) (z₀ : E) :
    christoffel V μ z₀ = ⨆ p ∈ V, ‖p z₀‖ₑ ^ 2 / sqInt μ p := sorry

theorem IsPredictionPoly.christoffel_eq (hp : IsPredictionPoly V μ z₀ p) :
    christoffel V μ z₀ = (sqInt μ p)⁻¹ := sorry

/-- p. 435: `∫ |P|² dμ = 1/K(z₀, z₀)`. -/
theorem IsPredictionPoly.sqInt_eq (hp : IsPredictionPoly V μ z₀ p) :
    sqInt μ p = (christoffel V μ z₀)⁻¹ := sorry

/-- When (9) is infinite, the prediction polynomials are those with `∫ |p|² dμ = 0`. -/
theorem isPredictionPoly_iff_of_christoffel_eq_top (h : christoffel V μ z₀ = ∞)
    [TopologicalSpace E] [BorelSpace E] [FiniteDimensional 𝕜 V] (hV : ∀ p ∈ V, Continuous p)
    (hK : IsCompact K) (hμ : μ ∈ probOn K) :
    IsPredictionPoly V μ z₀ p ↔ p ∈ V ∧ p z₀ = 1 ∧ sqInt μ p = 0 := sorry

theorem isOptimalMeasure_iff : IsOptimalMeasure V K z₀ μ ↔
    μ ∈ probOn K ∧ christoffel V μ z₀ = ⨅ ν ∈ probOn K, christoffel V ν z₀ := sorry

theorem sqInt_le_supNorm_sq (hμ : μ ∈ probOn K) (p : E → 𝕜) : sqInt μ p ≤ supNorm K p ^ 2 := sorry

/-- p. 437: the maximum of `∫ |p|² dμ` over the probability measures on `K` is `‖p‖_K²`. -/
theorem iSup_sqInt_eq [MeasurableSingletonClass E] (K : Set E) (p : E → 𝕜) :
    ⨆ μ ∈ probOn K, sqInt μ p = supNorm K p ^ 2 := sorry

/-- The simple inequality of Proposition 2.1. -/
theorem growth_sq_le_christoffel (V : Submodule 𝕜 (E → 𝕜)) (hμ : μ ∈ probOn K) (z₀ : E) :
    growth V K z₀ ^ 2 ≤ christoffel V μ z₀ := sorry

section Topology

variable [TopologicalSpace E] [BorelSpace E]

theorem integrable_mul_of_continuous (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : Continuous p)
    (hq : Continuous q) : Integrable (fun z ↦ conj (p z) * q z) μ := sorry

theorem sqInt_eq_ofReal (hK : IsCompact K) (hμ : μ ∈ probOn K) (hp : Continuous p) :
    sqInt μ p = ENNReal.ofReal (∫ z, ‖p z‖ ^ 2 ∂μ) := sorry

/-- The quadratic form of the Gram matrix. -/
theorem re_dotProduct_gram_mulVec {ι : Type*} [Fintype ι] {b : ι → E → 𝕜}
    (hb : ∀ i, Continuous (b i)) (hK : IsCompact K) (hμ : μ ∈ probOn K) (c : ι → 𝕜) :
    RCLike.re (star c ⬝ᵥ gram b μ *ᵥ c) = ∫ z, ‖∑ i, c i * b i z‖ ^ 2 ∂μ := sorry

/-- A measure is definite if and only if its Gram matrix is non-singular. -/
theorem isDefinite_iff_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K) (hμ : μ ∈ probOn K) (b : Module.Basis ι 𝕜 V) :
    IsDefinite V μ ↔ (gram (fun i ↦ (b i : E → 𝕜)) μ).det ≠ 0 := sorry

variable [FiniteDimensional 𝕜 V]

theorem exists_isPredictionPoly (hV : ∀ p ∈ V, Continuous p) (hK : IsCompact K)
    (hμ : μ ∈ probOn K) (h1 : ∃ p ∈ V, p z₀ = 1) : ∃ p, IsPredictionPoly V μ z₀ p := sorry

end Topology

end OptPred
