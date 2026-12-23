/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.Equivalence

/-!
# Section 3: measures on `n + 1` points

The Lagrange polynomials of `n + 1` points of `[-1, 1]`, the probability measures on these points,
the optimal weights (Lemma 3.1) and their prediction polynomial (Lemma 3.3).
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Polynomial

namespace OptPred

variable {n : ℕ} {z₀ : ℂ} {x : Fin (n + 1) → ℝ} {w : Fin (n + 1) → ℝ} {μ : Measure ℂ}

/-! ### Points of the segment -/

/-- The value `1` at `z₀` is taken by some polynomial of degree at most `n`. -/
theorem exists_mem_polyFun_eq_one (n : ℕ) (z₀ : ℂ) : ∃ p ∈ polyFun ℂ n, p z₀ = 1 :=
  ⟨fun _ ↦ 1, one_mem_polyFun n, rfl⟩

/-- A real number of modulus greater than `1` is not on the segment `[-1, 1]`. -/
theorem ofReal_notMem_seg {t : ℝ} (ht : 1 < |t|) : (t : ℂ) ∉ seg := by
  rintro ⟨s, hs, h⟩
  rw [Complex.ofReal_inj] at h
  exact ht.not_ge (h ▸ abs_le.mpr hs)

/-- The nodes lie in `[-1, 1]`. -/
theorem IsNodes.mem_Icc (hx : IsNodes x) (i : Fin (n + 1)) : x i ∈ Icc (-1 : ℝ) 1 :=
  ⟨hx.first ▸ hx.strictMono.monotone (Fin.zero_le i),
    hx.last ▸ hx.strictMono.monotone (Fin.le_last i)⟩

/-- A point outside the segment differs from all the points of `[-1, 1]`. -/
theorem ne_ofReal_of_notMem_seg (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hz₀ : z₀ ∉ seg) :
    ∀ i, z₀ ≠ x i := fun i h ↦ hz₀ ⟨x i, hx₁ i, h.symm⟩

/-- A probability measure on points of `[-1, 1]` is a probability measure on the segment. -/
theorem probOn_range_subset_probOn_seg (hx₁ : ∀ i, x i ∈ Icc (-1 : ℝ) 1) :
    probOn (range fun i ↦ (x i : ℂ)) ⊆ probOn seg := by
  intro ν hν
  refine ⟨hν.1, measure_mono_null (compl_subset_compl.2 ?_) hν.2⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, hx₁ i, rfl⟩

/-! ### The Lagrange polynomials -/

/-- Distinct real points are distinct complex points, in the form used by `Lagrange`. -/
theorem injOn_ofReal_nodes (hx : Function.Injective x) :
    InjOn (fun j ↦ (x j : ℂ)) (Finset.univ : Finset (Fin (n + 1))) :=
  (Complex.ofReal_injective.comp hx).injOn

/-- The product formula `ℓ_i(z) = ∏_{j ≠ i} (z - x_j)/(x_i - x_j)`. -/
theorem eval_ell_eq_prod (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (z : ℂ) :
    (ell x i).eval z = ∏ j ∈ Finset.univ.erase i, ((x i : ℂ) - x j)⁻¹ * (z - x j) := by
  simp [ell, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]

/-- `ℓ_i(x_j) = δ_{ij}`. -/
theorem ell_eval_node (hx : Function.Injective x) (i j : Fin (n + 1)) :
    (ell x i).eval (x j : ℂ) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (injOn_ofReal_nodes hx) (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne (v := fun j ↦ (x j : ℂ)) h (Finset.mem_univ j)

/-- The Lagrange polynomials of `n + 1` distinct points have degree `n`. -/
theorem natDegree_ell (hx : Function.Injective x) (i : Fin (n + 1)) :
    (ell x i).natDegree = n := by
  rw [ell, Lagrange.natDegree_basis (injOn_ofReal_nodes hx) (Finset.mem_univ i)]
  simp

/-- Lagrange interpolation at `n + 1` points in degree at most `n`. -/
theorem eq_sum_ell (hx : Function.Injective x) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ i, Polynomial.C (p.eval (x i : ℂ)) * ell x i := by
  have h : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp)
      (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate (injOn_ofReal_nodes hx) h]
  rw [Lagrange.interpolate_apply]
  rfl

/-- `ℓ_i` does not vanish outside the nodes. -/
theorem ell_eval_ne_zero (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (i : Fin (n + 1)) : (ell x i).eval z₀ ≠ 0 := by
  rw [ell, Lagrange.basis, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  have hij : (x i : ℂ) - x j ≠ 0 := by
    rw [sub_ne_zero, Ne, Complex.ofReal_inj, hx.eq_iff]
    exact (Finset.ne_of_mem_erase hj).symm
  simp [Lagrange.basisDivisor, hij, sub_eq_zero, hz₀ j]

/-- The Lebesgue function is positive outside the nodes. -/
theorem lebesgueFun_pos (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    0 < lebesgueFun x z₀ :=
  Finset.sum_pos (fun i _ ↦ norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)) Finset.univ_nonempty

/-- The polynomial `∑ sgn(ℓ_i(z₀)) ℓ_i` of Lemma 3.3 has degree at most `n`. -/
theorem natDegree_signPoly_le (hx : Function.Injective x) (z₀ : ℂ) :
    (signPoly x z₀).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_ell hx i).le

/-- At a node the polynomial of Lemma 3.3 is the sign of the corresponding `ℓ_i(z₀)`. -/
theorem signPoly_eval_node (hx : Function.Injective x) (z₀ : ℂ) (i : Fin (n + 1)) :
    (signPoly x z₀).eval (x i : ℂ) = csgn ((ell x i).eval z₀) := by
  rw [signPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp [ell_eval_node hx]
  · intro j _ hj
    simp [ell_eval_node hx, hj]
  · simp

/-- At `z₀` the polynomial of Lemma 3.3 takes the value `Λ(z₀)`. -/
theorem signPoly_eval_self (x : Fin (n + 1) → ℝ) (z₀ : ℂ) :
    (signPoly x z₀).eval z₀ = (lebesgueFun x z₀ : ℂ) := by
  rw [signPoly, Polynomial.eval_finsetSum, lebesgueFun, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, csgn]
  by_cases h : (ell x i).eval z₀ = 0
  · simp [h]
  · have : (‖(ell x i).eval z₀‖ : ℂ) ≠ 0 := by simpa using h
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one]

/-! ### Measures on the nodes -/

/-- The mass that `∑ w_i δ_{x_i}` gives to a measurable set. -/
theorem nodeMeasure_apply (x w : Fin (n + 1) → ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    nodeMeasure x w s = ∑ i, ENNReal.ofReal (w i) * s.indicator 1 (x i : ℂ) := by
  simp [nodeMeasure, Measure.dirac_apply' _ hs]

/-- The mass of the point `x_i` is `w_i`. -/
theorem nodeMeasure_singleton (hx : Function.Injective x) (w : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : nodeMeasure x w {(x i : ℂ)} = ENNReal.ofReal (w i) := by
  rw [nodeMeasure_apply _ _ (measurableSet_singleton _), Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hx.eq_iff, hj]
  · simp

/-- `∫ |p|² dμ = ∑ w_i |p(x_i)|²` for `μ = ∑ w_i δ_{x_i}`. -/
private theorem sqInt_nodeMeasure (x w : Fin (n + 1) → ℝ) (p : ℂ → ℂ) :
    sqInt (nodeMeasure x w) p = ∑ i, ENNReal.ofReal (w i) * ‖p (x i)‖ₑ ^ 2 := by
  simp [sqInt, nodeMeasure, lintegral_finsetSum_measure, lintegral_smul_measure]

/-- The set of the nodes is compact. -/
private theorem isCompact_nodes (x : Fin (n + 1) → ℝ) :
    IsCompact (range fun i ↦ (x i : ℂ)) := (finite_range _).isCompact

/-- The probability measures on the points `x_i` are the measures `∑ w_i δ_{x_i}`. -/
theorem eq_nodeMeasure (hx : Function.Injective x)
    (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
    μ = nodeMeasure x fun i ↦ μ.real {(x i : ℂ)} := by
  have := hμ.1
  have hinj : Function.Injective fun i ↦ (x i : ℂ) := Complex.ofReal_injective.comp hx
  have h1 : μ.restrict (range fun i ↦ (x i : ℂ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ.2)
  rw [← iUnion_singleton_eq_range, Measure.restrict_iUnion
    (fun i j hij ↦ by simpa using fun h ↦ hij (hinj h)) (fun i ↦ measurableSet_singleton _),
    Measure.sum_fintype] at h1
  conv_lhs => rw [← h1]
  simp [nodeMeasure, Measure.restrict_singleton]

/-- Non-negative weights of sum `1` give a probability measure on the points. -/
theorem nodeMeasure_mem_probOn (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    nodeMeasure x w ∈ probOn (range fun i ↦ (x i : ℂ)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [nodeMeasure_apply _ _ MeasurableSet.univ]
    simp [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hw₁]
  · rw [nodeMeasure_apply _ _ (finite_range _).measurableSet.compl]
    simp

/-- If `∑ w_i δ_{x_i}` is a probability measure and the `w_i` are non-negative, then `∑ w_i = 1`. -/
theorem sum_eq_one_of_nodeMeasure (hw : ∀ i, 0 ≤ w i)
    [IsProbabilityMeasure (nodeMeasure x w)] : ∑ i, w i = 1 := by
  have h : nodeMeasure x w univ = 1 := measure_univ
  rw [nodeMeasure_apply _ _ MeasurableSet.univ] at h
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, mul_one] at h
  rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, ENNReal.ofReal_eq_one] at h

/-! ### The variance -/

/-- Proof of Lemma 3.1: the functions `ℓ_i/√w_i` are an orthonormal basis. -/
theorem isOrthonormalBasis_ell (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x w) fun i z ↦ (ell x i).eval z / √(w i) := by
  have hsq : ∀ i, (√(w i) : ℂ) ≠ 0 := fun i ↦ by
    simpa using (Real.sqrt_pos.2 (hw i)).ne'
  constructor
  · refine le_antisymm (Submodule.span_le.2 ?_) fun f hf ↦ ?_
    · rintro _ ⟨i, rfl⟩
      refine mem_polyFun_iff.2 ⟨Polynomial.C ((√(w i) : ℂ)⁻¹) * ell x i,
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_ell hx i).le, ?_⟩
      funext z
      simp [div_eq_inv_mul]
    · obtain ⟨p, hp, rfl⟩ := mem_polyFun_iff.1 hf
      have e : (fun z ↦ p.eval z) =
          ∑ i, (p.eval (x i : ℂ) * √(w i)) • fun z ↦ (ell x i).eval z / (√(w i) : ℂ) := by
        funext z
        conv_lhs => rw [eq_sum_ell hx hp]
        rw [Polynomial.eval_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hsq i
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · ext i j
    have hint : ∀ f : ℂ → ℂ, ∫ z, f z ∂(nodeMeasure x w) = ∑ k, w k • f (x k) := by
      intro f
      rw [nodeMeasure, integral_finsetSum_measure fun k _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k).le]
    simp only [gram, Matrix.of_apply, hint, ell_eval_node hx]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        have h2 : (√(w i) : ℂ) * √(w i) = (w i : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hw i).le
        have := hsq i
        simp only [ite_true, Matrix.one_apply_eq, map_div₀, map_one, Complex.conj_ofReal,
          Complex.real_smul]
        field_simp
        rw [sq, h2]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

/-- (15) -/
theorem christoffel_nodeMeasure (hx : Function.Injective x) (hw : ∀ i, 0 < w i)
    (hw₁ : ∑ i, w i = 1) (z₀ : ℂ) :
    christoffel (polyFun ℂ n) (nodeMeasure x w) z₀ =
      ENNReal.ofReal (∑ i, ‖(ell x i).eval z₀‖ ^ 2 / w i) := by
  rw [(isOrthonormalBasis_ell hx hw).christoffel_eq (fun _ ↦ continuous_of_mem_polyFun)
    (isCompact_nodes x)
    (nodeMeasure_mem_probOn (fun i ↦ (hw i).le) hw₁)]
  congr 1
  rw [bergmanKernel, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hw i).le]

/-- The weights (14) are positive outside the nodes. -/
theorem optWeight_pos (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (i : Fin (n + 1)) : 0 < optWeight x z₀ i :=
  div_pos (norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)) (lebesgueFun_pos hx hz₀)

/-- The weights (14) have sum `1`. -/
theorem sum_optWeight (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    ∑ i, optWeight x z₀ i = 1 := by
  simp only [optWeight, ← Finset.sum_div]
  exact div_self (lebesgueFun_pos hx hz₀).ne'

/-- The weights (14) give a probability measure on the nodes. -/
theorem nodeMeasure_optWeight_mem_probOn (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    nodeMeasure x (optWeight x z₀) ∈ probOn (range fun i ↦ (x i : ℂ)) :=
  nodeMeasure_mem_probOn (fun i ↦ (optWeight_pos hx hz₀ i).le) (sum_optWeight hx hz₀)

/-- (16) -/
theorem christoffel_nodeMeasure_optWeight (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    christoffel (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ =
      ENNReal.ofReal (lebesgueFun x z₀ ^ 2) := by
  rw [christoffel_nodeMeasure hx (optWeight_pos hx hz₀) (sum_optWeight hx hz₀)]
  congr 1
  have hL := (lebesgueFun_pos hx hz₀).ne'
  have h : ∀ i, ‖(ell x i).eval z₀‖ ^ 2 / optWeight x z₀ i =
      lebesgueFun x z₀ * ‖(ell x i).eval z₀‖ := by
    intro i
    have := (norm_pos_iff.2 (ell_eval_ne_zero hx hz₀ i)).ne'
    rw [optWeight]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.mul_sum, sq]
  rfl

/-- The variance of any probability measure on the points is at least `Λ(z₀)²`, with equality only
for the weights (14). -/
private theorem le_christoffel_range (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    (hμ : μ ∈ probOn (range fun i ↦ (x i : ℂ))) :
    ENNReal.ofReal (lebesgueFun x z₀ ^ 2) ≤ christoffel (polyFun ℂ n) μ z₀ ∧
      (christoffel (polyFun ℂ n) μ z₀ ≤ ENNReal.ofReal (lebesgueFun x z₀ ^ 2) →
        μ = nodeMeasure x (optWeight x z₀)) := by
  set w : Fin (n + 1) → ℝ := fun i ↦ μ.real {(x i : ℂ)}
  have hμw : μ = nodeMeasure x w := eq_nodeMeasure hx hμ
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ measureReal_nonneg
  have hw₁ : ∑ i, w i = 1 := by
    have : IsProbabilityMeasure (nodeMeasure x w) := hμw ▸ hμ.1
    exact sum_eq_one_of_nodeMeasure (x := x) hw0
  rw [hμw]
  by_cases hpos : ∀ i, 0 < w i
  · have hL := lebesgueFun_pos hx hz₀
    set L := lebesgueFun x z₀ with hLdef
    have key : ∑ i, ‖(ell x i).eval z₀‖ ^ 2 / w i - L ^ 2 =
        ∑ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i := by
      have h : ∀ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i =
          ‖(ell x i).eval z₀‖ ^ 2 / w i - 2 * L * ‖(ell x i).eval z₀‖ + L ^ 2 * w i := by
        intro i
        have := (hpos i).ne'
        field_simp
        ring
      have hsum : ∑ i, ‖(ell x i).eval z₀‖ = L := rfl
      rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum, hw₁]
      ring
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i :=
      fun i _ ↦ div_nonneg (sq_nonneg _) (hw0 i)
    have hge := Finset.sum_nonneg hnn
    rw [christoffel_nodeMeasure hx hpos hw₁]
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun hle ↦ ?_⟩
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
    have h0 : ∑ i, (‖(ell x i).eval z₀‖ - L * w i) ^ 2 / w i = 0 := by linarith
    refine congrArg _ (funext fun i ↦ ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (hpos i).ne', sq_eq_zero_iff, sub_eq_zero] at h1
    rw [optWeight, ← hLdef, h1, mul_div_cancel_left₀ _ hL.ne']
  · obtain ⟨i, hi⟩ := not_forall.1 hpos
    have hwi : w i = 0 := le_antisymm (not_lt.1 hi) (hw0 i)
    have htop : christoffel (polyFun ℂ n) (nodeMeasure x w) z₀ = ∞ := by
      set q : ℂ[X] := Polynomial.C ((ell x i).eval z₀)⁻¹ * ell x i with hq
      have hqV : (fun z ↦ q.eval z) ∈ polyFun ℂ n := mem_polyFun_iff.2
        ⟨q, (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_ell hx i).le, rfl⟩
      have hq1 : q.eval z₀ = 1 := by
        simp [hq, ell_eval_ne_zero hx hz₀ i]
      have h0 : sqInt (nodeMeasure x w) (fun z ↦ q.eval z) = 0 := by
        rw [sqInt_nodeMeasure]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [hwi]
        · simp [hq, ell_eval_node hx, hij]
      refine top_unique ?_
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ polyFun ℂ n) ↦
        ⨆ _ : p z₀ = 1, (sqInt (nodeMeasure x w) p)⁻¹) (fun z ↦ q.eval z) hqV)
      refine le_trans ?_ (le_iSup _ hq1)
      rw [h0, ENNReal.inv_zero]
    rw [htop]
    exact ⟨le_top, fun h ↦ absurd (top_unique h) ENNReal.ofReal_ne_top⟩

/-- **Lemma 3.1** (Hoel–Levine): among the probability measures on the points `x_i` the one with the
weights (14) is the only one that minimizes the variance. -/
theorem isOptimalMeasure_range_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) :
    IsOptimalMeasure (polyFun ℂ n) (range fun i ↦ (x i : ℂ)) z₀ μ ↔
      μ = nodeMeasure x (optWeight x z₀) := by
  have hopt := nodeMeasure_optWeight_mem_probOn hx hz₀
  have hval := christoffel_nodeMeasure_optWeight hx hz₀
  constructor
  · intro h
    exact (le_christoffel_range hx hz₀ h.1).2 ((h.2 _ hopt).trans_eq hval)
  · rintro rfl
    exact ⟨hopt, fun ν hν ↦ hval.trans_le (le_christoffel_range hx hz₀ hν).1⟩

/-! ### The prediction polynomial -/

/-- The kernel of the measure with the weights (14), at `z₀`, is `Λ(z₀)` times the polynomial of
Lemma 3.3. -/
private theorem bergmanKernel_ell (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i) (z : ℂ) :
    bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z =
      lebesgueFun x z₀ * (signPoly x z₀).eval z := by
  rw [bergmanKernel, signPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw := optWeight_pos hx hz₀ i
  have h2 : (√(optWeight x z₀ i) : ℂ) * √(optWeight x z₀ i) =
      (‖(ell x i).eval z₀‖ : ℂ) / lebesgueFun x z₀ := by
    rw [← Complex.ofReal_div]
    exact_mod_cast Real.mul_self_sqrt hw.le
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, h2, Polynomial.eval_mul,
    Polynomial.eval_C, csgn]
  have h3 : (‖(ell x i).eval z₀‖ : ℂ) ≠ 0 := by simpa using ell_eval_ne_zero hx hz₀ i
  have h4 : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using (lebesgueFun_pos hx hz₀).ne'
  field_simp

/-- **Lemma 3.3.** With the normalization `p(z₀) = 1` the prediction polynomial of the measure with
optimal weights is `Λ(z₀)⁻¹ ∑ sgn(ℓ_i(z₀)) ℓ_i`. -/
theorem isPredictionPoly_nodeMeasure_iff (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {p : ℂ → ℂ} :
    IsPredictionPoly (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) z₀ p ↔
      p = fun z ↦ (signPoly x z₀).eval z / lebesgueFun x z₀ := by
  have hb := isOrthonormalBasis_ell hx (optWeight_pos hx hz₀)
  rw [hb.isPredictionPoly_iff (fun _ ↦ continuous_of_mem_polyFun) (isCompact_nodes x)
    (nodeMeasure_optWeight_mem_probOn hx hz₀) (exists_mem_polyFun_eq_one n z₀)]
  have hL : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using (lebesgueFun_pos hx hz₀).ne'
  have e : (fun z ↦ bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z /
      bergmanKernel (fun i z ↦ (ell x i).eval z / √(optWeight x z₀ i)) z₀ z₀) =
      fun z ↦ (signPoly x z₀).eval z / (lebesgueFun x z₀ : ℂ) := by
    funext z
    rw [bergmanKernel_ell hx hz₀, bergmanKernel_ell hx hz₀, signPoly_eval_self,
      mul_div_mul_left _ _ hL]
  rw [e]

/-- **Lemma 3.3**, with the normalization `K(z₀, z)/√K(z₀, z₀)` of Section 3. -/
theorem bergmanKernel_div_sqrt_eq (hx : Function.Injective x) (hz₀ : ∀ i, z₀ ≠ x i)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℂ → ℂ}
    (hq : IsOrthonormalBasis (polyFun ℂ n) (nodeMeasure x (optWeight x z₀)) q) (z : ℂ) :
    bergmanKernel q z₀ z / √(bergmanKernel q z₀ z₀).re = (signPoly x z₀).eval z := by
  have hμ := nodeMeasure_optWeight_mem_probOn hx hz₀
  have hL := lebesgueFun_pos hx hz₀
  have hL' : (lebesgueFun x z₀ : ℂ) ≠ 0 := by simpa using hL.ne'
  have hself : bergmanKernel q z₀ z₀ = (((bergmanKernel q z₀ z₀).re : ℝ) : ℂ) ∧
      0 ≤ (bergmanKernel q z₀ z₀).re := by
    have h : bergmanKernel q z₀ z₀ = ((∑ k, ‖q k z₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [bergmanKernel, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [h, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun k _ ↦ sq_nonneg _⟩
  have hre : (bergmanKernel q z₀ z₀).re = lebesgueFun x z₀ ^ 2 := by
    have h := (hq.christoffel_eq (fun _ ↦ continuous_of_mem_polyFun)
      (isCompact_nodes x) hμ z₀).symm.trans
      (christoffel_nodeMeasure_optWeight hx hz₀)
    exact (ENNReal.ofReal_eq_ofReal_iff hself.2 (sq_nonneg _)).1 h
  have hP := (hq.isPredictionPoly_iff (fun _ ↦ continuous_of_mem_polyFun) (isCompact_nodes x) hμ
    (exists_mem_polyFun_eq_one n z₀)).2 rfl
  have h := congrFun ((isPredictionPoly_nodeMeasure_iff hx hz₀).1 hP) z
  rw [hself.1, hre] at h
  rw [hre, Real.sqrt_sq hL.le]
  push_cast at h
  rw [div_eq_iff (pow_ne_zero 2 hL')] at h
  rw [h]
  field_simp

end OptPred
