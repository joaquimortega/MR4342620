/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalPrediction.QPoly

/-!
# Section 4: a purely imaginary point external to `[-1, 1]`

For `z₀ = ai` the polynomial of extremal growth is `Q_n`, up to a factor of modulus `1`, and the
support of the optimal measure is `±1` and the zeros of `R_{n-1}`.
-/

public section

open MeasureTheory Set Polynomial
open scoped ENNReal ComplexConjugate

namespace OptPred

variable {a : ℝ} {n : ℕ}

/-! ### The extremal polynomial and the optimal measure -/

/-- The points `x` are `±1` and the zeros of `R_{n-1}`. -/
@[expose] def IsRNodes (a : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  IsNodes x ∧ ∀ k, k ≠ 0 → k ≠ Fin.last n → (RPoly a (n - 1)).eval (x k) = 0

/-- `R_n` has `n` zeros, counted with multiplicity. -/
private lemma card_roots_RPoly (ha : 0 < a) (n : ℕ) : (RPoly a n).roots.card = n := by
  obtain ⟨y, -, -, h⟩ := exists_zeros_RPoly ha n
  simp [h]

/-- `R_n` has degree `n`. -/
private lemma natDegree_RPoly (ha : 0 < a) (n : ℕ) : (RPoly a n).natDegree = n :=
  le_antisymm (natDegree_RPoly_le a n) ((card_roots_RPoly ha n).symm.le.trans (card_roots' _))

/-- Points with `-1 = x_0` and `x_n = 1` exist only for `n ≥ 1`. -/
lemma IsNodes.one_le {x : Fin (n + 1) → ℝ} (hx : IsNodes x) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have h1 := hx.first
    have h2 := hx.last
    rw [show Fin.last 0 = 0 from rfl, h1] at h2
    norm_num at h2
  · exact h

/-- The indices are the two end points and the interior ones. -/
private lemma univ_eq_insert_Ioo :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (insert (Fin.last n) (Finset.Ioo 0 (Fin.last n))) := by
  ext k
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioo, true_iff,
    Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last]
  tauto

/-- An index different from both ends is an interior one. -/
private lemma mem_Ioo_of_ne {k : Fin (n + 1)} (h0 : k ≠ 0) (h1 : k ≠ Fin.last n) :
    k ∈ Finset.Ioo 0 (Fin.last n) :=
  Finset.mem_Ioo.2 ⟨Fin.pos_iff_ne_zero.2 h0, Fin.lt_last_iff_ne_last.2 h1⟩

/-- The zeros of `R_{n-1}` are the interior points. -/
private lemma IsRNodes.roots_eq {x : Fin (n + 1) → ℝ} (ha : 0 < a) (hx : IsRNodes a x) :
    (RPoly a (n - 1)).roots = (Finset.Ioo 0 (Fin.last n)).val.map x := by
  symm
  refine Multiset.eq_of_le_of_card_le ?_ ?_
  · refine (Multiset.le_iff_subset
      ((Finset.Ioo 0 (Fin.last n)).nodup.map hx.1.strictMono.injective)).2 fun t ht ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 ht
    have hk' := Finset.mem_Ioo.1 (show k ∈ Finset.Ioo 0 (Fin.last n) from hk)
    exact (mem_roots (RPoly_ne_zero ha _)).2 (hx.2 k hk'.1.ne' hk'.2.ne)
  · rw [Multiset.card_map, card_roots_RPoly ha, Finset.card_val, Fin.card_Ioo]
    simp

/-- The set of points is `±1` and the zeros of `R_{n-1}`. -/
private lemma IsRNodes.range_eq {x : Fin (n + 1) → ℝ} (ha : 0 < a) (hx : IsRNodes a x) :
    range x = insert (-1) (insert 1 {t | t ∈ (RPoly a (n - 1)).roots}) := by
  have h : range x = x '' ↑(Finset.univ : Finset (Fin (n + 1))) := by simp
  rw [h, univ_eq_insert_Ioo]
  simp only [Finset.coe_insert, image_insert_eq, hx.1.first, hx.1.last, hx.roots_eq ha]
  congr 2
  ext t
  simp

/-- The points exist, and each interior one lies between two consecutive zeros
of the Chebyshev polynomial `sin(mθ)`. -/
private lemma exists_isRNodes (ha : 0 < a) (m : ℕ) :
    ∃ x : Fin (m + 1 + 1) → ℝ, IsRNodes a x ∧ ∀ k, k ≠ 0 → k ≠ Fin.last (m + 1) →
      x k ∈ Ioo (Real.cos (((m - k : ℕ) + 1) * Real.pi / m))
        (Real.cos ((m - k : ℕ) * Real.pi / m)) := by
  obtain ⟨y, hy, hanti, hr⟩ := exists_zeros_RPoly ha m
  have hy1 : ∀ i, -1 < y i ∧ y i < 1 := fun i ↦
    ⟨(Real.neg_one_le_cos _).trans_lt (hy i).1, (hy i).2.trans_le (Real.cos_le_one _)⟩
  have hidx : ∀ k : Fin (m + 1 + 1), k ≠ 0 → k ≠ Fin.last (m + 1) → m - (k : ℕ) < m := by
    intro k h0 h1
    rw [Ne, Fin.ext_iff, Fin.val_zero] at h0
    rw [Ne, Fin.ext_iff, Fin.val_last] at h1
    have := k.isLt
    omega
  let x : Fin (m + 1 + 1) → ℝ := fun k ↦
    if h0 : k = 0 then -1 else if h1 : k = Fin.last (m + 1) then 1
    else y ⟨m - k, hidx k h0 h1⟩
  have x0 : x 0 = -1 := by simp [x]
  have x1 : x (Fin.last (m + 1)) = 1 := by simp [x, Fin.last_pos.ne']
  have xi : ∀ k (h0 : k ≠ 0) (h1 : k ≠ Fin.last (m + 1)), x k = y ⟨m - k, hidx k h0 h1⟩ :=
    fun k h0 h1 ↦ by simp [x, h0, h1]
  refine ⟨x, ⟨⟨?_, x0, x1⟩, ?_⟩, fun k h0 h1 ↦ ?_⟩
  · intro k l hkl
    have hk1 : k ≠ Fin.last (m + 1) := (hkl.trans_le (Fin.le_last l)).ne
    have hl0 : l ≠ 0 := ((Fin.zero_le k).trans_lt hkl).ne'
    by_cases hk0 : k = 0
    · rw [hk0, x0]
      by_cases hl1 : l = Fin.last (m + 1)
      · rw [hl1, x1]
        norm_num
      · rw [xi l hl0 hl1]
        exact (hy1 _).1
    by_cases hl1 : l = Fin.last (m + 1)
    · rw [hl1, x1, xi k hk0 hk1]
      exact (hy1 _).2
    rw [xi k hk0 hk1, xi l hl0 hl1]
    refine hanti (Fin.mk_lt_mk.2 ?_)
    have h2 := hidx l hl0 hl1
    have h3 := hidx k hk0 hk1
    rw [Fin.lt_def] at hkl
    rw [Fin.ext_iff, Fin.val_last] at hl1
    have := l.isLt
    omega
  · intro k h0 h1
    change (RPoly a m).eval (x k) = 0
    rw [xi k h0 h1]
    have h : y ⟨m - k, hidx k h0 h1⟩ ∈ (RPoly a m).roots := by
      rw [hr]
      exact Multiset.mem_map_of_mem y (Finset.mem_univ_val _)
    exact (mem_roots'.1 h).2
  · rw [xi k h0 h1]
    exact hy ⟨m - k, hidx k h0 h1⟩

/-- There is exactly one choice of points `±1` and the zeros of `R_{n-1}`. -/
theorem existsUnique_isRNodes (ha : 0 < a) (hn : 1 ≤ n) :
    ∃! x : Fin (n + 1) → ℝ, IsRNodes a x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x, hx, -⟩ := exists_isRNodes ha m
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  refine (StrictMono.range_inj_of_wellFoundedLT hx'.1.strictMono hx.1.strictMono).1 ?_
  rw [hx'.range_eq ha, hx.range_eq ha]

variable {x : Fin (n + 1) → ℝ}

/-- p. 444: for `n ≥ 3` the support of the optimal measure depends on the point `ai`. -/
theorem IsRNodes.eq_of_isRNodes {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ n)
    (hx : IsRNodes a x) (hx' : IsRNodes b x) : a = b := by
  by_contra hab
  have z : ∀ k, k ≠ 0 → k ≠ Fin.last n → x k = 0 := by
    intro k h0 h1
    have e1 := hx.2 k h0 h1
    have e2 := hx'.2 k h0 h1
    rw [RPoly_eq] at e1 e2
    have sa : 0 < √(a ^ 2 + 1) := by positivity
    have sb : 0 < √(b ^ 2 + 1) := by positivity
    have qa : √(a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have qb : √(b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have P := congrArg (Polynomial.eval (x k)) (chebyshev_pell (R := ℝ) ((n - 1 : ℕ) : ℤ))
    simp only [eval_mul, eval_C, eval_add, eval_X, mul_eq_zero, inv_eq_zero, sa.ne', sb.ne',
      false_or, eval_sub, eval_pow, eval_one] at e1 e2 P
    set u := eval (x k) (Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ) - 1))
    set t := eval (x k) (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ))
    have d : a * √(b ^ 2 + 1) - b * √(a ^ 2 + 1) ≠ 0 := by
      intro hd
      have : (a * √(b ^ 2 + 1)) ^ 2 = (b * √(a ^ 2 + 1)) ^ 2 := by rw [sub_eq_zero.1 hd]
      rw [mul_pow, mul_pow, qa, qb] at this
      exact hab ((sq_eq_sq₀ ha.le hb.le).1 (by linarith))
    have ht : t = 0 := by
      have : (a * √(b ^ 2 + 1) - b * √(a ^ 2 + 1)) * t = 0 := by
        linear_combination √(b ^ 2 + 1) * e1 - √(a ^ 2 + 1) * e2
      exact (mul_eq_zero.1 this).resolve_left d
    rw [ht] at e1 P
    have : x k * u = 0 := by
      have : √(a ^ 2 + 1) * (x k * u) = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left sa.ne'
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · rw [h] at P
      norm_num at P
  have h1 := z ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
  have h2 := z ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
  have := hx.1.strictMono
    (show (⟨1, by omega⟩ : Fin (n + 1)) < ⟨2, by omega⟩ by simp [Fin.lt_def])
  linarith

/-- All points but the last are less than `1`. -/
private lemma IsRNodes.lt_one {x : Fin (n + 1) → ℝ} (hx : IsRNodes a x) {k : Fin (n + 1)}
    (hk : k ≠ Fin.last n) : x k < 1 :=
  hx.1.last ▸ hx.1.strictMono (lt_of_le_of_ne (Fin.le_last k) hk)

/-- All points but the first are greater than `-1`. -/
private lemma IsRNodes.neg_one_lt {x : Fin (n + 1) → ℝ} (hx : IsRNodes a x) {k : Fin (n + 1)}
    (hk : k ≠ 0) : -1 < x k :=
  hx.1.first ▸ hx.1.strictMono (lt_of_le_of_ne (Fin.zero_le k) hk.symm)

/-- `R_{n-1}` is a positive multiple of the product over the interior points. -/
private lemma IsRNodes.exists_eq_prod {x : Fin (n + 1) → ℝ} (ha : 0 < a) (hx : IsRNodes a x) :
    ∃ c : ℝ, 0 < c ∧ RPoly a (n - 1) = C c * ∏ j ∈ Finset.Ioo 0 (Fin.last n), (X - C (x j)) := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := RPoly a (n - 1))
    (by rw [card_roots_RPoly ha, natDegree_RPoly ha])
  rw [hx.roots_eq ha, Multiset.map_map] at h
  have h' : RPoly a (n - 1) =
      C (RPoly a (n - 1)).leadingCoeff * ∏ j ∈ Finset.Ioo 0 (Fin.last n), (X - C (x j)) :=
    h.symm
  refine ⟨_, ?_, h'⟩
  have h1 := eval_one_RPoly_pos ha (n - 1)
  rw [h', eval_mul, eval_C, eval_prod] at h1
  refine pos_of_mul_pos_left h1 (Finset.prod_nonneg fun j hj ↦ ?_)
  rw [eval_sub, eval_X, eval_C, sub_nonneg]
  exact (hx.lt_one (Finset.mem_Ioo.1 hj).2.ne).le

/-- The derivative of `c ∏ (X - v_j)` at one of the points `v_i`. -/
private lemma eval_derivative_C_mul_prod {ι R : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {i : ι} (c : R) (v : ι → R) (hi : i ∈ s) :
    (derivative (C c * ∏ j ∈ s, (X - C (v j)))).eval (v i) = c * ∏ j ∈ s.erase i, (v i - v j) := by
  rw [derivative_C_mul, eval_mul, eval_C, ← Lagrange.nodal_eq,
    Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]

/-- p. 451: the signs of `R'_{n-1}` at its zeros. -/
theorem IsRNodes.sign_derivative (ha : 0 < a) (hx : IsRNodes a x) {k : Fin (n + 1)} (hk : k ≠ 0)
    (hk' : k ≠ Fin.last n) : 0 < (-1) ^ (n - 1 - (k : ℕ)) *
      (derivative (RPoly a (n - 1))).eval (x k) := by
  obtain ⟨c, hc, hR⟩ := hx.exists_eq_prod ha
  have hk2 := mem_Ioo_of_ne hk hk'
  have hd : (derivative (RPoly a (n - 1))).eval (x k) =
      c * ∏ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k, (x k - x j) := by
    rw [hR, eval_derivative_C_mul_prod c x hk2]
  have hfilter : ((Finset.Ioo 0 (Fin.last n)).erase k).filter (k < ·) =
      Finset.Ioo k (Fin.last n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨-, -, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.ne', (Fin.zero_le k).trans_lt h1, h2⟩, h1⟩
  have hprod : ∏ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k, (x k - x j) =
      (-1) ^ (n - 1 - (k : ℕ)) * ∏ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k, |x k - x j| := by
    have h : ∀ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k,
        x k - x j = (if k < j then -1 else 1) * |x k - x j| := by
      intro j hj
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · rw [ite_eq_right h.asymm, one_mul, abs_of_pos (sub_pos.2 (hx.1.strictMono h))]
      · rw [ite_eq_left h, abs_of_neg (sub_neg.2 (hx.1.strictMono h))]
        ring
    rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, hfilter, Fin.card_Ioo, Fin.val_last,
      show n - (k : ℕ) - 1 = n - 1 - k by omega]
  have hpos : 0 < ∏ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k, |x k - x j| := by
    refine Finset.prod_pos fun j hj ↦ abs_pos.2 (sub_ne_zero.2 fun h ↦ ?_)
    exact Finset.ne_of_mem_erase hj (hx.1.strictMono.injective h).symm
  have h2 : (-1 : ℝ) ^ (n - 1 - (k : ℕ)) * (-1) ^ (n - 1 - (k : ℕ)) = 1 := by
    rw [← mul_pow]
    simp
  rw [hd, hprod]
  refine lt_of_lt_of_eq (mul_pos hc hpos) ?_
  linear_combination -(c * ∏ j ∈ (Finset.Ioo 0 (Fin.last n)).erase k, |x k - x j|) * h2

/-- p. 451: the signs of `U_{n-2}` at the zeros of `R_{n-1}`. -/
theorem IsRNodes.sign_U (ha : 0 < a) (hx : IsRNodes a x) {k : Fin (n + 1)} (hk : k ≠ 0)
    (hk' : k ≠ Fin.last n) : 0 < (-1) ^ (n - 1 - (k : ℕ)) *
      (Chebyshev.U ℝ (n - 2)).eval (x k) := by
  have hn1 := hx.1.one_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  obtain ⟨x', hx', hmem⟩ := exists_isRNodes ha m
  obtain rfl : x = x' := (existsUnique_isRNodes ha hn1).unique hx hx'
  have h := hmem k hk hk'
  rw [Nat.add_sub_cancel]
  have hkm : 0 < (k : ℕ) ∧ (k : ℕ) ≤ m := by
    rw [Ne, Fin.ext_iff, Fin.val_zero] at hk
    rw [Ne, Fin.ext_iff, Fin.val_last] at hk'
    have := k.isLt
    omega
  set i := m - (k : ℕ)
  have him : i + 1 ≤ m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbound : ∀ j : ℕ, j ≤ m → (j : ℝ) * Real.pi / m ∈ Icc 0 Real.pi := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) Real.pi_pos.le
  have h1 := hx.neg_one_lt hk
  have h2 := hx.lt_one hk'
  set θ := Real.arccos (x k) with hθ
  have hcos : Real.cos θ = x k := Real.cos_arccos h1.le h2.le
  have hθmem : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsin : 0 < Real.sin θ := by
    rw [hθ, Real.sin_arccos]
    exact Real.sqrt_pos.2 (by nlinarith)
  rw [← hcos] at h
  have hlo : (i : ℝ) * Real.pi / m < θ :=
    (Real.strictAntiOn_cos.lt_iff_gt hθmem (hbound i (by omega))).1 h.2
  have hhi : θ < ((i : ℝ) + 1) * Real.pi / m := by
    have hb := hbound (i + 1) him
    rw [Nat.cast_add, Nat.cast_one] at hb
    exact (Real.strictAntiOn_cos.lt_iff_gt hb hθmem).1 h.1
  rw [div_lt_iff₀ hm] at hlo
  rw [lt_div_iff₀ hm] at hhi
  have hs : 0 < Real.sin (θ * m - i * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hU := Chebyshev.U_real_cos θ ((m : ℤ) - 1)
  rw [show ((((m : ℤ) - 1 : ℤ)) : ℝ) + 1 = m by push_cast; ring,
    show (m : ℝ) * θ = (θ * m - i * Real.pi) + i * Real.pi by ring,
    Real.sin_add_nat_mul_pi, hcos] at hU
  rw [show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring]
  refine pos_of_mul_pos_left ?_ hsin.le
  have h4 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by
    rw [← mul_pow]
    simp
  rw [mul_assoc, hU, ← mul_assoc, h4, one_mul]
  exact hs

/-- `csgn` is multiplicative. -/
private lemma csgn_mul (u v : ℂ) : csgn (u * v) = csgn u * csgn v := by
  simp only [csgn, map_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

/-- The sign of a positive real number is `1`. -/
private lemma csgn_ofReal_of_pos {r : ℝ} (hr : 0 < r) : csgn r = 1 := by
  rw [csgn, Complex.conj_ofReal, Complex.norm_of_nonneg hr.le, div_self]
  exact_mod_cast hr.ne'

/-- `csgn (i^m) = (-i)^m`. -/
private lemma csgn_I_pow (m : ℕ) : csgn (Complex.I ^ m) = (-Complex.I) ^ m := by
  simp [csgn]

/-- `csgn ((-1)^m) = (-1)^m`. -/
private lemma csgn_neg_one_pow (m : ℕ) : csgn ((-1) ^ m) = (-1) ^ m := by
  simp [csgn]

/-- `csgn (1/v) = v / |v|`. -/
private lemma csgn_inv (v : ℂ) : csgn v⁻¹ = v / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [csgn]
  have h : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hv).ne'
  have h' : (starRingEnd ℂ) v ≠ 0 := by simpa using hv
  rw [csgn, map_inv₀, norm_inv, Complex.ofReal_inv, div_inv_eq_mul, inv_mul_eq_div,
    div_eq_div_iff h' h, Complex.mul_conj']
  ring

/-- A positive real factor does not change the sign, and `i^m` gives `(-i)^m`. -/
private lemma csgn_I_pow_mul (m : ℕ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    csgn (Complex.I ^ m * r * w) = (-Complex.I) ^ m * csgn w := by
  rw [csgn_mul, csgn_mul, csgn_I_pow, csgn_ofReal_of_pos hr, mul_one]

/-- The value at a complex point of a real polynomial given by its zeros. -/
private lemma eval_RPoly_prod {s : Finset (Fin (n + 1))} (c : ℝ) (x : Fin (n + 1) → ℝ) (z : ℂ) :
    ((C c * ∏ j ∈ s, (X - C (x j))).map (algebraMap ℝ ℂ)).eval z =
      c * ∏ j ∈ s, (z - x j) := by
  simp [Polynomial.map_prod, eval_prod]

/-- The sign of `ℓ_0(ai)`, p. 450. -/
private lemma csgn_ell_zero (ha : 0 < a) (m : ℕ) {x : Fin (m + 1 + 1) → ℝ} (hx : IsRNodes a x) :
    csgn ((ell x 0).eval (a * Complex.I)) =
      (-Complex.I) ^ m * (-1) ^ m * ((1 + a * Complex.I) / √(a ^ 2 + 1)) := by
  obtain ⟨c, hc, hR⟩ := hx.exists_eq_prod ha
  rw [Nat.add_sub_cancel] at hR
  have hsplit : Finset.univ.erase (0 : Fin (m + 1 + 1)) =
      insert (Fin.last (m + 1)) (Finset.Ioo 0 (Fin.last (m + 1))) := by
    conv_lhs => arg 1; rw [univ_eq_insert_Ioo]
    exact Finset.erase_insert (by simp [Fin.last_pos.ne])
  have hsign : 0 < (-1) ^ m * (RPoly a m).eval (-1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, one_mul, RPoly, eval_C]
      positivity
    have h := neg_one_pow_mul_eval_RPoly_cos_pos ha hm le_rfl
    rwa [show (m : ℝ) * Real.pi / m = Real.pi by field_simp, Real.cos_pi] at h
  set v := (RPoly a m).eval (-1) with hv
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hsign
  have hvprod : (v : ℂ) = c * ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (-1 - (x j : ℂ)) := by
    rw [hv, hR, eval_mul, eval_C, eval_prod]
    push_cast
    simp
  have hz := eval_RPoly_mul_I a m
  rw [hR, eval_RPoly_prod] at hz
  have key : (ell x 0).eval (a * Complex.I) =
      Complex.I ^ m * ((a / √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ m /
        (2 * ((-1) ^ m * v)) : ℝ) : ℂ) * ((-1) ^ m * (1 - a * Complex.I)) := by
    have h1 : (-1 - 1 : ℂ) = -2 := by ring
    rw [eval_ell_eq_prod, hsplit, Finset.prod_insert (by simp), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, hx.1.first, hx.1.last, Complex.ofReal_neg, Complex.ofReal_one, h1]
    have hprod0 : ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (-1 - (x j : ℂ)) = v / c := by
      rw [hvprod, mul_div_cancel_left₀]
      exact_mod_cast hc.ne'
    have hprodz : ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (a * Complex.I - (x j : ℂ)) =
        Complex.I ^ m * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ m / c := by
      rw [← hz, mul_div_cancel_left₀]
      exact_mod_cast hc.ne'
    rw [hprod0, hprodz]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv0
    have hs : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp
    ring
  have hpos : 0 < a / √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ m / (2 * ((-1) ^ m * v)) := by
    positivity
  rw [key, csgn_I_pow_mul m hpos, csgn_mul, csgn_neg_one_pow, ← mul_assoc]
  congr 1
  rw [csgn, map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
    norm_one_sub_ofReal_mul_I]
  ring

/-- The sign of `ℓ_n(ai)`, p. 450. -/
private lemma csgn_ell_last (ha : 0 < a) (m : ℕ) {x : Fin (m + 1 + 1) → ℝ} (hx : IsRNodes a x) :
    csgn ((ell x (Fin.last (m + 1))).eval (a * Complex.I)) =
      (-Complex.I) ^ m * ((1 - a * Complex.I) / √(a ^ 2 + 1)) := by
  obtain ⟨c, hc, hR⟩ := hx.exists_eq_prod ha
  rw [Nat.add_sub_cancel] at hR
  have hsplit : Finset.univ.erase (Fin.last (m + 1)) =
      insert 0 (Finset.Ioo 0 (Fin.last (m + 1))) := by
    conv_lhs => arg 1; rw [univ_eq_insert_Ioo, Finset.insert_comm]
    exact Finset.erase_insert (by simp [Fin.last_pos.ne'])
  have hsign := eval_one_RPoly_pos ha m
  set v := (RPoly a m).eval 1 with hv
  have hvprod : (v : ℂ) = c * ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (1 - (x j : ℂ)) := by
    rw [hv, hR, eval_mul, eval_C, eval_prod]
    push_cast
    simp
  have hz := eval_RPoly_mul_I a m
  rw [hR, eval_RPoly_prod] at hz
  have key : (ell x (Fin.last (m + 1))).eval (a * Complex.I) =
      Complex.I ^ m * ((a / √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ m / (2 * v) : ℝ) : ℂ) *
        (1 + a * Complex.I) := by
    have h1 : (1 - -1 : ℂ) = 2 := by ring
    rw [eval_ell_eq_prod, hsplit, Finset.prod_insert (by simp), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, hx.1.first, hx.1.last, Complex.ofReal_neg, Complex.ofReal_one, h1]
    have hprod1 : ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (1 - (x j : ℂ)) = v / c := by
      rw [hvprod, mul_div_cancel_left₀]
      exact_mod_cast hc.ne'
    have hprodz : ∏ j ∈ Finset.Ioo 0 (Fin.last (m + 1)), (a * Complex.I - (x j : ℂ)) =
        Complex.I ^ m * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ m / c := by
      rw [← hz, mul_div_cancel_left₀]
      exact_mod_cast hc.ne'
    rw [hprod1, hprodz]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hsign.ne'
    have hs : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast
    field_simp
    ring
  have hpos : 0 < a / √(a ^ 2 + 1) * (a + √(a ^ 2 + 1)) ^ m / (2 * v) := by
    positivity
  rw [key, csgn_I_pow_mul m hpos]
  congr 1
  rw [csgn, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
    norm_one_add_ofReal_mul_I]
  ring

/-- The sign of `ℓ_k(ai)` for an interior point `x_k`, p. 451. -/
private lemma csgn_ell_inner (ha : 0 < a) (m : ℕ) {x : Fin (m + 1 + 1) → ℝ} (hx : IsRNodes a x)
    {k : Fin (m + 1 + 1)} (hk : k ≠ 0) (hk' : k ≠ Fin.last (m + 1)) :
    csgn ((ell x k).eval (a * Complex.I)) = (-Complex.I) ^ m * (-1) ^ (m - (k : ℕ)) *
      ((a * Complex.I - x k) / ‖a * Complex.I - (x k : ℂ)‖) := by
  obtain ⟨c, hc, hR⟩ := hx.exists_eq_prod ha
  have hd := hx.sign_derivative ha hk hk'
  rw [Nat.add_sub_cancel] at hR hd
  have hk2 := mem_Ioo_of_ne hk hk'
  have hsplit : Finset.univ.erase k = insert 0 (insert (Fin.last (m + 1))
      ((Finset.Ioo 0 (Fin.last (m + 1))).erase k)) := by
    rw [univ_eq_insert_Ioo, Finset.erase_insert_of_ne hk.symm,
      Finset.erase_insert_of_ne hk'.symm]
  set v := (derivative (RPoly a m)).eval (x k) with hv
  set w := (-1 : ℝ) ^ (m - (k : ℕ)) * v with hw
  have hv0 : v ≠ 0 := fun h ↦ by simp [hw, h] at hd
  have hvprod : (v : ℂ) =
      c * ∏ j ∈ (Finset.Ioo 0 (Fin.last (m + 1))).erase k, ((x k : ℂ) - x j) := by
    rw [hv, hR, eval_derivative_C_mul_prod c x hk2]
    push_cast
    rfl
  have hz := eval_RPoly_mul_I a m
  rw [hR, eval_RPoly_prod, ← Finset.mul_prod_erase _ _ hk2] at hz
  have hzx : a * Complex.I - (x k : ℂ) ≠ 0 := by
    intro h
    exact ha.ne' (by simpa using congrArg Complex.im h)
  have h1 := hx.neg_one_lt hk
  have h2 := hx.lt_one hk'
  have hx1 : (x k : ℂ) - -1 ≠ 0 := by
    rw [sub_neg_eq_add]
    exact_mod_cast (show x k + 1 ≠ 0 by linarith)
  have hx2 : (x k : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast h2.ne
  have h3 : 0 < 1 - x k ^ 2 := by nlinarith
  have key : (ell x k).eval (a * Complex.I) = Complex.I ^ m *
      ((√(a ^ 2 + 1) ^ 2 * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ m /
        ((1 - x k ^ 2) * w) : ℝ) : ℂ) *
      ((-1) ^ (m - (k : ℕ)) * (a * Complex.I - x k)⁻¹) := by
    rw [eval_ell_eq_prod, hsplit, Finset.prod_insert (by simp [Fin.last_pos.ne]),
      Finset.prod_insert (by simp), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, hx.1.first, hx.1.last, Complex.ofReal_neg, Complex.ofReal_one]
    have hprodk : ∏ j ∈ (Finset.Ioo 0 (Fin.last (m + 1))).erase k, ((x k : ℂ) - x j) = v / c := by
      rw [hvprod, mul_div_cancel_left₀]
      exact_mod_cast hc.ne'
    have hprodz : ∏ j ∈ (Finset.Ioo 0 (Fin.last (m + 1))).erase k, (a * Complex.I - (x j : ℂ)) =
        Complex.I ^ m * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ m /
          (c * (a * Complex.I - x k)) := by
      rw [← hz, ← mul_assoc, mul_div_cancel_left₀]
      exact mul_ne_zero (by exact_mod_cast hc.ne') hzx
    rw [hprodk, hprodz, hw]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv0
    have hs : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h4 : (-1 : ℂ) ^ (m - (k : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5 : (1 - (x k : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h3.ne'
    have h7 : (a * Complex.I - 1) * (a * Complex.I - -1) = -(√(a ^ 2 + 1) : ℂ) ^ 2 := by
      linear_combination (a : ℂ) ^ 2 * Complex.I_sq + ofReal_sqrt_sq_add_one_sq a
    push_cast
    field_simp
    linear_combination ((a + √(a ^ 2 + 1) : ℂ) ^ m * (1 - (x k : ℂ) ^ 2)) * h7
  have hpos : 0 < √(a ^ 2 + 1) ^ 2 * (a / √(a ^ 2 + 1)) * (a + √(a ^ 2 + 1)) ^ m /
      ((1 - x k ^ 2) * w) := by
    positivity
  rw [key, csgn_I_pow_mul m hpos, csgn_mul, csgn_neg_one_pow, csgn_inv, ← mul_assoc]

/-- Proof of Proposition 4.8: the values of `Q_n` at the points of the support. -/
theorem IsRNodes.eval_QPoly (ha : 0 < a) (hx : IsRNodes a x) (k : Fin (n + 1)) :
    (QPoly a n).eval (x k : ℂ) = -Complex.I ^ n * csgn ((ell x k).eval (a * Complex.I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx.1.one_le
  have e1 : (((m + 1 : ℕ)) : ℤ) - 1 = m := by push_cast; ring
  have e2 : (((m + 1 : ℕ)) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
  have hs : (√(a ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hII : Complex.I ^ m * (-Complex.I) ^ m = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [eval_QPoly_ofReal a (by omega), e1, e2, pow_succ Complex.I]
  by_cases h0 : k = 0
  · rw [h0, csgn_ell_zero ha m hx, hx.1.first, Chebyshev.T_eval_neg_one,
      Int.cast_negOnePow_natCast]
    push_cast
    field_simp
    linear_combination ((-1) ^ m * (1 + a * Complex.I) * Complex.I * (-1 : ℂ) ^ 0) * hII +
      (-1 : ℂ) ^ m * (a : ℂ) * Complex.I_sq
  by_cases h1 : k = Fin.last (m + 1)
  · rw [h1, csgn_ell_last ha m hx, hx.1.last, Chebyshev.T_eval_one]
    push_cast
    field_simp
    linear_combination ((1 - a * Complex.I) * Complex.I) * hII - (a : ℂ) * Complex.I_sq
  rw [csgn_ell_inner ha m hx h0 h1]
  set t := x k with ht
  set T := (Chebyshev.T ℝ m).eval t with hT
  set U := (Chebyshev.U ℝ (m - 1)).eval t with hU
  have hR : √(a ^ 2 + 1) * t * U + a * T = 0 := by
    have h := hx.2 k h0 h1
    rw [Nat.add_sub_cancel, eval_RPoly, ← ht, ← hU, ← hT] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (by positivity))
  have hRc : (√(a ^ 2 + 1) : ℂ) * t * U + a * T = 0 := by exact_mod_cast hR
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hQ : (√(a ^ 2 + 1) : ℂ)⁻¹ * (-((a : ℂ) * t + Complex.I) * T +
      √(a ^ 2 + 1) * (1 - (t : ℂ) ^ 2) * U) = U * (a + t * Complex.I) / a := by
    field_simp
    linear_combination (-((a : ℂ) * t) - Complex.I) * hRc
  have hnorm : ‖(U : ℂ) * (a + t * Complex.I) / a‖ = 1 := by
    have h := norm_sq_QPoly_sub a (n := m + 1) (by omega) t
    rw [eval_QPoly_ofReal a (by omega), e1, e2, ← hU, ← hT, hQ,
      hx.2 k h0 h1] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linear_combination h)
  have hw : ‖a * Complex.I - (t : ℂ)‖ = ‖(a : ℂ) + t * Complex.I‖ := by
    rw [show a * Complex.I - (t : ℂ) = Complex.I * (a + t * Complex.I) by
      linear_combination -(t : ℂ) * Complex.I_sq, norm_mul, Complex.norm_I, one_mul]
  have hUsign : 0 < (-1) ^ (m - (k : ℕ)) * U := by
    have h := hx.sign_U ha h0 h1
    rwa [e2, Nat.add_sub_cancel] at h
  set V := (-1 : ℝ) ^ (m - (k : ℕ)) * U with hV
  have h5 : ((-1 : ℝ) ^ (m - (k : ℕ))) * (-1) ^ (m - (k : ℕ)) = 1 := by rw [← mul_pow]; simp
  have hUV : (U : ℂ) = (-1) ^ (m - (k : ℕ)) * V := by
    have : U = (-1) ^ (m - (k : ℕ)) * V := by
      rw [hV, ← mul_assoc, h5, one_mul]
    exact_mod_cast this
  have hVn : V * ‖(a : ℂ) + t * Complex.I‖ = a := by
    have hUV' : ‖(U : ℂ)‖ = V := by
      rw [hUV, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_of_nonneg hUsign.le]
    rw [norm_div, norm_mul, hUV', Complex.norm_of_nonneg ha.le, div_eq_one_iff_eq ha.ne'] at hnorm
    exact hnorm
  have hne : (‖(a : ℂ) + t * Complex.I‖ : ℂ) ≠ 0 := by
    have : ‖(a : ℂ) + t * Complex.I‖ ≠ 0 := fun h ↦ ha.ne (by rw [← hVn, h, mul_zero])
    exact_mod_cast this
  have hVc : (V : ℂ) * ‖(a : ℂ) + t * Complex.I‖ = a := by exact_mod_cast hVn
  rw [hQ, hw, hUV]
  field_simp
  linear_combination (a + t * Complex.I) * hVc +
    (a : ℂ) * (a * Complex.I - t) * Complex.I * hII +
    (a : ℂ) * a * Complex.I_sq

/-- **Proposition 4.8**: `Q_n = -iⁿ P_n` for the polynomial `P_n` of Lemma 3.3. -/
theorem IsRNodes.QPoly_eq (ha : 0 < a) (hx : IsRNodes a x) :
    QPoly a n = C (-Complex.I ^ n) * signPoly x (a * Complex.I) := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun k ↦ (x k : ℂ))
    (fun k l h ↦ hx.1.strictMono.injective (Complex.ofReal_injective h)) (fun k ↦ ?_) ?_
  · rw [hx.eval_QPoly ha, eval_mul, eval_C, signPoly_eval_node hx.1.strictMono.injective]
  · rw [Fintype.card_fin]
    refine Nat.lt_succ_of_le (max_le (natDegree_QPoly_le a n) ?_)
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_signPoly_le hx.1.strictMono.injective _)

/-- The optimal prediction measure for `ai` is the measure on `±1` and the zeros of `R_{n-1}` with
the weights (14). -/
theorem IsRNodes.isOptimalMeasure_iff (ha : 0 < a) (hx : IsRNodes a x)
    {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg (a * Complex.I) μ ↔
      μ = nodeMeasure x (optWeight x (a * Complex.I)) := by
  have hz := mul_I_notMem_seg ha.ne'
  have hr := hx.1.mem_Icc
  have ho : IsOptimalMeasure (polyFun ℂ n) seg (a * Complex.I)
      (nodeMeasure x (optWeight x (a * Complex.I))) := by
    rw [isOptimalMeasure_nodeMeasure_iff hx.1.strictMono.injective hr hz]
    intro t ht
    have := norm_QPoly_le_one a hx.1.one_le ht
    rw [hx.QPoly_eq ha] at this
    simpa using this
  exact ⟨fun h ↦ (existsUnique_isOptimalMeasure hx.1.one_le hz).unique h ho, fun h ↦ h ▸ ho⟩

/-- At `ai` the maximal growth is `Λ(ai) = |Q_n(ai)| > 0`. -/
private lemma IsRNodes.growth_eq {x : Fin (n + 1) → ℝ} (ha : 0 < a) (hx : IsRNodes a x) :
    growth (polyFun ℂ n) seg (a * Complex.I) =
        ENNReal.ofReal (lebesgueFun x (a * Complex.I)) ∧
      ‖(QPoly a n).eval (a * Complex.I)‖ = lebesgueFun x (a * Complex.I) ∧
      0 < lebesgueFun x (a * Complex.I) := by
  have hpos : 0 < lebesgueFun x (a * Complex.I) :=
    lebesgueFun_pos hx.1.strictMono.injective
      (ne_ofReal_of_notMem_seg hx.1.mem_Icc (mul_I_notMem_seg ha.ne'))
  refine ⟨(growth_le_lebesgueFun hx.1.strictMono.injective hx.1.mem_Icc
    (mul_I_notMem_seg ha.ne')).2.2 ((hx.isOptimalMeasure_iff ha).2 rfl), ?_, hpos⟩
  rw [hx.QPoly_eq ha, eval_mul, eval_C, signPoly_eval_self, norm_mul, norm_neg, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_of_nonneg hpos.le]

/-- **Proposition 4.8**: `Q_n`, normalized at `ai`, is the polynomial of extremal growth. -/
theorem isExtremalPoly_QPoly_iff (ha : 0 < a) (hn : 1 ≤ n) {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg (a * Complex.I) p ↔
      p = fun z ↦ (QPoly a n).eval z / (QPoly a n).eval (a * Complex.I) := by
  obtain ⟨x, hx, -⟩ := existsUnique_isRNodes ha hn
  have hz := mul_I_notMem_seg ha.ne'
  obtain ⟨hg, -, hpos⟩ := hx.growth_eq ha
  have hsign := signPoly_eval_self x (a * Complex.I)
  set L := lebesgueFun x (a * Complex.I)
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hQ : (fun z ↦ (QPoly a n).eval z / (QPoly a n).eval (a * Complex.I)) =
      fun z ↦ (signPoly x (a * Complex.I)).eval z / L := by
    funext z
    simp only [hx.QPoly_eq ha, eval_mul, eval_C, hsign]
    rw [mul_div_mul_left]
    exact neg_ne_zero.2 (pow_ne_zero _ Complex.I_ne_zero)
  have hext : IsExtremalPoly (polyFun ℂ n) seg (a * Complex.I)
      (fun z ↦ (signPoly x (a * Complex.I)).eval z / L) := by
    have hdeg := natDegree_signPoly_le hx.1.strictMono.injective (a * Complex.I)
    refine ⟨?_, ?_, fun q hq hq1 ↦ ?_⟩
    · refine mem_polyFun_iff.2 ⟨C (L : ℂ)⁻¹ * signPoly x (a * Complex.I),
        (natDegree_C_mul_le _ _).trans hdeg, ?_⟩
      funext z
      rw [eval_mul, eval_C, inv_mul_eq_div]
    · simp only [hsign, div_self hLc]
    have hsup : supNorm seg (fun z ↦ (signPoly x (a * Complex.I)).eval z / L) ≤
        (ENNReal.ofReal L)⁻¹ := by
      refine iSup₂_le fun z hzs ↦ ?_
      obtain ⟨t, ht, rfl⟩ := hzs
      have h := norm_QPoly_le_one a hn ht
      rw [hx.QPoly_eq ha, eval_mul, eval_C, norm_mul, norm_neg, norm_pow, Complex.norm_I,
        one_pow, one_mul] at h
      rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_div, Complex.norm_of_nonneg hpos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_right h hpos.le
    refine hsup.trans ?_
    rw [← hg, ENNReal.inv_le_iff_inv_le]
    exact le_iSup₂_of_le q hq (le_iSup_of_le hq1 le_rfl)
  rw [hQ]
  exact ⟨fun h ↦ (existsUnique_isExtremalPoly hz).unique h hext, fun h ↦ h ▸ hext⟩

/-- The segment is symmetric. -/
private lemma neg_mem_seg {z : ℂ} (hz : z ∈ seg) : -z ∈ seg := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by push_cast; rfl⟩

/-- `p(-z)` has degree at most `n` if `p` has. -/
private lemma comp_neg_mem_polyFun {f : ℂ → ℂ} (hf : f ∈ polyFun ℂ n) :
    (fun z ↦ f (-z)) ∈ polyFun ℂ n := by
  obtain ⟨p, hp, rfl⟩ := mem_polyFun_iff.1 hf
  refine mem_polyFun_iff.2 ⟨p.comp (-X), ?_, by simp [eval_comp]⟩
  rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one]

/-- The sup norm on the segment does not change under `z ↦ -z`. -/
private lemma supNorm_seg_comp_neg (f : ℂ → ℂ) :
    supNorm seg (fun z ↦ f (-z)) = supNorm seg f := by
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · exact le_iSup₂ (f := fun w (_ : w ∈ seg) ↦ ‖f w‖ₑ) (-z) (neg_mem_seg hz)
  · exact le_iSup₂_of_le (-z) (neg_mem_seg hz) (by simp)

/-- Reflection maps extremal polynomials for `z₀` to those for `-z₀`. -/
private lemma isExtremalPoly_comp_neg {z₀ : ℂ} {p : ℂ → ℂ}
    (h : IsExtremalPoly (polyFun ℂ n) seg z₀ p) :
    IsExtremalPoly (polyFun ℂ n) seg (-z₀) (fun z ↦ p (-z)) := by
  refine ⟨comp_neg_mem_polyFun h.1, by simpa using h.2.1, fun q hq hq1 ↦ ?_⟩
  have := h.2.2 _ (comp_neg_mem_polyFun hq) hq1
  rw [supNorm_seg_comp_neg] at this
  rwa [supNorm_seg_comp_neg]

/-- p. 445: extremal polynomials under the reflection `z ↦ -z`, which reduces `a < 0` to
`a > 0`. -/
theorem isExtremalPoly_neg_iff {z₀ : ℂ} {p : ℂ → ℂ} :
    IsExtremalPoly (polyFun ℂ n) seg (-z₀) (fun z ↦ p (-z)) ↔
      IsExtremalPoly (polyFun ℂ n) seg z₀ p := by
  refine ⟨fun h ↦ ?_, isExtremalPoly_comp_neg⟩
  simpa only [neg_neg] using isExtremalPoly_comp_neg h

/-- Change of variables `z ↦ -z` in `∫ |p|² dμ`. -/
private lemma sqInt_map_neg (μ : Measure ℂ) (p : ℂ → ℂ) :
    sqInt (μ.map fun z ↦ -z) p = sqInt μ (fun z ↦ p (-z)) :=
  lintegral_map_equiv (fun z ↦ ‖p z‖ₑ ^ 2) (MeasurableEquiv.neg ℂ)

/-- Reflecting a measure twice gives it back. -/
private lemma map_neg_map_neg (μ : Measure ℂ) :
    (μ.map fun z ↦ -z).map (fun z ↦ -z) = μ :=
  Measure.neg_neg μ

/-- Reflection keeps the probability measures on the segment. -/
private lemma map_neg_mem_probOn {μ : Measure ℂ} (hμ : μ ∈ probOn seg) :
    (μ.map fun z ↦ -z) ∈ probOn seg := by
  have := hμ.1
  refine ⟨inferInstance, ?_⟩
  have h : (μ.map fun z ↦ -z) segᶜ = μ ((fun z ↦ -z) ⁻¹' segᶜ) :=
    (MeasurableEquiv.neg ℂ).map_apply _
  rw [h]
  exact measure_mono_null (t := segᶜ) (fun z hz hzs ↦ hz (neg_mem_seg hzs)) hμ.2

/-- One inequality of the invariance of `K_n` under reflection. -/
private lemma christoffel_map_neg_le (μ : Measure ℂ) (z₀ : ℂ) :
    christoffel (polyFun ℂ n) (μ.map fun z ↦ -z) (-z₀) ≤ christoffel (polyFun ℂ n) μ z₀ := by
  refine iSup₂_le fun p hp ↦ iSup_le fun hp1 ↦ ?_
  rw [sqInt_map_neg]
  exact le_iSup₂_of_le (fun z ↦ p (-z)) (comp_neg_mem_polyFun hp) (le_iSup_of_le hp1 le_rfl)

/-- The Christoffel function is invariant under reflection. -/
private lemma christoffel_map_neg (μ : Measure ℂ) (z₀ : ℂ) :
    christoffel (polyFun ℂ n) (μ.map fun z ↦ -z) (-z₀) = christoffel (polyFun ℂ n) μ z₀ := by
  refine le_antisymm (christoffel_map_neg_le μ z₀) ?_
  have := christoffel_map_neg_le (n := n) (μ.map fun z ↦ -z) (-z₀)
  rwa [map_neg_map_neg, neg_neg] at this

/-- Reflection maps optimal measures for `z₀` to those for `-z₀`. -/
private lemma isOptimalMeasure_map_neg {z₀ : ℂ} {μ : Measure ℂ}
    (h : IsOptimalMeasure (polyFun ℂ n) seg z₀ μ) :
    IsOptimalMeasure (polyFun ℂ n) seg (-z₀) (μ.map fun z ↦ -z) := by
  refine ⟨map_neg_mem_probOn h.1, fun ν hν ↦ ?_⟩
  have h1 := h.2 _ (map_neg_mem_probOn hν)
  have h2 := christoffel_map_neg (n := n) (ν.map fun z ↦ -z) z₀
  rw [map_neg_map_neg] at h2
  rw [christoffel_map_neg, h2]
  exact h1

/-- Optimal measures under the reflection `z ↦ -z`. -/
theorem isOptimalMeasure_map_neg_iff {z₀ : ℂ} {μ : Measure ℂ} :
    IsOptimalMeasure (polyFun ℂ n) seg (-z₀) (μ.map fun z ↦ -z) ↔
      IsOptimalMeasure (polyFun ℂ n) seg z₀ μ := by
  refine ⟨fun h ↦ ?_, isOptimalMeasure_map_neg⟩
  simpa only [neg_neg, map_neg_map_neg] using isOptimalMeasure_map_neg h

/-- **Proposition 4.9**: the maximum is attained by `Q_n`. -/
theorem norm_eval_QPoly_mul_I (ha : 0 ≤ a) (hn : 1 ≤ n) :
    ‖(QPoly a n).eval (a * Complex.I)‖ = √(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1) := by
  have h : 0 ≤ a + √(a ^ 2 + 1) := by positivity
  rw [eval_QPoly_mul_I a hn, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_I,
    one_pow, one_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_add,
    Complex.norm_of_nonneg h, abs_of_nonneg ha]

/-- Proposition 4.9 for `a > 0`. -/
private lemma isGreatest_of_pos (ha : 0 < a) (hn : 1 ≤ n) :
    IsGreatest {M : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧ M = ‖p.eval (a * Complex.I)‖}
      (√(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1)) := by
  refine ⟨⟨QPoly a n, natDegree_QPoly_le a n, fun t ht ↦ norm_QPoly_le_one a hn ht,
    (norm_eval_QPoly_mul_I ha.le hn).symm⟩, ?_⟩
  rintro M ⟨p, hp, hb, rfl⟩
  obtain ⟨x, hx, -⟩ := existsUnique_isRNodes ha hn
  obtain ⟨hg, hQ, -⟩ := hx.growth_eq ha
  have hsup : supNorm seg (fun z ↦ p.eval z) ≤ 1 := by
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hz
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hb t ht)
  have h : ‖p.eval (a * Complex.I)‖ₑ ≤ growth (polyFun ℂ n) seg (a * Complex.I) := by
    rw [growth_eq_iSup_enorm]
    exact le_iSup₂_of_le (fun z ↦ p.eval z) (mem_polyFun_iff.2 ⟨p, hp, rfl⟩)
      (le_iSup_of_le hsup le_rfl)
  rw [hg, ← hQ, norm_eval_QPoly_mul_I ha.le hn, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- **Proposition 4.9**, also for `a ≤ 0`: the maximal modulus at `ai` of a polynomial of degree
at most `n` bounded by `1` on `[-1, 1]`. -/
theorem isGreatest_norm_eval_mul_I (a : ℝ) (hn : 1 ≤ n) :
    IsGreatest {M : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧ M = ‖p.eval (a * Complex.I)‖}
      (√(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := isGreatest_of_pos (a := -a) (neg_pos.2 ha) hn
    rw [neg_sq, abs_neg] at h
    have key : ∀ b : ℝ, {M : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧ M = ‖p.eval (b * Complex.I)‖} ⊆
        {M : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ t ∈ Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ 1) ∧
          M = ‖p.eval (((-b : ℝ) : ℂ) * Complex.I)‖} := by
      rintro b M ⟨p, hp, hb, rfl⟩
      refine ⟨p.comp (-X), ?_, fun t ht ↦ ?_, ?_⟩
      · rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
      · have := hb (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa [eval_comp] using this
      · simp [eval_comp]
    have k1 := key (-a)
    rw [neg_neg] at k1
    exact ⟨k1 h.1, fun M hM ↦ h.2 (key a hM)⟩
  · have e : √((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
    rw [e, abs_zero, zero_add, one_pow, one_mul]
    refine ⟨⟨1, by simp, by simp, by simp⟩, ?_⟩
    rintro M ⟨p, -, hb, rfl⟩
    have := hb 0 (by norm_num)
    simpa using this
  · exact isGreatest_of_pos ha hn

/-- The modulus of `T_k(ai)`. -/
private lemma norm_eval_T_mul_I (a : ℝ) (k : ℕ) :
    ‖(Chebyshev.T ℂ k).eval (a * Complex.I)‖ =
      ((|a| + √(a ^ 2 + 1)) ^ k + (|a| - √(a ^ 2 + 1)) ^ k) / 2 := by
  have : |a| ≤ √(a ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 ≤ (|a| + √(a ^ 2 + 1)) ^ k + (|a| - √(a ^ 2 + 1)) ^ k := by
    have h : |(|a| - √(a ^ 2 + 1)) ^ k| ≤ (|a| + √(a ^ 2 + 1)) ^ k := by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) k
      · linarith [abs_nonneg a]
      · linarith [Real.sqrt_nonneg (a ^ 2 + 1)]
    linarith [(abs_le.1 h).1]
  have key : |(a + √(a ^ 2 + 1)) ^ k + (a - √(a ^ 2 + 1)) ^ k| =
      (|a| + √(a ^ 2 + 1)) ^ k + (|a| - √(a ^ 2 + 1)) ^ k := by
    rcases le_total 0 a with ha | ha
    · rw [← abs_of_nonneg hpos, abs_of_nonneg ha]
    · have e1 : a + √(a ^ 2 + 1) = -(|a| - √(a ^ 2 + 1)) := by rw [abs_of_nonpos ha]; ring
      have e2 : a - √(a ^ 2 + 1) = -(|a| + √(a ^ 2 + 1)) := by rw [abs_of_nonpos ha]; ring
      rw [e1, e2, neg_pow, neg_pow (|a| + √(a ^ 2 + 1)), ← mul_add, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, add_comm, abs_of_nonneg hpos]
  rw [eval_T_mul_I, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_two,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, key]
  ring

/-- p. 452: how much the maximum at `ai` exceeds the value of the Chebyshev polynomial `T_n`. -/
theorem sub_norm_eval_T_mul_I (a : ℝ) (hn : 1 ≤ n) :
    √(a ^ 2 + 1) * (|a| + √(a ^ 2 + 1)) ^ (n - 1) - ‖(Chebyshev.T ℂ n).eval (a * Complex.I)‖ =
      (√(a ^ 2 + 1) - |a|) * ‖(Chebyshev.T ℂ (n - 1)).eval (a * Complex.I)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show (((m + 1 : ℕ)) : ℤ) - 1 = m by push_cast; ring, Nat.add_sub_cancel,
    norm_eval_T_mul_I, norm_eval_T_mul_I, pow_succ, pow_succ]
  ring

end OptPred
