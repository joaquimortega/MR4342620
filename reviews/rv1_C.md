# Referee C, round 1: M07 (Imaginary) and fidelity to the PDF

**Verdict M07: accept after minor changes.** No false statement found. No blocker. One gap in a written proof (C1, major for the blueprint, not for the Lean statement).
**Verdict fidelity: accept after additions.** No numbered result is missing. One major omission in the errata (F1), two more real mistakes of the paper that the list does not have (F2, F3), some unnumbered claims neither formalized nor listed (F4–F10).

How it was checked. All 23 page images read. Python: every formula of `Imaginary.lean` for `a ∈ {-3,-.8,-.05,0,.05,.8,3}`, `n ≤ 8`. Lean: `scratch/rvC_a.lean` elaborates without errors; it has complete proofs of items marked [L] (they use only frozen statements that are still `sorry`; `pell` and `sp1` depend on no `sorry`).

## 1. M07, statement by statement
| Declaration | Result |
|---|---|
| `signPoly_one` | true; `ha` superfluous (C2) |
| `signPoly_two`, `norm_sq_signPoly_two` | true; `ha` needed (`a = 0`: `csgn 0 = 0`, so the left side is `1 - X²`, the right side `0`) |
| `QPoly_eq`, `RPoly_eq`, `chebyshev_pell` | true for all `a`. The casts elaborate as `(↑n : ℤ) - 1`, `(↑n : ℤ) - 2`, no truncated subtraction; `n = 1` uses `U ℂ (-1) = 0`; `n = 0` in `RPoly_eq` is correct |
| `norm_sq_QPoly_sub`, `norm_QPoly_le_one`, `norm_QPoly_eq_one_iff` | true for all `a`; `n - 1` is in `ℕ` and `hn` is there |
| `exists_zeros_RPoly` | true, also `n = 0` (roots of a nonzero constant). `↑k` is `Fin → ℕ → ℝ`. `0 < a` is needed: `a = 0`, `n = 4` has the double zero `0`; `a = -.05`, `n = 4` has only two real zeros |
| `eval_T/U/RPoly/QPoly_mul_I` | true for all real `a`; `-Complex.I ^ n` is `-(iⁿ)`, as printed |
| `IsRNodes`, `existsUnique_isRNodes` | true; `n = 1` gives `![-1, 1]` |
| `sign_derivative`, `sign_U` | true; `hk`, `hk'` force `n ≥ 2`, so `hn` is not needed; `n - 1 - k` is not truncated |
| `IsRNodes.eval_QPoly`, `.QPoly_eq`, `.isOptimalMeasure_iff`, `isExtremalPoly_QPoly_iff` | true; `hn` needed (`QPoly a 0 = 0`) |
| `isExtremalPoly_neg_iff`, `isOptimalMeasure_map_neg_iff` | true for every `z₀`, `p`, `μ`, `n` (`z ↦ -z` is a measurable equivalence) |
| `isGreatest_norm_eval_mul_I`, `norm_eval_QPoly_mul_I`, `sub_norm_eval_T_mul_I` | true, also `a = 0`, `a < 0`, `n = 1` |

### Findings
**C1 (major, text of M07.11).** `isExtremalPoly_QPoly_iff` "M06.11, with the nodes of 8" does not follow as written: `existsUnique_isNodes` gives *some* nodes `x'`, and nothing says that `x'` is the `x` of `existsUnique_isRNodes`. Replace by:
> Take `x` from 8. By `QPoly_eq` and `norm_QPoly_le_one`, `|signPoly x| ≤ 1` on `[-1,1]`; by `isOptimalMeasure_nodeMeasure_iff` the measure is optimal. `isOptimalMeasure_iff`: `existsUnique_isOptimalMeasure.unique` [L]. By `growth_le_lebesgueFun` (second part) `growth = Λ(ai)`. So `p₀ = signPoly/Λ` is in `V`, `p₀(ai) = 1`, `supNorm p₀ ≤ Λ⁻¹ = growth⁻¹`, which is extremal (`isExtremalPoly_iff`, or directly from the definition of `growth`). Then `existsUnique_isExtremalPoly`. Finally `p₀ = Q_n/Q_n(ai)` since `Q_n = c·signPoly`, `|c| = 1`, `signPoly(ai) = Λ`.

This needs neither `existsUnique_isNodes` nor "same measure ⇒ same nodes".

**C2 (minor).** `signPoly_one`: drop `ha`; the statement holds for every real `a` (both sides are `1` for `a = 0`) [L]. New statement: `theorem signPoly_one (a : ℝ) : signPoly ![-1, 1] (a * Complex.I) = …`.

**C3 (minor).** The index of `signPoly ![-1,1]` is `Fin (1+1)`, so `simp/rw [Fin.sum_univ_two]` does not fire. Say in item 1: "state `signPoly ![-1,1] z = C (csgn …) * ell _ 0 + C (csgn …) * ell _ 1 := Fin.sum_univ_two _` first; for degree 2 `Fin.sum_univ_three _`".

**C4 (minor).** Degrees are used and not stated: `natDegree (QPoly a n) ≤ n` (11, 13; also for `mem_polyFun_iff`), `natDegree (RPoly a n) ≤ n` (6), `natDegree (signPoly x z) ≤ n` (11, from `Lagrange.degree_basis`). Add them as private lemmas, induction with the recursion.

**C5 (minor).** Item 3: there is no Pell identity in Mathlib's `Chebyshev.lean`. A short complete proof [L]: `U_{n+1}² - 2XU_{n+1}U_n + U_n² = 1` by `Int.induction_on` with `U_add_two`, then `T_eq_U_sub_X_mul_U` and `linear_combination`. It can be copied from `scratch/rvC_a.lean` (`pell`).

**C6 (minor).** Item 6, names: `U_eval_one` gives `(n:ℤ)+1` in `R`, so at `n - 1` it needs a cast; `T_eval_neg_one`, `U_eval_neg_one` have `Int.negOnePow` (a unit of `ℤ`, cast twice); `Chebyshev.eval_T_real_cos_int_mul_pi_div`, `Chebyshev.roots_U_real`, `Chebyshev.U_real_cos`, `intermediate_value_Ioo`, `Polynomial.card_roots'`, `Multiset.eq_of_le_of_card_le` exist. The case `n = 0` must be separated (`kπ/0 = 0`).

**C7 (minor).** Item 8: `y` of Lemma 4.7 is *decreasing*, so `x_k = y_{n-1-k}` for `0 < k < n`. For uniqueness use `StrictMono.range_inj_of_wellFoundedLT` (`StrictMono.range_inj` is deprecated). Start with `obtain ⟨m, rfl⟩ : ∃ m, n = m + 1`.

**C8 (minor).** Item 13, `a < 0`: simpler with the substitution `p ↦ p.comp (-X)` in the set of the statement than through item 12. For `a > 0` finish in `ℝ≥0∞` with `growth_eq_iSup_enorm` and `growth = ofReal Λ`.

**C9 (minor).** Item 14: `αβ = -1` is not needed: `sαⁿ⁻¹ - (αⁿ+βⁿ)/2 = -β(αⁿ⁻¹+βⁿ⁻¹)/2` follows from `s = (α-β)/2`, and `-β = s - |a|`.

**C10 (minor).** `norm_QPoly_le_one`: `hn` is not needed (`QPoly a 0 = 0`). Keep it for uniformity or drop it; no effect.

All other lemma names in M07 exist with the expected form (`eq_of_degrees_lt_of_eval_finset_eq`, `eval_basis_not_at_node`, `nodalWeight_eq_eval_derivative_nodal`, `S_sq_add_S_sq`, `T_add_two`, `U_add_two`). The sign computations of items 9 and 10 were redone by hand and numerically: correct.

## 2. Fidelity
Represented faithfully: (1)–(17) (with (12) for `j ≥ 0`), Ex. 1.1, Lemma 1.2, Prop. 2.1, Thm. 2.2 (corrected), Rem. 2.3, Ex. 2.4, Prop. 2.5 (corrected), Lemma 3.1, Rem. 3.2, Lemma 3.3, Rem. 3.4, Lemma 4.1, Def. 4.2, Lemmas 4.3, 4.4, Prop. 4.5, Cor. 4.6, Lemma 4.7, Props. 4.8, 4.9, Hoel–Levine, Erdős.

### Mistakes of the paper that `MATH_NOTES.md` does not have
**F1 (major).** p. 441, "Thus we have `K = P*(z₀⁻¹)G(z₀⁻¹)⁻¹P(z₀⁻¹)`". With the Gram matrix (7), `∫ conj(p_i)p_j`, the kernel is `K(z₀,z₀) = pᵗ(z₀)G⁻¹conj(p(z₀))`; the paper uses the conjugate form. **This is the step where the proof of Proposition 2.5 fails**; E1 gives only the wrong statement. For `z₀ = 1.2+.7i`, `n = 2`: the printed form gives `|z₀|⁴ = 3.725`, the true variance of the printed measure is `9.900`. The identity `P*(z)G(z)⁻¹P(z) = |z|⁻²ⁿ` itself is correct (`dotProduct_toeplitz_inv`). With `1/conj z₀`, `G` becomes its conjugate and the computation is right. Add to E1.

**F2 (minor, real).** p. 439, Example 2.4: "`∫|P|²dμ₀ = 1/8 + 3/8 = 1/4`". `1/8 + 3/8 = 1/2`. Correct: `(1/4)(1/4) + (3/4)(1/4) = 1/16 + 3/16 = 1/4`. The conclusion is right. Also in the TeX, line 370.

**F3 (minor, real).** p. 452, "the extremal polynomial and optimal prediction measure, unlike the real case, depend on the exterior point `z₀`". In the real case the *measure* depends on `z₀` too, by the weights (14); only its *support* and the polynomial do not (`n = 1`: weights at `-1, 1` are `(1/4, 3/4)` for `z₀ = 2`, `(1/3, 2/3)` for `z₀ = 3`). Correct: "the support of the optimal prediction measure". Related, p. 444: "Both of these will depend on the point `z₀`": the support does not for `n = 1, 2`; it does for `n ≥ 3`.

**F3' (typographic).** p. 437, Thm 2.2: `C_n[z]` in italic C for `ℂ_n[z]`. p. 441: a second end-of-proof box after "section 7 of [7])". p. 440: `G(z)⁻¹ :=` should be `=`. p. 436: "the problem for real polynomials and `|z₀| ≤ 1` … unsolved": `< 1`, since `|z₀| = 1` is in Erdős's result just quoted. p. 435 against pp. 441, 443: the same symbol `P_n^{μ₀,z₀}` for two normalizations (`P(z₀) = 1`; sup norm `1`); announced on p. 441, not wrong.

### Claims of the paper neither in Lean nor in the README
**F4 (minor).** p. 437, `max_{μ∈𝓜(K)} ∫|p|²dμ = ‖p‖_K²`: only `≤` is there (`sqInt_le_supNorm_sq`). Add to `Basic.lean` [L]:
```lean
theorem iSup_sqInt_eq [MeasurableSingletonClass E] (K : Set E) (p : E → 𝕜) :
    ⨆ μ ∈ probOn K, sqInt μ p = supNorm K p ^ 2
```
**F5 (minor).** p. 445, §4.2, "the support of the optimal prediction measure is `-1, 0, 1`", for every `a ≠ 0`: only `a > 0` follows directly (`isOptimalMeasure_iff`). Add after `norm_sq_signPoly_two` [L, from `isOptimalMeasure_nodeMeasure_iff`]:
```lean
theorem isOptimalMeasure_two (ha : a ≠ 0) : IsOptimalMeasure (polyFun ℂ 2) seg (a * Complex.I)
    (nodeMeasure ![-1, 0, 1] (optWeight ![-1, 0, 1] (a * Complex.I)))
```
**F6 (minor).** pp. 444, 452, the support depends on the point. True for `n ≥ 3`; add [L; a common zero has `T_{n-1} = 0` and `xU_{n-2} = 0`, so by Pell `x = 0`, but there are at least two interior nodes]:
```lean
theorem IsRNodes.eq_of_isRNodes {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ n)
    (h : IsRNodes a x) (h' : IsRNodes b x) : a = b
```
**F7 (minor).** p. 432, `N = binom(n+d, d)` is the dimension of `ℝ_n[z]`. No Lean statement, no ready lemma found in Mathlib for `restrictTotalDegree`. Prove `Module.finrank 𝕜 (mvPolyFun 𝕜 d n) = (n + d).choose d` or list as not formalized.
**F8 (minor).** p. 433, "the least squares estimate is `(VᵗV)⁻¹Vᵗy`": `variance_leastSquares` takes the formula as definition. Add that it minimizes `∑_j (y_j - (Aθ)_j)²`, or list it.
**F9 (minor, README).** Add to "Not formalized": the Kiefer–Wolfowitz equivalence of D- and G-optimal designs (p. 436) and Berndtsson's use of the minimax theorem (p. 437), both only quoted.
**F10 (minor, README).** "Statements that differ": Lemmas 4.3, 4.4, Prop. 4.5, Cor. 4.6 are proved for every real `a` (paper: `a > 0`); Prop. 4.9 also for `a = 0`; Lemma 3.1 and 3.3 for any distinct real points; Remark 3.4 has `≤ 1` for the printed `= 1` (the same, by `signPoly_eval_node`).

## 3. The errata list, item by item
| Item | Page | Verdict |
|---|---|---|
| E1 Prop. 2.5 | 440 (statement), 441 (wrong step) | real, correct; add F1 |
| E2 second criterion of Thm 2.2 | 437 | real; the example has variance `16`, optimum `4`. The proof (438–439) shows only necessity of this criterion |
| (12) only for `j ≥ 0` | 440 | real (`j = -1`: `conj z₀⁻¹`, not `z₀`). `\|z₀\|^{-k}` in the formula for `m_j` misses `\|k\|`: real |
| `ℂ_1[z]` → `ℂ_n[z]` | 440 | real |
| `G(z)⁻¹` needs `n ≥ 1` | 440 | real, trivial |
| "prediction polynomials are always definite" → measures | 435 | real |
| Abstract `K ⊂ ℂ` → `ℂ^d` | 431 | real |
| `ε_j ~ N(0,σ)` | 432 | **notation, not a mistake** (`σ` as standard deviation; `cov = σ²I` is consistent). Call it a remark |
| `B_s` | 432 | subscript without meaning; remark |
| Lemma 1.2, singular Gram ⇒ at most `n` points | 435 | omission, true; `ℂ_n`-determining: p. 432, remark |
| Remark 2.3, degree at most `2n`, void if `\|P\|` constant | 439 | correct |
| Section 3 needs `n ≥ 1`; `\|P\| ≡ 1` impossible, no reason | 441 | correct (false for `n = 0`) |
| "`n` interior points" step superfluous | 441 | correct, a remark, not a mistake |
| Uniqueness announced, not written | 436, 441 | correct |
| Lemma 3.1: weights zero, `ℓ_i(z₀) ≠ 0` | 442 | omission, correct |
| "x = -1" → `x₀ = -1` | 444 | real |
| Lemma 4.7: `z` → `cos(kπ/n)` | 449 (proof; statement on 448) | real |
| `U_{-1} = 0` | 446, 447 | convention missing (`T'_{n+1}/(n+1)` is `0/0` at `n = -1`) |
| `P₂^{ia}(z) = P₂^{-ia}(-z)`, general `n` | 445 | extension, not a mistake |
| `a < 0`: attained at `-z` | 452 | extension; the paper says "for `a > 0`" |

**F11 (minor).** The list has page numbers for few items; add those above, and separate *mistakes* from *omissions* and *remarks*.
