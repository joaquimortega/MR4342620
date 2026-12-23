# Final review (rv2): MR4342620, Bos, Levenberg, Ortega-Cerdà

## Verdict

**Accept after small changes. No blocker.** The definitions and the 55 main statements are faithful to the paper, have the right quantifiers and normalizations, and are not vacuous. I found no harmful junk value. The two "false as printed" claims (Theorem 2.2, second criterion; Proposition 2.5 for non-real `z₀`) are right, and so are both corrections. Before publication: README claims files that do not exist yet (1), and the corrected paper has lost the funding statement (2).

## Findings

1. **Major. README, section "Checks": claims that are not backed.**
   - Line 65 has the placeholder `@MAIN@`.
   - It links `comparator/last_run.log`, which does not exist. So "`lake comparator` accepts" has no evidence in the worktree.
   - Line 66 cites `blueprint/QUALITY_PASS.md`, which does not exist.
   *Fix:* run the comparator, keep its log in `comparator/last_run.log`, replace `@MAIN@` by `55` only if it passes, and add `blueprint/QUALITY_PASS.md`. Otherwise delete these sentences. (This may be only the pending last step of the work.)
2. **Major. Corrected paper: the funding statement of p. 452 is lost** (the TeX base does not have it). *Fix:* add before the references, through `fixed/corrections.py`:
   "**Funding** Open access funding provided by Università degli Studi di Verona within the CRUI-CARE Agreement. The second author has been partially supported by Simons Foundation grant No. 354549. The third author has been partially supported by the Generalitat de Catalunya (grant 2017 SGR 359) and the Spanish Ministerio de Ciencia, Innovación y Universidades (project MTM2017-83499-P)."
   The third affiliation also differs from the journal ("Departament de Matemàtiques i Informàtica, Universitat de Barcelona, BGSMath"). Use the journal one if the corrected paper is to follow the printed version.
3. **Minor. p. 444 has the same slip as p. 452, and it is not corrected** (corrected paper p. 16; NOTEBOOK A.5). "Both of these will depend on the point `z₀`": for `n=1,2` the support does not depend on `z₀`. *Fix:* "Both of these will depend on the point `z₀` (the support if `n ≥ 3`)", and in A.5 write "p. 444 and p. 452".
4. **Minor. New paragraph "Uniqueness" (corrected paper p. 16): normalization missing.** Section 3 normalizes the sup norm to `1`; with that normalization the extremal polynomial is unique only up to a unimodular constant. *Fix:* "Indeed, let `P` be a polynomial of extremal growth with `P(z₀)=1`." The same words can go in NOTEBOOK B.11 ("The extremal polynomial with `P(z₀)=1` is unique too").
5. **Minor. NOTEBOOK B.6: the example is not right as written.** "The remark is empty when `|P|` is constant (for instance if `z₀` is in the polynomial hull of `K`)". In the hull, `P=1` is extremal, but other extremal polynomials can have non-constant modulus. Take `K` the unit torus in `ℂ²`, `z₀=(1,0)`, `n=1`, `P=(1+z₁)/2`: then `P(z₀)=1=‖P‖_K`, and the remark puts every optimal measure on `{z₁=1}`. *Fix:* "(for instance for `P≡1`, which is extremal if `z₀` is in the polynomial hull of `K`)".
6. **Minor. A slip of the paper that is not recorded** (p. 438; corrected paper p. 9). The proof of Theorem 2.2 starts "First suppose that `P` is an **optimal** prediction polynomial associated to `μ₀`". By p. 434–435 this name is used only when `μ₀` is already optimal, which is what has to be proved. *Fix:* delete "optimal" there and "(optimal)" in the statement, and add an entry in NOTEBOOK B.
7. **Minor. NOTEBOOK A.2: "it" is ambiguous** ("Since `z^n` has extremal growth, it must be orthogonal to ..."). *Fix:* "Since `z^n` has extremal growth, for an optimal `μ` it must be orthogonal in `L²(μ)` to `z^{n-1}(z-z₀)`".
8. **Minor. README, table "Repository":** "one detailed proof document per module". There are 8 documents (M01–M08) for more modules. *Fix:* "one detailed proof document per part".

## What I checked

- **Statements.** `Defs.lean` and all of `OptimalPredictionChallenge.lean` against the page images of pp. 431–453: `1/0 = ∞` and `0/0 = 0` in (1), (2), (9); empty `K`; natural subtraction in `R_{n-1}`; integer indices `T_{n-1}`, `U_{n-2}`, `U_{-1}=0`; `n=0` cases; the Poisson kernel of `1/conj z₀`; the order of conjugates in the Gram matrix and the kernel.
- **Lean.** With `scripts/lbuild --file` on the oleans of the worktree (files in `scratch/`): the types printed for the 55 theorems from `OptimalPredictionChallenge` and from `OptimalPredictionSolution` are identical; all 55, and the other names of README that I checked, use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` in `OptimalPrediction/`, and no warning in the build traces of its modules. All Lean names of the README table exist.
- **Not checked.** `lake build` and `lake comparator` (not allowed here). The text comparison above is not a comparator run: it does not compare the definitions term by term. I did not reread the proofs in the Lean sources.
- **NOTEBOOK.** Every entry against its page; I recomputed A.1 (`16` against `4`), A.2 (`28/3` against `4`), A.3, A.4, A.5, C.2, C.3, C.4. Page numbers are right. All the listed mistakes are mistakes.
- **Paper, other formulas.** Sections 4.1–4.9 (signs of `ℓ_k(ai)`, Pell identity, `T_n(ai)`, the last identity of p. 452): no further error.
- **Corrected paper.** All 26 pages, and a word comparison with the printed text. Numbers of theorems, remarks and formulas (1)–(17) agree. The new passages are right, apart from the points 3, 4 and 6. Apart from the funding statement (and the journal front and back matter) I found nothing lost.
- **Language.** README and NOTEBOOK are short and plain, without hype.
