# Flag-Major Unimodality in Lean 4

[![Lean 4 CI & Axiom Audit](https://github.com/sicheng-tan/flag-major-unimodality/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/sicheng-tan/flag-major-unimodality/actions/workflows/lean_action_ci.yml)

A complete, zero-`sorry` Lean 4 formalization of the **Adin–Brenti–Roichman (JCTA 2006)** flag-major unimodality conjectures (Conjectures 5.1, 5.2, and 5.3) for the hyperoctahedral group $B_n$, built from first principles on Mathlib4 (`v4.35.0`).

> For the mathematical background (including the relation to Stanley's 1980 Hard Lefschetz theorem), the significance of this formalization, and the detailed proof architecture, see [`PROOF_OVERVIEW.md`](PROOF_OVERVIEW.md) (English) or [`PROOF_SUMMARY.md`](PROOF_SUMMARY.md) (中文).

---

## 1. Problem Statement

In *Equi-distribution over descent classes of the hyperoctahedral group* (JCTA 113, 2006, 917–933), Adin, Brenti, and Roichman proposed three equivalent symmetric unimodality conjectures:

- **Conjecture 5.3 (Reduced Polynomial Form)**: For every $0 \le k < n$,
  $$P_{n,k}(q) = \begin{bmatrix} n \\ k \end{bmatrix}_q \prod_{j=k+1}^n (1 + q^j)$$
  is **symmetric (palindromic) and unimodal**, where $\begin{bmatrix} n \\ k \end{bmatrix}_q$ denotes the Gaussian $q$-binomial coefficient.
- **Conjecture 5.2 (Descent-Class `fmaj` Form)**: For every $M \subseteq \{0, 1, \dots, n-1\}$, the flag-major generating polynomial over the inverse descent class in the hyperoctahedral group $B_n$,
  $$\sum_{\substack{\sigma \in B_n \\ \operatorname{Des}_B(\sigma^{-1}) \subseteq M}} q^{\operatorname{fmaj}(\sigma)},$$
  is symmetric and unimodal, where $\operatorname{fmaj}(\sigma) = 2\operatorname{maj}_A(\sigma) + \operatorname{neg}(\sigma)$ under the standard linear order $-n < \dots < -1 < 0 < 1 < \dots < n$.
- **Conjecture 5.1 (Fixed Last-Letter Form)**: For every $M \subseteq \{0, 1, \dots, n-1\}$ and $i \in \{\pm 1, \dots, \pm n\}$,
  $$\sum_{\substack{\sigma \in B_n \\ \operatorname{Des}_B(\sigma^{-1}) \subseteq M,\, \sigma(n) = i}} q^{\operatorname{fmaj}(\sigma)}$$
  is symmetric and unimodal up to an overall monomial shift $q^s$.

### Main Formalized Theorems

All top-level theorems are exported from `FlagMajor` (`FlagMajor/Conjecture.lean`, `FlagMajor/BettiIdentity.lean`) and depend **only** on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement |
| :--- | :--- |
| `FlagMajor.abrPoly_symmetricUnimodal_all` | `∀ n, abrPoly_symmetricUnimodal n` (Conjecture 5.3) |
| `FlagMajor.abrPoly_symmetricUnimodal_kahler` | `∀ n k, k ≤ n → SymmetricUnimodalPoly (abrPoly n k)` (uniform Kähler/Kostant proof) |
| `FlagMajor.fmaj_descent_symmetricUnimodal_all` | `∀ n, fmaj_descent_symmetricUnimodal n` (Conjecture 5.2) |
| `FlagMajor.fmaj_withLast_symmetricUnimodal_all` | `∀ n, fmaj_withLast_symmetricUnimodal n` (Conjecture 5.1) |
| `FlagMajor.fmaj_iff_abrPoly` | Mutual equivalence of Conjectures 5.1, 5.2, and 5.3 |

---

## 2. Project Structure

The library consists of **16 Lean 4 files (23,651 lines)** with zero `sorry`, zero custom `axiom`, and zero `native_decide`:

| File | Lines | Role |
| :--- | ---: | :--- |
| `FlagMajor.lean` | 21 | Root module re-exporting all 15 submodules |
| `FlagMajor/Unimodal.lean` | 291 | `PalindromicPoly`, `UnimodalPoly`, `SymmetricUnimodalPoly`, `ShiftedSymmetricUnimodalPoly` |
| `FlagMajor/Sl2Unimodal.lean` | 1,034 | Proctor `sl₂` unimodality engine, Hughes's theorem, and Sylvester's theorem core |
| `FlagMajor/QBinomial.lean` | 175 | $[n]_q$, $[n]!_q$, Gaussian binomials $\begin{bmatrix} n \\ k \end{bmatrix}_q$, and `abrPoly n k` |
| `FlagMajor/SignedPerm.lean` | 197 | Hyperoctahedral group $B_n$, `desB`, `majA`, `fmaj`, `lengthB` |
| `FlagMajor/CoeffList.lean` | 697 | Computable coefficient lists for `abrPoly` |
| `FlagMajor/Reductions.lean` | 2,034 | Palindromicity, degree formulas, Stanley's product theorem, $q^2$-factorization, and $C_m$-bridge |
| `FlagMajor/DescentClass.lean` | 2,356 | ABR Theorems 3.3 and 4.2 (`fmaj_descentClass_eq`, `fmaj_descentClassWithLast_eq`) |
| `FlagMajor/Almkvist.lean` | 1,885 | Almkvist's inner unimodality theorem (covering 75% of the $(n, k)$ grid + full $k = 1$ column) |
| `FlagMajor/ExtAlgebra.lean` | 1,174 | Complex exterior algebra `ExtSpace`, Hermitian adjoints, Hodge theorem, and filtered collapse |
| `FlagMajor/SoLieAlgebra.lean` | 1,751 | Concrete matrix realization of $\mathfrak{so}(2n+1, \mathbb{R})$, root basis, parabolic grading, and invariant trace form |
| `FlagMajor/KahlerLefschetz.lean` | 3,540 | Relative Chevalley–Eilenberg complex on $(\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}$ and Hard Lefschetz rising theorem |
| `FlagMajor/ParabolicWeyl.lean` | 3,251 | Parabolic minimal-length coset representatives $W^J$, Kostant's Norm Lemma, and Poincaré polynomial identity |
| `FlagMajor/KostantLaplacian.lean` | 2,840 | $\mathfrak{u}$-Chevalley–Eilenberg Laplacian, Kostant's Laplacian formula, and Schur harmonic multiplicity |
| `FlagMajor/BettiIdentity.lean` | 2,141 | Koszul isomorphism, `posWeight` filtration collapse, Betti number identity, and `abrPoly_symmetricUnimodal_kahler` |
| `FlagMajor/Conjecture.lean` | 264 | Unconditional main theorems for Conjectures 5.1–5.3 and their equivalences |

**Documentation**:
- [`PROOF_OVERVIEW.md`](PROOF_OVERVIEW.md) — Mathematical context, formalization significance, proof architecture, and audit metrics (English).
- [`PROOF_SUMMARY.md`](PROOF_SUMMARY.md) — Detailed technical walkthrough of the proof architecture (中文).

---

## 3. Build & Verification

- **Toolchain**: `leanprover/lean4:v4.35.0`
- **Dependency**: `mathlib` (`v4.35.0`)
- **Lean options** (configured in `lakefile.toml`): `requiresModuleSystem = true`, `autoImplicit = false`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`.

```bash
# 1. Fetch precompiled Mathlib oleans (recommended to avoid building Mathlib from scratch)
lake exe cache get

# 2. Build the project (use -j 1 on memory-constrained machines; peak RSS ~1.66 GiB per module)
lake build FlagMajor
# or low-memory sequential build:
# lake build -j 1 FlagMajor

# 3. Verify zero sorry / admit / axiom / native_decide
grep -rnE '\b(sorry|admit|axiom|native_decide)\b' FlagMajor.lean FlagMajor/

# 4. Verify axiom dependencies (all should print [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import FlagMajor
#print axioms FlagMajor.abrPoly_symmetricUnimodal_all
#print axioms FlagMajor.abrPoly_symmetricUnimodal_kahler
#print axioms FlagMajor.fmaj_descent_symmetricUnimodal_all
#print axioms FlagMajor.fmaj_withLast_symmetricUnimodal_all
#print axioms FlagMajor.fmaj_iff_abrPoly
EOF
```

---

## References

- R. M. Adin, F. Brenti, Y. Roichman, *Equi-distribution over descent classes of the hyperoctahedral group*, J. Combin. Theory Ser. A 113 (2006), 917–933 (`arXiv:math/0508362`).
- R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, SIAM J. Algebraic Discrete Methods 1 (1980), 168–184.
- B. Kostant, *Lie algebra cohomology and the generalized Borel–Weil theorem*, Ann. of Math. 74 (1961), 329–387.
- G. Almkvist, *Proof of a conjecture about unimodal polynomials*, J. Number Theory 32 (1989), 43–57.

## License

Released under the [Apache 2.0 License](LICENSE).
