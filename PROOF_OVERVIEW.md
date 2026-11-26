# Proof Overview, Mathematical Context, and Formalization Significance

This document complements [`README.md`](README.md) by detailing the mathematical positioning of the Adin–Brenti–Roichman (ABR) flag-major unimodality conjectures, the significance of this Lean 4 formalization, and the end-to-end algebraic proof architecture.

---

## 1. Mathematical Context & Literature Positioning

For integers $0 \le k < n$, the reduced ABR polynomial is

```math
P_{n,k}(q) = \begin{bmatrix} n \\ k \end{bmatrix}_q \prod_{j=k+1}^n (1 + q^j).
```

Although both the Gaussian $q$-binomial $\binom{n}{k}_q$ (Sylvester's theorem) and $\prod_{j=1}^n (1+q^j)$ (Hughes's theorem) are symmetric and unimodal, individual factors $1 + q^j$ are not unimodal for $j \ge 2$, so $P_{n,k}(q)$ cannot in general be decomposed into unimodal factors via Stanley's product theorem.

### Relation to Stanley (1980) and Generalized Flag Varieties
From a geometric perspective, $P_{n,k}(q)$ is the Poincaré polynomial of the maximal parabolic quotient $W(B_n)/(S_{n-k} \times W(B_k))$ (indexed by its minimal-length coset representatives $W^J \subseteq W(B_n)$):

$$
P_{n,k}(q) = \frac{P(B_n; q)}{P(S_{n-k}; q)\,P(B_k; q)} = \sum_{w \in W^J} q^{\ell_B(w)}.
$$

Geometrically, this is the even-degree cohomology Poincaré polynomial $\sum_p \beta_{2p}\,q^p$ (since odd Betti numbers vanish) of the type $B_n$ isotropic Grassmannian

$$
OG(n-k, 2n+1) \cong SO(2n+1) / \bigl(U(n-k) \times SO(2k+1)\bigr).
$$

In his landmark 1980 paper *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, Richard Stanley proved via the **Hard Lefschetz theorem** on smooth complex projective homogeneous spaces $G/P_J$ that the Poincaré polynomial of every finite Weyl parabolic quotient $W^J$ is symmetric and unimodal (and its Bruhat poset is strongly Sperner).

Thus, in the mathematical literature, the truth of ABR Conjecture 5.3 (and hence the equivalent Conjectures 5.1 and 5.2) is already implied by Stanley's geometric Hard Lefschetz framework, whereas elementary purely combinatorial proofs (analogous to O'Hara's combinatorial proof of Sylvester's theorem) remain notably difficult. The unconditional proof formalized in this repository follows the **Hard Lefschetz + Kostant Lie algebra cohomology** route—completely algebraized so that it requires zero external geometric axioms.

---

## 2. Achievements & Significance for Formalized Mathematics

Even though the underlying mathematical truth belongs to the Stanley (1980) Hard Lefschetz paradigm, formalizing this proof unconditionally in Lean 4 represents a substantial contribution to mechanized algebraic combinatorics and Lie theory:

### 2.1 First-Principles Purely Algebraic Hard Lefschetz & Kostant Cohomology in Lean 4
Mathlib4 does not currently contain complex manifold Hodge theory, Kähler Hard Lefschetz, compact homogeneous de Rham cohomology, or Kostant's Lie algebra cohomology theorem. Rather than axiomatizing any of these deep results, this repository develops **23,651 lines of self-contained, zero-`sorry` Lean 4 code** that proves the entire geometric-cohomological machine purely algebraically on finite-dimensional complex exterior algebras, using the reductive decomposition $\mathfrak{g} = \mathfrak{l} \oplus \mathfrak{m}$ with $\mathfrak{m} = \mathfrak{u}_+ \oplus \mathfrak{u}_-$ ($\mathfrak{u} := \mathfrak{u}_+$):
- Explicit matrix realization of $\mathfrak{so}(2n+1, \mathbb{R})$, root basis, parabolic $\mathrm{ad}(z)$-grading, and normalized invariant trace form $\frac{1}{2}\mathrm{tr}(AB)$ (`FlagMajor/SoLieAlgebra.lean`);
- Type $B_n$ parabolic minimal-length coset representatives $W^J$ and **Kostant's Norm Lemma** via signed tournaments and Abel summation (`FlagMajor/ParabolicWeyl.lean`);
- Finite-dimensional Hermitian exterior algebra, **Hodge harmonic decomposition**, **filtered cochain collapse**, and the **homogeneous Kähler Hard Lefschetz theorem** on $(\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}$ (`FlagMajor/ExtAlgebra.lean`, `FlagMajor/KahlerLefschetz.lean`);
- **Kostant's Laplacian formula**, highest-weight eigenvalues, Schur harmonic multiplicity, and the **Koszul tensor isomorphism** (`FlagMajor/KostantLaplacian.lean`, `FlagMajor/BettiIdentity.lean`).

### 2.2 Reusable Classical Theorems Formalized Along the Way
The repository also establishes several standalone classical theorems currently missing from Mathlib4, all verified with only standard Lean axioms:
- **Sylvester's theorem** (symmetric unimodality of Gaussian $q$-binomials $\binom{n}{k}_q$) and **Hughes's theorem** (symmetric unimodality of $\prod_{j=1}^n (1+q^j)$) via $\mathfrak{sl}_2$ representations (`FlagMajor/Sl2Unimodal.lean`, `FlagMajor/Reductions.lean`);
- **Almkvist's inner unimodality theorem (1989)** for $C_m(q) = \prod_{j=2}^m (1+q^j)$ for all $m \ge 19$, proved from first principles using real Fourier integrals, AM–GM, and Dirichlet kernels for $m \ge 60$ plus kernel-verified base-$2^{64}$ Kronecker checks for $19 \le m \le 59$ (`FlagMajor/Almkvist.lean`), independently resolving 75% of the $(n, k)$ grid and the entire $k = 1$ column;
- **Stanley's product theorem** preserving symmetric unimodality under multiplication of nonnegative-coefficient polynomials (`FlagMajor/Reductions.lean`);
- **ABR Theorems 3.3 and 4.2** expressing `fmaj` generating polynomials over inverse descent classes of $B_n$ as explicit products of $P_{m_{t+1}, m_t}(q)$ (`FlagMajor/DescentClass.lean`).

### 2.3 Extensible Blueprint for Generalized Flag Varieties
The algebraic pipeline developed here (*relative Chevalley–Eilenberg complex + Kostant Laplacian + Koszul isomorphism + algebraic Hard Lefschetz*) is modular and generalizes cleanly beyond the single type-$B_n$ maximal parabolic $SO(2n+1)/(U(n-k) \times SO(2k+1))$. With appropriate root-system instantiations, the same architecture can formalize Poincaré polynomial unimodality across other classical generalized flag manifolds $G/P$ (types $A_n, C_n, D_n$) and broader consequences of Stanley (1980), such as the Erdős–Moser conjecture.

### 2.4 Scope Note
In ABR (2006), Conjectures 5.1 and 5.2 are stated for both the flag-major index `fmaj` and the type-$B$ Coxeter length $\ell_B$ (which are equidistributed over inverse descent classes by ABR Theorems 3.3 and 4.2). In this repository, `lengthB` is defined in `FlagMajor/SignedPerm.lean`, while `DescentClass.lean` and `Conjecture.lean` formalize ABR Theorems 3.3 / 4.2 and Conjectures 5.1–5.2 specifically for `fmajGeneratingPoly` alongside the full polynomial Conjecture 5.3.

---

## 3. Detailed Proof Architecture

The uniform proof of Conjecture 5.3 (`FlagMajor.abrPoly_symmetricUnimodal_kahler`) connects combinatorics, Weyl groups, Lie algebra cohomology, and Hard Lefschetz in four steps:

1. **Parabolic Weyl Cosets & Kostant's Norm Lemma (`FlagMajor/ParabolicWeyl.lean`)**
   - Formalizes `MinCosetRep n k` (the minimal-length coset representatives $W^J$ for $W(B_n)/(S_{n-k} \times W(B_k))$) and each representative's inversion root set `phiW w` ($\Phi_w \subseteq \Phi(\mathfrak{u})$).
   - Proves **Kostant's Norm Lemma** (`kostant_norm_le`, `kostant_norm_eq_iff`, `kostant_norm_phiU_eq_iff`): for every $S \subseteq \Phi(\mathfrak{u})$, letting $\langle S \rangle := \sum_{\alpha \in S} \alpha$,

     $$
     \|\rho - \langle S \rangle\|^2 \le \|\rho\|^2,
     $$

     with equality if and only if $S = \Phi_w$ for a unique $w \in W^J$.
   - Proves the **Poincaré polynomial identity** (`sum_minCoset_X_pow_eq_abrPoly`, `card_minCoset_eq_abrPoly_coeff`, `card_phiU_eq_abrPoly_natDegree`):

     $$
     \sum_{w \in W^J} q^{|\Phi_w|} = P_{n,k}(q), \qquad [q^p] P_{n,k}(q) = \#\{w \in W^J \mid |\Phi_w| = p\}, \qquad \deg P_{n,k} = |\Phi(\mathfrak{u})|.
     $$

2. **Kostant's Laplacian Formula & Harmonic Multiplicity (`FlagMajor/KostantLaplacian.lean`)**
   - Defines the single-sided nilradical differential $d_{\mathfrak{u}}$ on $\Lambda^\bullet \mathfrak{u}^*$ and its Hodge Laplacian $\Delta_{\mathfrak{u}} = d_{\mathfrak{u}} d_{\mathfrak{u}}^\dagger + d_{\mathfrak{u}}^\dagger d_{\mathfrak{u}}$, and proves **Kostant's Laplacian formula** (`laplacianU_eq_kostant`) relating $\Delta_{\mathfrak{u}}$ to the Levi Casimir operator.
   - Deduces the highest-weight eigenvalue formula (`laplacianU_of_isHWVec`): on any $\mathfrak{l}$-highest-weight vector $v$ of weight $\mu$,

     $$
     \Delta_{\mathfrak{u}} v = \frac{1}{2}\bigl(\|\rho\|^2 - \|\rho + \mu\|^2\bigr)\,v.
     $$

   - Combines this with `kostant_norm_phiU_eq_iff` to decompose $\ker(\Delta_{\mathfrak{u}})$ orthogonally into pairwise non-isomorphic irreducible Levi modules generated by $e_{\Phi_w}$ ($w \in W^J$), obtaining exact Schur-lemma dimensions for $\mathfrak{l}$-equivariant endomorphisms (`homLSubspace_eq_bot_of_ne`, `finrank_homLSubspace_diag`).

3. **Koszul Isomorphism, Filtration Collapse & Betti Identity (`FlagMajor/BettiIdentity.lean`)**
   - Proves $d_{\mathfrak{u}}^2 = 0$ (`dU_sq`) and constructs the **Koszul tensor isomorphism**

     $$
     \mathrm{koszulEquiv} : \Lambda^\bullet \mathfrak{m}^* \xrightarrow{\;\sim\;} \mathrm{End}_{\mathbb{C}}(\Lambda^\bullet \mathfrak{u}^*),
     $$

     intertwining the Levi action and mapping the uncoupled Laplacian $\Delta_0$ to $\Delta_{\mathfrak{u}} \circ (\cdot) + (\cdot) \circ \Delta_{\mathfrak{u}}$.
   - Shows that odd-degree $\Delta_0$-harmonics vanish (`invDeg_odd_inf_ker_laplacian0_eq_bot`) and even-degree $\Delta_0$-harmonics have dimension $\#\{w \in W^J \mid |\Phi_w| = p\}$ (`finrank_invDeg_even_inf_ker_laplacian0`).
   - Splits $d_{\mathrm{unscaled}} = d_0 + d_{\mathrm{cross}}$, proves $d_0$ preserves the `posWeight` filtration while $d_{\mathrm{cross}}$ strictly increases it, and applies `hodge_ker_laplacian` and `filtered_collapse` to obtain the **Betti number identity** (`cochainBetti_dUnscaled_eq_card_minCoset`):

     $$
     \beta_{2p}\!\left((\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}, d_{\mathrm{unscaled}}\right) = \#\{w \in W^J \mid |\Phi_w| = p\}.
     $$

4. **Hard Lefschetz Rising Inequality & Unconditional Unimodality (`FlagMajor/KahlerLefschetz.lean`, `FlagMajor/Conjecture.lean`)**
   - Constructs the Kähler $\mathfrak{sl}_2$-triple $(L, \Lambda, H)$ on $(\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}$ commuting with the Kähler Laplacian, yielding the Hard Lefschetz rising inequality `cochainBetti_dUnscaled_rising` for $p \le |\Phi(\mathfrak{u})|/2$.
   - Combines `cochainBetti_dUnscaled_rising`, `cochainBetti_dUnscaled_eq_card_minCoset`, `card_minCoset_eq_abrPoly_coeff`, `card_phiU_eq_abrPoly_natDegree`, and `abrPoly_palindromic` to prove `abrPoly_symmetricUnimodal_kahler` unconditionally for all $k \le n$, immediately establishing Conjectures 5.3, 5.2, and 5.1.

---

## 4. Verification & Audit Metrics

Verified on `leanprover/lean4:v4.35.0` with Mathlib `v4.35.0` (`requiresModuleSystem = true`, `autoImplicit = false`, `maxSynthPendingDepth = 3`):

- **Build status**: All 16 modules compile cleanly with **0 errors and 0 warnings**.
- **Peak memory**: Sequential single-threaded build (`lean -j 1`) peaks at **1.66 GiB RSS** (`ParabolicWeyl.lean`), with all modules staying within 1.36–1.66 GiB.
- **Static audit**: `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`.
- **Axiom check (`#print axioms`)**: Every main theorem (`abrPoly_symmetricUnimodal_all`, `abrPoly_symmetricUnimodal_kahler`, `fmaj_descent_symmetricUnimodal_all`, `fmaj_withLast_symmetricUnimodal_all`, `fmaj_iff_abrPoly`, `cochainBetti_dUnscaled_eq_card_minCoset`, `cochainBetti_dUnscaled_rising`, `sum_minCoset_X_pow_eq_abrPoly`, `laplacianU_eq_kostant`, `kostant_norm_phiU_eq_iff`) depends exclusively on `[propext, Classical.choice, Quot.sound]`.
