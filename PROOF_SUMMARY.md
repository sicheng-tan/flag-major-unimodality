# Adin–Brenti–Roichman Flag-Major 单峰性猜想全量形式化说明

## 1. 成果总览

本项目在 Lean 4（`v4.35.0`）与 Mathlib4（`v4.35.0`）环境下，针对型 $B_n$ 迷向 Grassmannian $OG(n-k, 2n+1) \cong SO(2n+1)/(U(n-k) \times SO(2k+1))$，通过纯代数方式形式化了**齐性 Kähler Hard Lefschetz 定理**与 **Kostant 李代数上同调定理**，无条件完成 **Adin–Brenti–Roichman（JCTA 2006）猜想 5.1、5.2、5.3**（`fmaj` 版本）的全量形式化证明。

> **数学背景与范围说明**：
> - 约化多项式 $P_{n,k}(q) = \begin{bmatrix} n \\ k \end{bmatrix}_q \prod_{j=k+1}^n (1+q^j)$ 恰好是型 $B_n$ 极大抛物商 $W(B_n)/(S_{n-k} \times W(B_k))$ 的 Poincaré 多项式（即 $OG(n-k, 2n+1)$ 的偶次上同调 Poincaré 多项式 $\sum_p \beta_{2p} q^p$），其对称单峰性在几何上可由 Stanley（1980）的广义旗流形 Hard Lefschetz 定理导出。由于 Mathlib4 尚未包含复流形 Hodge 理论、Kähler Hard Lefschetz 或 Kostant 李代数上同调，本项目从第一性原理出发，在约化分解 $\mathfrak{g} = \mathfrak{l} \oplus \mathfrak{m}$（$\mathfrak{m} = \mathfrak{u}_+ \oplus \mathfrak{u}_-$，简记 $\mathfrak{u} := \mathfrak{u}_+$）上以纯代数方式完整搭建了上述全套理论。
> - 原论文 ABR（2006）的猜想 5.1 与 5.2 同时涉及 `fmaj` 与型 $B_n$ 的 Coxeter 长度 $\ell_B$（二者在逆下降类上同分布）。本仓库在 `FlagMajor/SignedPerm.lean` 中定义了 `lengthB`，主定理与 ABR 定理 3.3 / 4.2 针对 `fmajGeneratingPoly` 及多项式猜想 5.3 完成形式化。

### 核心验证指标

| 检查项 | 结果 |
| :--- | :--- |
| Lean 源文件规模 | **16 个文件，共 23,651 行**（`FlagMajor.lean` + `FlagMajor/*.lean`） |
| 禁用项审计（`sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `opaque`） | **全部 0 处** |
| 公理核查（`#print axioms`） | 仅依赖 Lean 4 标准基础公理 `[propext, Classical.choice, Quot.sound]` |
| 单线程构建峰值内存 | `lean -j 1` 下各模块峰值 RSS 介于 1.36–1.66 GiB（最高 `ParabolicWeyl.lean` 1.66 GiB） |
| 工具链与配置 | `leanprover/lean4:v4.35.0`、Mathlib `v4.35.0`、`requiresModuleSystem = true`、`autoImplicit = false`、`maxSynthPendingDepth = 3` |

### 最终主定理（无条件、零 `sorry`）

主要位于 `FlagMajor/Conjecture.lean` 与 `FlagMajor/BettiIdentity.lean`（命名空间 `FlagMajor`）：

- **Conjecture 5.3（约化多项式对称单峰性）**：
  - `FlagMajor.abrPoly_symmetricUnimodal_all : ∀ n, abrPoly_symmetricUnimodal n`（`FlagMajor/Conjecture.lean`）
  - `FlagMajor.abrPoly_symmetricUnimodal_kahler (n k : ℕ) (hk : k ≤ n) : SymmetricUnimodalPoly (abrPoly n k)`（`FlagMajor/BettiIdentity.lean`，对所有 $k \le n$ 给出统一的齐性 Kähler / Kostant 证明）
- **Conjecture 5.2（超八面体群 $B_n$ 逆下降类 `fmaj` 对称单峰性）**：
  - `FlagMajor.fmaj_descent_symmetricUnimodal_all : ∀ n, fmaj_descent_symmetricUnimodal n`
- **Conjecture 5.1（固定末位逆下降类 `fmaj` 平移对称单峰性）**：
  - `FlagMajor.fmaj_withLast_symmetricUnimodal_all : ∀ n, fmaj_withLast_symmetricUnimodal n`
- **三猜想双向等价定理**：
  - `FlagMajor.fmaj_iff_abrPoly`

---

## 2. 模块清单

| 文件路径 | 行数 | 核心内容与说明 | `sorry` |
| :--- | ---: | :--- | ---: |
| `FlagMajor.lean` | 21 | 顶层汇总入口，导出全部 15 个子模块 | 0 |
| `FlagMajor/Unimodal.lean` | 291 | `PalindromicPoly`、`UnimodalPoly`、`SymmetricUnimodalPoly`、`ShiftedSymmetricUnimodalPoly` | 0 |
| `FlagMajor/Sl2Unimodal.lean` | 1,034 | 基于 `Mathlib.Algebra.Lie.Sl2` 的 Proctor 单峰性引擎、Hughes 定理与 Sylvester 定理核心 | 0 |
| `FlagMajor/QBinomial.lean` | 175 | $[n]_q$、$[n]!_q$、高斯二项式 $\begin{bmatrix} n \\ k \end{bmatrix}_q$ 与 `abrPoly n k` | 0 |
| `FlagMajor/SignedPerm.lean` | 197 | 超八面体群 $B_n$、`desB`、`majA`、`fmaj`、`lengthB` | 0 |
| `FlagMajor/CoeffList.lean` | 697 | `abrPoly` 可计算系数列表及等价判定 | 0 |
| `FlagMajor/Reductions.lean` | 2,034 | 回文性、次数公式、Stanley 乘积定理、$q^2$ 换元分解（50% 网格）与 $C_m$ 桥接框架 | 0 |
| `FlagMajor/DescentClass.lean` | 2,356 | ABR 定理 3.3 与 4.2 的初等双射与裂项证明（`fmaj_descentClass_eq`、`fmaj_descentClassWithLast_eq`） | 0 |
| `FlagMajor/Almkvist.lean` | 1,885 | Almkvist（1989）内单峰性定理（覆盖 75% 网格 + 完整 $k = 1$ 列） | 0 |
| `FlagMajor/ExtAlgebra.lean` | 1,174 | 复外代数 `ExtSpace`、生成/湮灭算子 `extE`/`extI`、Hermitian 内积与伴随 `extAdjoint`、Hodge 定理与滤过塌缩 | 0 |
| `FlagMajor/SoLieAlgebra.lean` | 1,751 | $\mathfrak{so}(2n+1, \mathbb{R})$ 显式矩阵根系、`rootMat`、抛物分次权 `zWeight` 与正规化不变迹双线性形式 `soForm`（$\frac{1}{2}\operatorname{tr}(AB)$） | 0 |
| `FlagMajor/KahlerLefschetz.lean` | 3,540 | 相对 Chevalley–Eilenberg 复形 $(\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}$ 与齐性 Kähler Hard Lefschetz 递增定理 | 0 |
| `FlagMajor/ParabolicWeyl.lean` | 3,251 | 型 $B_n$ 抛物最小长度陪集代表元 $W^J$、**Kostant 范数引理**与 **Poincaré 多项式恒等式** | 0 |
| `FlagMajor/KostantLaplacian.lean` | 2,840 | $\mathfrak{u}$-Chevalley–Eilenberg Laplacian、**Kostant Laplacian 恒等式**、最高权与 Schur 引理调和维数 | 0 |
| `FlagMajor/BettiIdentity.lean` | 2,141 | **Koszul 张量同构**、退化微分 $\Delta_0$ 调和维数、`posWeight` 滤过塌缩、**Betti 数恒等式**与 `abrPoly_symmetricUnimodal_kahler` | 0 |
| `FlagMajor/Conjecture.lean` | 264 | Conjectures 5.1–5.3 无条件主定理与等价性定理 | 0 |

---

## 3. 核心证明路线（齐性 Kähler Hard Lefschetz + Kostant 上同调）

### 第一步：`FlagMajor/ParabolicWeyl.lean` — Kostant 范数引理与 $W^J$ Poincaré 多项式
1. 形式化型 $B_n$ 抛物商 $W(B_n)/(S_{n-k} \times W(B_k))$ 的最小长度陪集代表元 `MinCosetRep n k`（记作 $W^J$）及其反演根集 $\Phi_w \subseteq \Phi(\mathfrak{u})$（`phiW w`）。
2. 证明 **Kostant 范数引理**（`kostant_norm_le`、`kostant_norm_eq_iff`、`kostant_norm_phiU_eq_iff`）：对任意根子集 $S \subseteq \Phi(\mathfrak{u})$，记 $\langle S \rangle := \sum_{\alpha \in S} \alpha$，则
   $$\|\rho - \langle S \rangle\|^2 \le \|\rho\|^2,$$
   且等号成立当且仅当存在唯一 $w \in W^J$ 使得 $S = \Phi_w$。
3. 证明 **Poincaré 多项式恒等式**（`sum_minCoset_X_pow_eq_abrPoly`、`card_minCoset_eq_abrPoly_coeff`、`card_phiU_eq_abrPoly_natDegree`）：
   $$\sum_{w \in W^J} q^{|\Phi_w|} = P_{n,k}(q), \qquad [q^p] P_{n,k}(q) = \#\{w \in W^J \mid |\Phi_w| = p\}, \qquad \deg P_{n,k} = |\Phi(\mathfrak{u})|.$$

### 第二步：`FlagMajor/KostantLaplacian.lean` — Kostant Laplacian 恒等式与调和空间分解
1. 定义 $\mathfrak{u}$-Chevalley–Eilenberg 微分 $d_{\mathfrak{u}}$ 及其 Hodge Laplacian $\Delta_{\mathfrak{u}} = d_{\mathfrak{u}} d_{\mathfrak{u}}^\dagger + d_{\mathfrak{u}}^\dagger d_{\mathfrak{u}}$，并证明 **Kostant Laplacian 公式**（`laplacianU_eq_kostant`）。
2. 导出最高权向量上的本征值公式（`laplacianU_of_isHWVec`）：最高权为 $\mu$ 的 $\mathfrak{l}$-最高权向量 $v$ 满足 $\Delta_{\mathfrak{u}} v = \frac{1}{2}(\|\rho\|^2 - \|\rho + \mu\|^2)\, v$。
3. 结合 `kostant_norm_phiU_eq_iff` 证出 $\ker(\Delta_{\mathfrak{u}})$ 正交分解为由各 $e_{\Phi_w}$（$w \in W^J$）生成的两两正交、不可约且不同构的 Levi 模直和，进而由 Schur 引理得到 Levi-等变自同态空间的精确维数（`homLSubspace_eq_bot_of_ne`、`finrank_homLSubspace_diag`）。

### 第三步：`FlagMajor/BettiIdentity.lean` — Koszul 同构、滤过塌缩与 Betti 数恒等式
1. 证明 $d_{\mathfrak{u}}^2 = 0$（`dU_sq`），构造 **Koszul 张量同构** $\mathrm{koszulEquiv} : \Lambda^\bullet \mathfrak{m}^* \xrightarrow{\sim} \operatorname{End}_{\mathbb{C}}(\Lambda^\bullet \mathfrak{u}^*)$，精确交织左右 Levi 作用并将退化微分 $d_0 = d_+ + d_-$ 的 Laplacian $\Delta_0$ 化为左、右 $\Delta_{\mathfrak{u}}$ 之和。
2. 结合 Schur 维数定理，证明奇数次 $\Delta_0$-调和子空间为零（`invDeg_odd_inf_ker_laplacian0_eq_bot`），偶数次 $\Delta_0$-调和子空间维数等于 $\#\{w \in W^J \mid |\Phi_w| = p\}$（`finrank_invDeg_even_inf_ker_laplacian0`）。
3. 将微分拆分为 $d_{\mathrm{unscaled}} = d_0 + d_{\mathrm{cross}}$，证明 $d_0$ 保持正权滤过 `posWeight` 而 $d_{\mathrm{cross}}$ 严格提高 `posWeight`，调用 `hodge_ker_laplacian` 与 `filtered_collapse` 证出 **Betti 数恒等式**（`cochainBetti_dUnscaled_eq_card_minCoset`）：
   $$\beta_{2p}\!\left((\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}, d_{\mathrm{unscaled}}\right) = \#\{w \in W^J \mid |\Phi_w| = p\}.$$

### 第四步：`FlagMajor/KahlerLefschetz.lean` 与 `FlagMajor/Conjecture.lean` — Hard Lefschetz 递增与主定理收尾
1. 在 $(\Lambda^\bullet \mathfrak{m}^*)^{\mathfrak{l}}$ 上构造与 Kähler Laplacian 交换的 $\mathfrak{sl}_2$-三元组 $(L, \Lambda, H)$，证出偶次 Betti 数在前半段 $p \le |\Phi(\mathfrak{u})|/2$ 的单调递增不等式（`cochainBetti_dUnscaled_rising`）。
2. 联立 `cochainBetti_dUnscaled_rising`、`cochainBetti_dUnscaled_eq_card_minCoset`、`card_minCoset_eq_abrPoly_coeff`、`card_phiU_eq_abrPoly_natDegree` 与回文性 `abrPoly_palindromic`，无条件证出对所有 $k \le n$ 成立的 `abrPoly_symmetricUnimodal_kahler`，并经 `FlagMajor/Conjecture.lean` 导出 Conjectures 5.3、5.2 与 5.1。
