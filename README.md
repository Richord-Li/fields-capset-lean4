# FieldsCapSet: Cap Set 问题与有限域定量 Roth 定理从零形式化证明（Lean 4）

[![Lean 4 Formal Verification](https://github.com/Richord-Li/fields-capset-lean4/actions/workflows/formal-verify.yml/badge.svg)](https://github.com/Richord-Li/fields-capset-lean4/actions/workflows/formal-verify.yml)
![Lean Version](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Dependencies](https://img.shields.io/badge/Mathlib-Zero_Dependencies-success)
![Sorry Count](https://img.shields.io/badge/sorry_%2F_axiom-0-brightgreen)
![Kernel Checked](https://img.shields.io/badge/leanchecker-Verified-brightgreen)
![License](https://img.shields.io/badge/License-MIT-lightgrey)

> **Zero-Dependency, Zero-`sorry` Formalization of the Croot–Lev–Pach / Ellenberg–Gijswijt Cap Set Theorem (*Annals of Mathematics*, 2017), Quantitative Finite-Field Roth Theorem, Sharp Low-Dimensional Extremals ($n=1,2,3$), Pellegrino's 20-Cap ($n=4$), and Hill / Calderbank–Fishburn's 112-Cap Galois Orbit Lower Bound ($n=6$) in Pure Lean 4 (`Init` only).**

---

## 一、项目背景与设计特色

在加性组合与解析数论的菲尔兹奖主脉络（**Klaus Roth 1958 菲奖 $\to$ Timothy Gowers 1998 菲奖 $\to$ Terence Tao 2006 菲奖**）中，有限域模型 $\mathbb{F}_3^n$ 上的 **Cap Set 问题**（无非平凡三项等差数列子集的最大规模 $c(n)$ 是否满足指数衰减 $c(n) \le \alpha^n, \alpha < 3$）曾悬置二十余年，直至 2016–2017 年由 Croot–Lev–Pach 与 Ellenberg–Gijswijt 引入多项式切片秩方法攻克并发表于 ***Annals of Mathematics***。与此同时，渐近底数 $c_{\mathrm{cap}} = \lim_{n \to \infty} c(n)^{1/n}$ 的精确值至今仍是顶级开放问题（当前人类已知最佳范围 $2.2202 \le c_{\mathrm{cap}} \le 2.7551046\dots$）。

本仓库**不依赖 Mathlib 或任何第三方包**（`lake-manifest.json` 外部依赖为空），直接基于 **Lean 4.36.0** 核心库 `Init` 从零手写 **3,000+ 行**依值类型论证明代码，完整构建并通过了 `leanchecker` 独立参考内核复验：

1. **100% 自包含且零黑盒**：从三元域 $\mathbb{F}_3$ 归纳定义、无 `Fin` 下标线性代数、多元 Lagrange/单项式插值反演到纯自然数鞍点生成函数，每一条引理均直达 CIC 类型论内核。
2. **纯构造性上界（连 `Classical.choice` 亦无需使用）**：多项式方法主定理 `capset_polynomial_bound` 与 12 位精度指数上界 `capset_bound_12digits` 在 `#print axioms` 下仅依赖 `[propext, Quot.sound]`。
3. **双向夹逼闭环**：除 *Annals* 指数上界与构造性定量有限域 Roth 定理外，同步完成了 $n=1,2,3$ 的精确最大极值紧证明（其中 $n=3 \implies |A| \le 9$ 通过 $\mathrm{AG}(3,3)$ 全部 39 张仿射平面的 $360 \le 338$ 凸性双计数反证完成）、$n=4$ 椭圆二次锥面 **20-Cap**，以及 $n=6$ 基于 $\mathbb{F}_{3^6} = \mathbb{F}_3[x]/(x^6+x+2)$ 14 阶伽罗瓦算子与六层归纳三叉字典树 `VecTrie` 的 **112-Cap** 及 $112^t$ 张量积渐近下界族。

---

## 二、核心形式化定理与公理审计表

| 定理名称 | 所在模块 | 数学命题摘要 | `#print axioms` 内核依赖 |
| :--- | :--- | :--- | :--- |
| `kernel_hamming_bound` | `FieldsCapSet/LinearAlgebra.lean` | $\mathbb{F}_3^s$ 上 $r$ 个齐次线性方程存在公共核向量 $c$ 满足 $\operatorname{weight}(c) + r \ge s$ | `[propext, Quot.sound]` |
| `diagonal_rank_bound` | `FieldsCapSet/LinearAlgebra.lean` | 无重集 $\Sigma$ 上非零对角阵若可表为 $K$ 个秩 1 项之和，则 $\lvert\Sigma\rvert \le K$ | `[propext, Quot.sound]` |
| `capset_polynomial_bound` | `FieldsCapSet/PolynomialMethod.lean` | **Ellenberg–Gijswijt 核心上界**：$\forall A \subseteq \mathbb{F}_3^n,\; \operatorname{IsCapSet}(A) \implies \lvert A\rvert \le 3 m_n$ | `[propext, Quot.sound]` |
| `capset_bound_12digits` | `FieldsCapSet/AsymptoticAndRoth.lean` | **12 位精度指数上界**：$\lvert A\rvert \cdot 6953815548190681^n \le 3 \cdot 19158489294939613^n$（底数 $\approx 2.7551046130242$） | `[propext, Quot.sound]` |
| `capset_bound_2755105` | `FieldsCapSet/AsymptoticAndRoth.lean` | **十进制指数上界**：$\lvert A\rvert \cdot 1000000^n \le 3 \cdot 2755105^n$（即 $\lvert A\rvert \le 3 \cdot 2.755105^n$） | `[propext, Quot.sound]` |
| `finite_field_roth_theorem` | `FieldsCapSet/AsymptoticAndRoth.lean` | **定量有限域 Roth 定理**：$\forall M \ge 1, n \ge 35M$，密度 $\ge 1/M$ 的子集必含非平凡三项等差数列 | `[propext, Classical.choice, Quot.sound]` |
| `capset_dim1_max` / `capset_dim2_max` | `FieldsCapSet/ExtremalConstructions.lean` | 低维紧上界：$n=1 \implies \lvert A\rvert \le 2$；$n=2 \implies \lvert A\rvert \le 4$（均附达界构造） | `[propext, Quot.sound]` |
| `capset_dim3_max` / `cap3_opt_isCapSet` | `FieldsCapSet/ExtremalConstructions.lean` | 3 维紧极值：抛物面构造达界 $9$，且由 39 平面双计数证得 $\forall A \subseteq \mathbb{F}_3^3,\; \lvert A\rvert \le 9$ | `[propext, Quot.sound]` |
| `cap4_20_isCapSet` | `FieldsCapSet/ExtremalConstructions.lean` | **Pellegrino 20-Cap**：椭圆二次锥面 $v_0^2 + v_1^2 + v_2 v_3 = 0$ 非零点集构成 $\mathbb{F}_3^4$ 中 20-Cap | `[propext, Quot.sound]` |
| `cap6_112_isCapSet` | `FieldsCapSet/ExtremalConstructions.lean` | **Hill / Calderbank–Fishburn 112-Cap**：$\mathbb{F}_3^6$ 中 14 阶伽罗瓦算子 8 轨道构造 112-Cap | `[propext, Classical.choice, Quot.sound]` |
| `capset_bidirectional_sandwich` | `FieldsCapSet/ExtremalConstructions.lean` | **双向渐近夹逼总定理**：在 $\mathbb{F}_3^{6t}$ 中同时确立 $112^t$ 显式下界族与 12 位精度指数上界 | `[propext, Classical.choice, Quot.sound]` |

> 注：全库 **0 个 `sorryAx`**、**0 个 `Lean.ofReduceBool`（未使用 `native_decide`）**、**0 个自定义 `axiom`**。

---

## 三、工程目录结构

```text
fields-capset-lean4/
├── FieldsCapSet.lean                     # 顶层汇总导出模块
├── FieldsCapSet/
│   ├── F3Vec.lean                        # F_3 域算术、归纳向量空间 Vec F3 n 与有限求和引理
│   ├── LinearAlgebra.lean                # 无 Fin 下标核空间 Hamming 下界与非零对角阵秩引理
│   ├── PolynomialMethod.lean             # 多元插值反演、双变量平移展开与 Ellenberg–Gijswijt 定理
│   ├── AsymptoticAndRoth.lean            # 纯自然数鞍点生成函数、12 位指数上界与有限域 Roth 定理
│   ├── ExtremalConstructions.lean        # n=1..3 紧极值、20-Cap、112-Cap (VecTrie) 与张量积下界
│   └── Audit.lean                        # 全定理 #check 与 #print axioms 内核公理审计脚本
├── scripts/
│   ├── verify_capset_bounds.py           # 连分数最优鞍点有理参数与 F_{3^6} 分圆陪集搜索验算脚本
│   └── extract_112cap.py                 # 14 阶伽罗瓦算子矩阵提取与低维极值预验算脚本
├── .github/workflows/formal-verify.yml   # GitHub Actions 云端自动形式化验证流水线
├── lakefile.toml                         # Lake 工程配置（零外部依赖）
├── lean-toolchain                        # 锁定 Lean 4 版本 (leanprover/lean4:v4.36.0)
└── LICENSE                               # MIT 开源许可证
```

---

## 四、本地一键复现检验

安装 [elan](https://github.com/leanprover/elan) 后，克隆本仓库并执行：

```bash
git clone https://github.com/Richord-Li/fields-capset-lean4.git
cd fields-capset-lean4

# 1. 全量编译形式化证明库
lake build

# 2. 打印所有核心定理类型签名与底层公理依赖
lake env lean FieldsCapSet/Audit.lean

# 3. 使用独立外部参考内核 leanchecker 从零复验全部 .olean 证明产物
lake env leanchecker FieldsCapSet
```

---

## 五、参考文献

1. E. Croot, V. F. Lev, and P. P. Pach, *"Progression-free sets in $\mathbb{Z}_4^n$ are exponentially small"*, **Annals of Mathematics** 185 (2017), 331–337.
2. J. S. Ellenberg and D. Gijswijt, *"On large subsets of $\mathbb{F}_q^n$ with no three-term arithmetic progression"*, **Annals of Mathematics** 185 (2017), 339–343.
3. K. F. Roth, *"On certain sets of integers"*, **Journal of the London Mathematical Society** 28 (1953), 104–109. (1958 Fields Medal work)
4. G. Pellegrino, *"Sul massimo ordine delle calotte in $S_{4,3}$"*, **Matematiche (Catania)** 25 (1971), 149–157.
5. R. Calderbank and P. C. Fishburn, *"Maximal three-independent subsets of $\{0,1,2\}^n$"*, **Designs, Codes and Cryptography** 4 (1994), 203–211.
