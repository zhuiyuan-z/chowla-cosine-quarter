# Chowla 余弦和问题的无对数四分之一次方下界

[English](README.md) · [中文证明 PDF](docs/ChowlaProof.pdf) · [LaTeX 源文件](docs/ChowlaProof.tex) · [英文证明导读](docs/proof.md) · [Lean 证明](ChowlaQuarter.lean#L1311) · [验证记录](verification.txt)

设 $S$ 为非空有限正整数集，$N=|S|$。存在实数 $\theta$ 使得

$$
\sum_{a\in S}\cos(a\theta)
< -\left(\frac{N}{8\cdot 10^{12}}\right)^{1/4}.
$$

也就是说，总能找到一个角度，使余弦和取到负值，且该负值的绝对值至少达到 $N^{1/4}$ 量级。这个估计对所有这样的集合成立，不限制最大频率。常数尚未优化。

## 与已有工作的关系

[Shankar 的四分之一次方预印本](https://arxiv.org/abs/2611.11144v1)给出了一般情形下 $(N/\log(2N))^{1/4}$ 量级的下界，并在部分情形下去掉了对数项。本稿沿用该文第 2、4 节的可逆核，在三点高度的中间点进行反射配对，用两个固定阈值控制高度差，再利用素数阶群上的平移距离得到矛盾。这个推导在一般情形下也不需要对数项。

之前的[反例](https://github.com/shengtongz/chowla-cosine-counterexample)否定了对所有集合都成立的平方根量级下界。这里证明的指数是 $1/4$，与该反例相容。最优指数仍有待研究。

## 如何核对命题

三个定理均位于 `PhasePath` 命名空间，后两项直接使用 Mathlib 的 `Real.cos`。

| 声明 | 含义 |
| --- | --- |
| [`chowla_floor`](ChowlaQuarter.lean#L1270) | 如果 $K\ge 0$，且余弦和对所有角度都不小于 $-K$，则 $N<8\cdot 10^{12} K^4$。 |
| [`chowla_quarter`](ChowlaQuarter.lean#L1296) | 以 $2\pi t$ 表示角度，给出满足严格不等式的实数 $t$ 的存在性。 |
| [`chowla_radians`](ChowlaQuarter.lean#L1311) | 直接以弧度 $\theta$ 表示角度，得到本文开头的结论。 |

## 如何复现

在装有 Bash、Git、Elan 和 `sha256sum` 的 Linux 环境下执行以下命令。项目固定了 Lean 4.33.1 和 [Mathlib v4.33.1 的具体提交](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)。

```bash
git clone https://github.com/zhuiyuan-z/chowla-cosine-quarter.git
cd chowla-cosine-quarter
lake exe cache get
bash verify.sh
```

如果已有相同依赖的可信 Lake 项目，可在本仓库下执行 `bash verify.sh /path/to/project`。仓库的[验证记录](verification.txt)来自这种运行方式。

脚本会将本仓库的 Lean 文件复制到新目录，编译时把警告视为错误，检查三项定理的公理依赖，并用 `leanchecker` 重放本模块。三项定理报告的公理均为 `propext`、`Classical.choice` 和 `Quot.sound`。重放使用 Lean 自身的内核，信任已导入的库。

## 发布与复核

本研究草稿由 [@zhuiyuan-z](https://github.com/zhuiyuan-z) 发布。OpenAI Codex 参与了论证推导、Lean 形式化、验证和文稿整理。机器核验覆盖 Lean 中的形式化命题。文字论证仍需独立审阅，尚未经过同行评议，也尚未确认首创性。欢迎通过 [Issues](https://github.com/zhuiyuan-z/chowla-cosine-quarter/issues) 提交复现记录、勘误或相关文献。
