# A log-free quarter-power bound for Chowla’s cosine problem

[Lean proof](ChowlaQuarter.lean#L1296) · [Proof guide](docs/proof.md) · [中文说明](README.zh-CN.md) · [中文证明 PDF](docs/ChowlaProof.pdf) · [Verification log](verification.txt)

For every nonempty finite set $S$ of positive integers, there exists a real angle $\theta$ such that

$$
\sum_{a\in S}\cos(a\theta)
< -\left(\frac{|S|}{8\cdot 10^{12}}\right)^{1/4}.
$$

The bound holds uniformly in the largest frequency. The constant is explicit and has not been optimized.

## What the proof does

[Shankar’s November 2026 preprint](https://arxiv.org/abs/2611.11144v1) gives a general lower bound of order $(N/\log(2N))^{1/4}$ and log-free bounds in specific regimes. The argument here adapts the reversible phase kernel from Sections 2 and 4 of that paper. It pairs two conditional draws at the middle height of a triple and tests just two thresholds. A translation estimate on a prime-order group finishes the proof.

The result concerns the exponent $1/4$. It leaves the optimal exponent open. It is compatible with the [counterexample to the uniform square-root conjecture](https://github.com/shengtongz/chowla-cosine-counterexample).

## Check the statement

All three declarations are in the namespace `PhasePath`. The last two state the inequality directly using Mathlib’s `Real.cos`.

| Declaration | Meaning |
| --- | --- |
| [`chowla_floor`](ChowlaQuarter.lean#L1270) | A uniform lower floor $-K$ with $K\ge 0$ forces $|S|<8\cdot10^{12}K^4$. |
| [`chowla_quarter`](ChowlaQuarter.lean#L1296) | There is a real $t$ giving the bound with angle $2\pi t$. |
| [`chowla_radians`](ChowlaQuarter.lean#L1311) | There is a real $\theta$ giving the displayed inequality. |

## Reproduce the verification

Requires Bash, Git, an Elan installation and a Linux environment with `sha256sum`. The project pins Lean 4.33.1 and [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

```bash
git clone https://github.com/zhuiyuan-z/chowla-cosine-quarter.git
cd chowla-cosine-quarter
lake exe cache get
bash verify.sh
```

If you already have a trusted Lake project with these dependencies installed, run `bash verify.sh /path/to/project` instead. This is the route used for the [recorded run](verification.txt).

The script compiles the single source file in a new directory with warnings treated as errors. It checks each theorem’s axiom list and runs `leanchecker` to replay this module against its imports. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay uses Lean’s own kernel and trusts the imported libraries.

## Status and provenance

Published by [@zhuiyuan-z](https://github.com/zhuiyuan-z) as a research draft for independent review. OpenAI Codex participated in developing the argument, writing the Lean formalization, running the checks and drafting the exposition. The formal check covers the Lean statements. Peer review and priority assessment remain open. Corrections, related references and independent reproduction reports are welcome through [Issues](https://github.com/zhuiyuan-z/chowla-cosine-quarter/issues).

### References

- Benjamin Bedert, [Polynomial bounds for the Chowla Cosine Problem](https://arxiv.org/abs/2509.05260v3).
- Abhishek Shankar, [A Log-Free $n^{1/5}$ Bound for Chowla’s Cosine Problem](https://arxiv.org/abs/2609.05338).
- Abhishek Shankar, [A Quarter-Power Bound for Chowla’s Cosine Problem](https://arxiv.org/abs/2611.11144v1), especially Theorems 1.1 and 1.3 and Sections 2 and 4.
