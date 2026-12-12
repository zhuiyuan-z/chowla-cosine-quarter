# Proof of the quarter-power bound

[Statement and verification](../README.md) · [Formal proof](../ChowlaQuarter.lean) · [中文证明](ChowlaProof.pdf)

We show that a uniform lower floor for the cosine sum forces a fourth-power upper bound on the number of frequencies. The key estimate appears in Section 3. It uses the same two thresholds at every height, so its cost is independent of the ratio of the largest height to the smallest.

## 1. Reduce to an exact finite identity

Let $S$ be a nonempty finite set of positive integers. Put $N=|S|$, $A=S\cup(-S)$, $n=2N$, and

$$
F(t)=\sum_{a\in A}e^{2\pi iat}=2\sum_{a\in S}\cos(2\pi at).
$$

Suppose $F(t)\ge -K$ for all real $t$, with $K\ge 0$. Our goal is $n<10^{12}K^4$. If this fails, then $n+K^3>10^{12}K^4$, including when $K=0$ since $n>0$. By continuity choose $B>K$ with $n+B^3>10^{12}B^4$.

Take a prime $p>\max(2\max S,2(B+n))$. Work on $G=\mathbb Z/p\mathbb Z$ with normalized averages and convolution $(u*v)(x)=\mathbb E_y u(y)v(x-y)$. Sample $f(x)=F(x/p)$. The frequencies are nonzero and distinct modulo $p$. Character orthogonality gives

$$
\mathbb E f=0,\qquad f*f=f,\qquad \mathbb E f^2=f(0)=n.
$$

Set $q=B+f$, $C=q*q=B^2+f=q+b$, $b=B^2-B$. The function $q$ is even, strictly positive and maximized at zero. The inequality

$$
B^2+n=\mathbb E q^2\le q(0)\mathbb E q=(B+n)B
$$

implies $B\ge 1$, hence $b\ge 0$. In particular $q\le C$. We will derive a contradiction from $Z=\mathbb E(qC)=n+B^3>10^{12}B^4$.

Lean links · [sample expansion](../ChowlaQuarter.lean#L1200) · [convolution identity](../ChowlaQuarter.lean#L1235) · [strict slack](../ChowlaQuarter.lean#L1255)

## 2. A reversible kernel and two thresholds

Following [Shankar, Sections 2 and 4](https://arxiv.org/abs/2611.11144v1), define point probabilities

$$
\pi_x=\frac{q(x)C(x)}{pZ},\qquad
T_x(y)=\frac{q(y)q(x-y)}{pC(x)},\qquad
J(x,y)=\pi_xT_x(y)=\frac{q(x)q(y)q(x-y)}{p^2Z}.
$$

Each row $T_x$ sums to one by convolution. Symmetry of $J$ gives the path law $P(x,y,z)=\pi_y T_y(x)T_y(z)=\pi_x T_x(y)T_y(z)$. Write $J_2$ for the joint law of its endpoints. Let $d$ be the total variation distance between $J$ and $J_2$ (half the sum of absolute differences). Using $q/C\le 1$ gives

$$
J_2(x,z)=\frac{q(x)q(z)}{p^2 Z}\mathbb E_y
\left[q(x-y)q(z-y)\frac{q(y)}{C(y)}\right]
\le\frac{q(x)q(z)C(x-z)}{p^2 Z}.
$$

Subtract $J(x,z)$ and sum the positive part. This and the formula for $\pi$ give

$$
d\le bB^2/Z,\qquad
\alpha:=\mathbb E_\pi[b/C]=bB/Z,\qquad
\pi(C<100)\le100B/Z.
$$

The first two quantities are below $10^{-12}$ and the last is below $10^{-10}$.

Fix $\varepsilon=1/3600$ and $L=1+6\varepsilon$. Put

$$
R_x(y)=q(x-y)/C(y),\qquad
H(t)=\mathbf 1_{t>1+\varepsilon}+\mathbf 1_{t\ge1-\varepsilon}.
$$

Write $u=R_x(y)$, $v=R_x(z)$. The weight $W=Z\pi_xJ(y,z)/C(x)$ is symmetric in $y,z$ and $P=Wu$. Interchanging $y,z$ gives

$$
\sum_{x,y,z}W(u-v)(H(u)-H(v))=2\mathbb E_P[H(u)-H(v)]\le4d.
$$

Indeed the two expectations use $J$ and $J_2$, and $0\le H\le 2$. Every summand on the left is nonnegative. Consider the two disjoint events

- $U$ occurs when $u\le1+\varepsilon$ and $v>1+3\varepsilon$.
- $D$ occurs when $u\ge1-\varepsilon$ and $v<1-2\varepsilon$.

On each event the product $(u-v)(H(u)-H(v))$ is at least $\varepsilon u$. For $U$ use $v-u>2\varepsilon$. For $D$ use $(1-\varepsilon)u\ge(1-\varepsilon)^2>1-2\varepsilon$. Thus $\varepsilon(P(U)+P(D))\le4d$.

## 3. Pair draws at the middle height

Write $X=C(x)$, $Y=C(y)$ and $V=C(y-x)$. In both events $E_\pm(x,y)$ require $R_x(y)\le1+\varepsilon$ and $R_{y-x}(y)\ge1-\varepsilon$. Impose the following additional inequalities.

| Event | Upper pair | Lower pair |
| --- | --- | --- |
| $E_+$ | $X\ge LY$ | $Y\ge V$ |
| $E_-$ | $X\ge Y$ | $Y\ge LV$ |

For either sign, let $p_\pm(y)$ be the probability under $x\sim T_y$ and $m_\pm=\mathbb E_\pi p_\pm$. Require both $E_\pm(x,y)$ and $E_\pm(y-z,y)$ with the **same sign**. Conditional independence given $y$ and reflection $T_y(z)=T_y(y-z)$ make this event have mass $\mathbb E_\pi p_\pm^2\ge m_\pm^2$.

For either sign we have $C(x)\ge LC(z)$, $R_x(y)\le1+\varepsilon$, $R_z(y)\ge1-\varepsilon$. Unless $U$ occurs along $(x,y,z)$ or $D$ along $(z,y,x)$, these imply

$$
(1-2\varepsilon)C(x)\le q(z-x)=q(x-z)\le(1+3\varepsilon)C(z).
$$

This contradicts $(1-2\varepsilon)L>1+3\varepsilon$. Reversal preserves the full path law, so the union bound gives $\varepsilon m_\pm^2\le4d$. No reversal symmetry conditional on the paired event is needed.

Lean links · [pairing argument](../ChowlaQuarter.lean#L226) · [application to the kernel](../ChowlaQuarter.lean#L423)

## 4. Sort the heights and select a row

The triple $(X,Y,V)$ under $J$ is exchangeable. Swapping $x,y$ and replacing $y$ with $x-y$ preserve $J$ and induce the two transpositions needed to generate all six permutations. For each ordering consider the event

$$
b>\varepsilon X
\quad\text{or}\quad
\left[X\ge Y\ge V\ \text{ and }\ (X\ge LY\ \text{ or }\ Y\ge LV)\right].
$$

The first condition costs at most $\alpha/\varepsilon$ by Markov's inequality. If only the second condition holds, then $q(x-y)\le V\le Y$ and $q(x)=X-b\ge(1-\varepsilon)Y$. This forces one of the marked events from Section 3.

Outside the union over all orderings, each height $h$ satisfies $b\le\varepsilon h$, and the maximum is at most $L^2$ times the minimum. Since $(1-\varepsilon)/L^2>0.9963$ and $L^2<1.0034$, we obtain

$$
q(y)\ge0.9963X,\qquad 0.9963X\le q(x-y)\le1.0034X.
$$

Let $D(x,y)$ now denote the indicator of failure of these inequalities and $\beta=\mathbb E_J D$. The union bound yields

$$
\beta\le6(\alpha/\varepsilon+m_++m_-)
\le6\alpha/\varepsilon+12\sqrt{4d/\varepsilon}\le0.00145.
$$

When $D(x,z)=D(y,z)=0$, the two rows at $z$ are each between $0.9963$ and $1.0034$ times $q(z)/p$. Consequently, in every case,

$$
(T_x(z)-T_y(z))_+\le T_x(z)(D(x,z)+D(y,z)+0.0072).
$$

Sum in $z$ and average over $(x,y)\sim J$. This uses paths in the order $(y,x,z)$. The pair $(x,z)$ has law $J$ and $(y,z)$ has law $J_2$. Thus

$$
\rho:=\mathbb E_J\,\mathrm{TV}(T_x,T_y)\le 2\beta+2d+0.0072.
$$

Let $a_x$ and $b_x$ be the $T_x$ averages in $y$ of $\mathrm{TV}(T_x,T_y)$ and $D(x,y)$, respectively. The $\pi$ average of $2a_x+2b_x+\mathbf 1_{C(x)<100}$ is at most $2\rho+2\beta+10^{-4}<1/40$. Fix a row with $C(x)\ge100$, $a_x<1/80$ and $b_x<1/10$.

Write $\mu=T_x$ and let $S_0$ be the set of $y$ passing both tests in this row. We have $\mu(S_0)>9/10$, yet $p\mu(y)\ge0.9963^2 C(x)>10$ on $S_0$, so $|S_0|\le p/10$. Also $\mu(x)\le q(0)/p=(B+n)/p<1/2$.

Lean links · [failure probability](../ChowlaQuarter.lean#L838) · [row comparison](../ChowlaQuarter.lean#L928) · [selected row](../ChowlaQuarter.lean#L996)

## 5. Exclude the selected row by translating it

Define $s(t)=\sum_z|\mu(z+t)-\mu(z)|$. This function is even and subadditive. Reflecting about the two centers using $T_x(z)=T_x(x-z)$ and $T_y(z)=T_y(y-z)$ gives

$$
s(y-x)=\sum_z|\mu(y-z)-\mu(z)|\le4\,\mathrm{TV}(T_x,T_y).
$$

Thus $M=\sum_y\mu(y)s(y-x)\le4a_x<1/20$. Multiply $s(t)\le s(y-x)+s(y+t-x)$ by $\min(\mu(y),\mu(y+t))$ and sum over $y$. The total overlap on the left is $1-s(t)/2$, and each term on the right contributes at most $M$. Hence

$$
s(t)(1-s(t)/2)\le2M<1/10.
$$

On $[1/5,9/5]$ the left side is at least $9/50$. Therefore every translation has distance either below $1/5$ or above $9/5$. Some nonzero translation has distance below $1/5$, since otherwise $M\ge(1-\mu(x))/5>1/10$. By subadditivity and the gap, the sum of any two such translations again has distance below $1/5$. A nonzero element generates $G$ because $p$ is prime. Thus $s(t)<1/5$ for every $t$.

Now $\sum_{y\in S_0}\mu(y+t)\ge\mu(S_0)-s(t)>7/10$ for every $t$. Averaging over $t$ gives $|S_0|/p\le1/10$ for the same quantity, a contradiction.

This proves $n<10^{12}K^4$. A lower floor $-k$ for the original cosine sum would give $K=2k$, hence $2N<10^{12}(2k)^4$. Taking $k=(N/(8\cdot10^{12}))^{1/4}$ violates this strict inequality, so some angle gives a value strictly below $-k$.

Lean links · [translation argument](../ChowlaQuarter.lean#L543) · [finite bound](../ChowlaQuarter.lean#L1039) · [original cosine sum](../ChowlaQuarter.lean#L1270)

## Normalization in the Lean file

The formalization uses ordinary sums for convolution. Its `q`, `C`, `b` and `Z` equal the quantities here divided by $p$. The probabilities and $R$ are unchanged. The field `Law.d` is the bound $bB^2/Z$, while `distTV` is the actual total variation distance. The definitions `gap` and `shiftD` use the full sum of absolute differences.
