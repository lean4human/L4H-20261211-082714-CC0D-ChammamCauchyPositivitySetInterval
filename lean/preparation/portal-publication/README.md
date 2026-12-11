# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chammam’s question on whether Cauchy positivity sets are intervals

## Original statement

    For each normalized real-linear functional $w:\mathbb{R}[x]\to\mathbb{R}$, define its positivity set by
    $$
    I_p(w)=\{\lambda\in\mathbb{R}:\lambda\ge 0\ \text{and}\ w^\lambda(p^2)\ge 0\ \text{for every}\ p\in\mathbb{R}[x]\}.
    $$
    Is $I_p(w)$ an interval for every such $w$? In other words, must $b\in I_p(w)$ whenever $a,c\in I_p(w)$ and $a\le b\le c$ for real $a,b,c$?

## Source or original work

    Wathek Chammam, On the index of positivity of linear functionals: a complement to the Hermite case and new examples, arXiv preprint version one, dated 24 November 2026. Question Seven dot Four in Section Seven, printed page nine.

## Definitions and assumptions

    The functional $w$ is arbitrary subject to $w(1)=1$. Its ordinary formal moment series is $G_w(t)=\sum_{n\ge 0}w(x^n)t^n$. For each real $\lambda$, the Cauchy power $w^\lambda$ is the unique real-linear functional with moment series
    $$
    G_{w^\lambda}(t)=\exp\!\bigl(\lambda\log G_w(t)\bigr)\quad\text{in }\mathbb{R}[[t]].
    $$
    The formal logarithm is defined since $G_w$ has constant term one. The exponent zero is included and gives $w^0(p)=p(0)$ for every polynomial $p$.
