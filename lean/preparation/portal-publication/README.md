# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Central limit theorem for the recoloring count of a colored Cayley tree

## Original statement

    Let $T_n$ be the number of recolorings until no vertex is enabled. The expectation and variance of $T_n$ are taken over the tree, the initial coloring, and the scheduler. Prove that $\operatorname{Var}(T_n)>0$ for all sufficiently large $n$ and that
    $$
    \frac{T_n-\mathbb{E}[T_n]}{\sqrt{\operatorname{Var}(T_n)}}\ \xrightarrow[n\to\infty]{\mathrm{d}}\ \mathcal{N}(0,1).
    $$

## Source or original work

    Élie de Panafieu, Fabien Mathieu, Maria Potop-Butucaru, and Sébastien Tixeuil, The Exact Stabilization Time of Self-Stabilizing Coloring: Mean, Variance, and Distribution, arXiv:2611.17989v1 (2026). DOI 10.48550/arXiv.2611.17989. Section 6, p. 15, fixed initial palette clause.

## Definitions and assumptions

    Fix an integer $k\ge 2$. For each $n\ge 1$, sample a rooted labeled tree uniformly on the vertex set $\{1,\ldots,n\}$. Independently of the tree, color its vertices independently and uniformly from $k$ initial colors. A vertex is enabled if it has a neighbor of the same color. At each step, choose one currently enabled vertex uniformly and change its color to a color absent from its neighborhood. The ambient palette contains all $k$ initial colors and a free color must be available whenever the rule calls for one. In the paper, an ambient palette of size at least $\max(k,\Delta+1)$ suffices, where $\Delta$ is the tree's maximum degree. The rule for choosing a free color may depend on the past and the current coloring.
