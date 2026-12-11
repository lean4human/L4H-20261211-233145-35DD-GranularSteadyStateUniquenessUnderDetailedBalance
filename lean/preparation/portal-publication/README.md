# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniqueness of physical steady states when detailed balance is possible

## Original statement

    Let $C$ be any finite maximum cell order and fix any rates as specified below. Suppose a physical state $D$ satisfies detailed balance, meaning $\eta_{i,j}(D)=0$ for every $(i,j)\in J_C$. Prove or disprove the conjecture that every physical state $Q$ with $F_k(Q)=0$ for every $k\in K_C$ satisfies $Q_k=D_k$ for every $k\in K_C$.

## Source or original work

    Alex D. C. Myhill and Raphael Blumenfeld, Steady states of two-dimensional granular systems are unique, stable, and sometimes satisfy detailed balance, Journal of Physics A: Mathematical and Theoretical, volume 56, article 345001, 2023. The conjecture is in the last paragraph of Section One, subsection C, on page four of the arXiv version.

## Definitions and assumptions

    Let $C\in\mathbb{N}$ with $C\ge 3$ and let $K_C=\{3,\ldots,C\}$. The reversible channels are indexed once per unordered input pair by
    $$
    J_C=\{(i,j)\in K_C^2 : i\le j,\ i+j-2\le C\}.
    $$
    A channel merges cells of orders $i$ and $j$ into one of order $i+j-2$ and splits that cell back into its two inputs. Every channel has a fixed strictly positive merging rate $p_{i,j}$ and splitting rate $q_{i,j}$. When a pair is written in reverse order, use the rates for the same unordered pair.
    
    A physical state $Q$ has real fractions $Q_k>0$ for all $k\in K_C$ and satisfies $\sum_{k\in K_C} Q_k=1$. Its net channel flux is
    $$
    \eta_{i,j}(Q)=p_{i,j}Q_iQ_j-q_{i,j}Q_{i+j-2}.
    $$
    Write $\delta_{a,b}$ for the Kronecker delta. The full right-hand side of the evolution equation at order $k\in K_C$ is
    $$
    F_k(Q)=\frac12\sum_{i=3}^{k-1}\eta_{i,k-i+2}(Q)(1+\delta_{i,k-i+2})
    -\sum_{i=k+1}^{C}\eta_{k,i-k+2}(Q)(1+\delta_{i,2k-2})
    +Q_k\sum_{(i,j)\in J_C}\eta_{i,j}(Q).
    $$
    Empty sums are zero. In the loss sum the splitting flux uses the fraction $Q_i$ of the product order, as given by the net flux definition and the steady-state balance equation in Section One, subsection A. The last term accounts for the changing total number of cells.
