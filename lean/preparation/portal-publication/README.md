# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 3.1 on Hankel series of Motzkin paths weighted by down steps

## Original statement

    For every pair of nonnegative integers $k,m$, does there exist a polynomial $U_m^{(k)}(x,t,s)\in\mathbb Z[t,s,s^{-1}][x]$ such that
    $$
    \sum_{n\ge0}S_m^{(k)}(n,t,s)x^n
    =
    \frac{U_m^{(k)}(x,t,s)}
    {\displaystyle\prod_{j=0}^{\lfloor m/2\rfloor}
     A_{k,(k+1)(m-2j)}(s^j x,t,s)^{\,1+j(m-j)}}
    $$
    and
    $$
    \deg_x U_m^{(k)}(x,t,s)
    =\binom{m+1}{3}+k\left(\binom m1+\binom m2+\binom m3\right)?
    $$
    
    Each displayed denominator factor has constant term $1$, so the quotient is taken in the ring of formal power series in $x$. For even $m$ the factor at $j=m/2$ uses $A_{k,0}$. For odd $m$ every factor uses the branch with positive second index. The displayed denominator has degree $(k+1)\left(m+1+\binom{m+1}{3}\right)$ in $x$. The exact numerator degree is taken with $t,s$ indeterminate. The constant coefficient of the numerator is $1$ by the identity.

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022), DOI 10.48550/arXiv.2204.09910. Section 3.1, p. 12, Conjecture 3.1, equation (3.10) and the following exact-degree formula. The weights, determinant normalization and factors are given on pp. 10–11 in (3.1)–(3.9).

## Definitions and assumptions

    Let $t,s$ be independent indeterminates and $x$ the series variable. For nonnegative integers $\ell,k$, let $M_{\ell,k,s}(t)$ be the weight sum of paths from $(0,0)$ to $(\ell,k)$ that stay at nonnegative height. An up step $(1,1)$ has weight $1$, a horizontal step $(1,0)$ has weight $t$ at every height, and a down step $(1,-1)$ has weight $s$. A path has the product of its step weights. Thus
    $$
    M_{0,k,s}(t)=[k=0],\qquad M_{\ell,k,s}(t)=0\quad(k<0),
    $$
    and for $\ell\ge 1$ and $k\ge 0$,
    $$
    M_{\ell,k,s}(t)=M_{\ell-1,k-1,s}(t)+tM_{\ell-1,k,s}(t)+sM_{\ell-1,k+1,s}(t).
    $$
    For $k,m,n\ge 0$ define
    $$
    S_m^{(k)}(n,t,s)
    =s^{-\binom n2}\det\bigl(M_{m+i+j,k,s}(t)\bigr)_{0\le i,j<n},
    \qquad S_m^{(k)}(0,t,s)=1.
    $$
    
    For the factors, let $\alpha,\beta$ be the roots of $z^2-tz+s$. Then $L_r(t,s)=\alpha^r+\beta^r$ is given by $L_0=2$, $L_1=t$, and $L_{r+2}=tL_{r+1}-sL_r$. With $c_k=\binom{k+1}{2}$, the two branches of (3.9) are
    $$
    A_{k,0}(y,t,s)=1-\frac{y^{k+1}}{(-s)^{c_k}},
    \qquad
    A_{k,r}(y,t,s)=1-\frac{L_r(t,s)y^{k+1}}{(-s)^{c_k}}
      +s^{r-k(k+1)}y^{2(k+1)}\quad(r>0).
    $$
    The coefficient ring for the series is $\mathbb Z[t,s,s^{-1}]$, as allowed by the displayed powers of $s$ in the normalization and factors. A binomial coefficient with lower index larger than the upper index is zero.
