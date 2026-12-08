# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s odd-row endpoint formula in OEIS A391810 (C.6)

## Original statement

    For each positive integer $r$, define the entries of row $r$ of OEIS A391810 by
    
    $$T(r,k)=[x^{-k}]\sum_{j\in\mathbb Z}x^j(1-x^j)^{r+j},\qquad 0\le k\le\left\lfloor\frac{r+1}{2}\right\rfloor^2.$$
    
    Paul D. Hanna conjectured that for every integer $n\ge 1$,
    
    $$T(2n-1,n^2)=(-1)^{n-1}.$$

## Source or original work

    Paul D. Hanna entered this conjecture in OEIS A391810 on December 21, 2025 (revision 2). Revision 39 lists it as COMMENT (C.6). Formula (1) defines the row via the nonpositive Laurent coefficients.

## Definitions and assumptions

    The bilateral sum is expanded formally at $x=0$. Negative integer powers use inverses in $\mathbb Q((x))$. Row and column indices keep the OEIS convention, with $r\ge 1$ and the first column at $k=0$. The last column of row $2n-1$ is $k=n^2$.
