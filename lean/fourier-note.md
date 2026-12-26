# Fourier versions of Corollary 8

[FourierCheck.lean](FourierCheck.lean) proves the condition numbers and
Gram deviations for the concrete matrices in [PaleyFourier](PaleyFourier.lean).
The proof includes the sign of the quadratic Gauss sum for primes
$p\equiv1\bmod4$. No Gauss sum evaluation is assumed.

## How to read the matrices

Write $\psi(x)=\exp(2\pi i x/p)$ for Mathlib's **ZMod.stdAddChar**.
**residues** contains the squares, including zero. **residues_card**
gives $(p+1)/2$ rows. Columns use the option type on the field.
The column **some** $j$ has entries $w(x)\psi(-jx)$.
The column **none** is supported at row zero, where its entry is one.

| Declaration | Weights | Permitted supports |
|---|---|---|
| **weighted_frame** | $w(0)=1/\sqrt p$ and $w(x)=\sqrt{2}/\sqrt p$ elsewhere | Any nonempty support of the stated size, including the appended column |
| **equal_frame** | $w(x)=\sqrt{2}/\sqrt{p+1}$ everywhere | Any nonempty support of the stated size with **none** excluded |

In both conclusions $p\ge10^{14}$ and
$|\Omega|\le\lfloor(1+1/20000)\sqrt p\rfloor$. For the restricted
column matrix $A$, the inequalities are

| Version | Upper bound for $\lVert A^*A-I\rVert_{\rm op}$ | Strict upper bound for the condition number |
|---|---:|---:|
| Weighted | $0.99993$ | $170$ |
| Equal | $0.999931$ | $171$ |

Both versions also assert positivity of the last singular value.

## Computing the sign

Let $\chi$ denote the quadratic character, including $\chi(0)=0$.
[PaleyFourierSum](PaleyFourierSum.lean) defines
$W(a)=\sum_x\chi(x)\psi(ax)$. A change of variables gives
$W(a)=\chi(a)W(1)$, including $a=0$ by the zero sum of the character.
Summing $W(a)\psi(a)$ over $a$ gives $W(1)^2=p$ by orthogonality
and $\chi(-1)=1$. Counting square roots also gives
$\sum_x\psi(ax^2)=W(a)+p\,\mathbf1_{a=0}$.

To fix the sign, write $p=4r+1$ and work on the representatives
$0,\ldots,2r$ modulo negation. The matrix in
[PaleyFoldFourier](PaleyFoldFourier.lean) is

$$
 H_{ij}=(\psi(ij)+\psi(-ij)) w_j,\qquad
 w_0=1/2,\quad w_j=1\ \ (j>0).
$$

The identity **fold_sum** pairs the terms at $x$ and $-x$ and
counts zero once. Applying it to the product and trace gives
$H^2=pI$ and $\operatorname{tr}(H)=W(1)$. In particular,
$M=H/\sqrt p$ is an involution with trace $1$ or $-1$.

[PaleyCosine](PaleyCosine.lean) rewrites $H$ as a polynomial
evaluation matrix at the strictly decreasing real nodes
$z_i=2\cos(2\pi i/p)$. Column zero is constant one. Column $j>0$
uses the monic Chebyshev polynomial $C_j$ of degree $j$, normalized
by $C_j(2\cos\theta)=2\cos(j\theta)$. Hence its determinant is

$$
 \prod_{i<j}(z_j-z_i).
$$

The $r(2r+1)$ factors are all negative, giving sign $(-1)^r$.
Positive scaling preserves that sign. By
[PaleySignature](PaleySignature.lean), if $m$ roots of the
characteristic polynomial of $M$ equal $-1$, counted with multiplicity,
the trace equals $2r+1-2m$ and the determinant equals $(-1)^m$.
Trace $-1$ would force $m=r+1$, contradicting the computed sign.
Thus $W(1)=\sqrt p$. The result **gauss_exact** in
[PaleyGauss](PaleyGauss.lean) gives the signed answer for every $a\ne0$.

## From the Gauss sum to singular values

For $b=0$ in the weighted case and $b=1$ in the equal case, the
squared weights extended by zero to nonsquares equal

$$
 \frac{1+\chi(x)+b\,\mathbf1_{x=0}}{p+b}.
$$

Consequently **finite_gram** gives the Gram entry at finite columns
$i,j$ as $(p\,\mathbf1_{i=j}+\sqrt p\,\chi(i-j)+b)/(p+b)$.
[PaleyFourierGram](PaleyFourierGram.lean) checks the appended column
in the weighted case and proves **fourier_gram**. This allows direct use
of the existing **frame_bound**.

For the equal-weight version, **finite_difference** bounds the
entrywise difference by $2/p$. **entry_control** applies the Schur
estimate to the difference on the selected support. Its operator
norm is at most $2|\Omega|/p\le10^{-6}$. The triangle inequality and
the singular-value estimates in [PaleySpectral](PaleySpectral.lean)
then give the second line of the table.
