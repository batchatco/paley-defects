# Enlarging a grid kernel

[PaleyFourteen.lean](PaleyFourteen.lean) proves equation (14) of Section 7
with the same **muDim** as in [the descent](growing-note.md). All new
declarations discussed here are in Paley.Raise. In dimension $j\ge1$
write $R'=R+r+(j-1)h$, with $r,h>0$, and $s=p-t+E-1$ in the application.
For $0<a\le\mu_j(E,R)$ the theorem **enlargement** gives

$$
 \mu_j(E+h,R')^{1/j}
 \ \ge\ a^{1/j}+(rh^{j-1})^{1/j}.
$$

The new binomial index is $s+h$. The hypotheses $R'\le s$ and $s+h<p$
suffice. The paper uses $R'<s$ and $s+h+R'<p$. The declaration
**equation14** takes $a=\delta R E^{j-1}$ with all factors positive.
The positivity condition ensures there is at least one leading exponent.

## Why polynomial witnesses suffice

For each layer $q<R$, take products of univariate polynomials $g_i$
of degree below $E$. At index $\alpha$ the coefficient is zero off
$|\alpha|=q$ and otherwise equals

$$
 \prod_i \binom{s}{\alpha_i}g_i(\alpha_i).
$$

Take the span over $\mathbb F_p[T]$. Let $S$ consist of all lexicographic
leading exponents of nonzero arrays in this span that vanish on the grid.
The theorem **pivot_card** in [PaleyRaisePivots.lean](PaleyRaisePivots.lean)
proves $|S|=\mu_j(E,R)$, although the matrix nullity is over $\mathbb F_p(T)$.

* To prove $|S|\le\mu_j$, choose one witness per exponent. In a nontrivial
  dependence, the largest leading exponent with nonzero multiplier cannot
  cancel. [PaleyRaiseRestrict.lean](PaleyRaiseRestrict.lean) expands the
  products into the coefficient space used for (13).
  [PaleyRaiseRank.lean](PaleyRaiseRank.lean) applies independence and
  the existing change of coordinates **mu_trim**.
* For the reverse inequality, let $A$ be the number of basis columns,
  $H=jR$ a degree bound for the cleared rows and $P=HA$. With polynomial
  multipliers of degree at most $P$, the row bound used in (13) gives
  a space of solutions of dimension at least $(P+1)\mu_j-HA$ over
  $\mathbb F_p$. [PaleyRaiseSynthesis.lean](PaleyRaiseSynthesis.lean)
  turns each solution injectively into a polynomial array. Reading
  coefficients of $T^0,\ldots,T^P$ at the positions in $S$ is injective
  because it detects the leading term of every nonzero solution. Hence
  $(P+1)\mu_j\le P+(P+1)|S|$. Integrality gives the claim.

## Differentiating the grid identity

The implementation uses the negative of the manuscript's operator.
On coefficient arrays this is

$$
 L_s f=\partial_T f+\sum_i(s x_i f-x_i^2\partial_{x_i} f).
$$

At a fixed grid point write $U_i=T+v_i$, $V=\prod_i U_i$ and
$H_R(f)=\sum_\alpha f_\alpha(T)\prod_i U_i^{R-\alpha_i}$.
The declaration **op_test** in [PaleyRaiseGrid.lean](PaleyRaiseGrid.lean)
proves the polynomial identity

$$
 H_{R+1}(L_s f)=V H_R(f)' + (s-R)V'H_R(f).
$$

It holds with repeated labels and proves preservation of grid vanishing.
In [PaleyRaiseLayer.lean](PaleyRaiseLayer.lean), each raised layer is a
sum of the original product times $q+1$ and products in which one factor
$g(X)$ becomes $X(g(X-1)-g(X))$. The difference lowers degree before
multiplication by $X$. Differentiating a scalar multiplier contributes
a term on the old layer. This proves closure without assuming that
differentiation is linear over the fraction field.

## Translating the exponents

With the first coordinate given priority, $L_s$ takes a leading exponent
$\alpha$ to $\alpha+\mathbf e_1$ with multiplier $s-\alpha_1$.
This is nonzero because $\alpha_1<s<p$ at every required step.
After applying it $0$ through $r$ times, multiply by a monomial of
exponent $\beta=(0,\beta_2,\ldots,\beta_j)$, $0\le\beta_i\le h$.
[PaleyRaiseMove.lean](PaleyRaiseMove.lean) uses the falling factorial
factor in each coordinate

$$
 \frac{(\alpha_i)_{\beta_i}(s+h-\alpha_i)_{h-\beta_i}}{(s+h)_h}.
$$

The factor vanishes at indices below $\beta_i$ and has degree at most
$h$. The first coordinate needs this factor even at shift zero because
the normalization changes. The declaration **expand_pivots** in
[PaleyRaiseLead.lean](PaleyRaiseLead.lean) embeds the entire sum
$S+I$ into the new set of leading exponents, for
$I=\{0,\ldots,r\}\times\{0,\ldots,h\}^{j-1}$.
The [finite box estimate](box-note.md) counts distinct sums, so repeated
representations of a single exponent cause no overcount.
