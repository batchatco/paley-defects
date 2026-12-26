# A finite box estimate for equation (14)

[PaleyBox.lean](PaleyBox.lean) proves the counting step of (14) directly
for integer points. The main declaration is **Paley.Box.lattice_box_root**.
It gives the constant in the unit cube argument of Section 7 by induction
on the number of coordinates, followed by a convexity inequality in one
variable. The proof has no limiting argument.

For nonempty finite $S\subseteq\mathbb N^j$, $j\ge1$, and positive
integer side lengths $\ell_i$, set
$I=\prod_i\{0,\ldots,\ell_i\}$. Then

$$
 |S+I|^{1/j}\ge |S|^{1/j}+\left(\prod_i\ell_i\right)^{1/j}.
$$

The product uses the lengths themselves. Each discrete interval contains
one more point than its length.

## Induction

In dimension one keep $S$ and append the $\ell_1$ points immediately
after its maximum. Suppose the result holds in dimension $d$ and let
$j=d+1$. Write $r=\ell_1$, $I'$ for the last $d$ factors and
$c=(\prod_{i=2}^{d+1}\ell_i)^{1/d}$. Let $S_i$ be the nonempty fibers
at first coordinate $i$ and write $m_i=|S_i|$, $N=|S|$. Choose a fiber
at $t$ with maximal size $m$ and put $x=m^{1/d}$.

Embed the following disjoint sets in $S+I$. For $i<t$ place $S_i+I'$
at first coordinate $i$. For $i>t$ place it at $i+r$. Place $S_t+I'$
at every coordinate $t,\ldots,t+r$. Thus

$$
 |S+I|\ge\sum_i |S_i+I'|+r|S_t+I'|.
$$

The declaration **step** obtains this estimate from **slice_bound** in
[PaleyBoxSlice.lean](PaleyBoxSlice.lean). This placement uses no assumption
on possible gaps between consecutive first coordinates.

Induction and $m_i\le m$ give

$$
 |S_i+I'|\ge(m_i^{1/d}+c)^d
 \ge \frac{m_i}{m}(x+c)^d.
$$

Consequently $|S+I|\ge (N/m+r)(x+c)^d$. Set
$v=N^{1/(d+1)}$ and $w=(r c^d)^{1/(d+1)}$. Apply convexity of
$u\mapsto u^{d+1}$ on the nonnegative reals at $v/x$ and $w/c$, with
weights $x/(x+c)$ and $c/(x+c)$. After multiplying by $(x+c)^{d+1}$
we obtain

$$
 (v+w)^{d+1}
 \le \left(\frac{v^{d+1}}{x^d}+\frac{w^{d+1}}{c^d}\right)(x+c)^d
 = (N/m+r)(x+c)^d.
$$

This proves the claim. The two numerical estimates are **fraction**
and **mean** in [PaleyBoxMean.lean](PaleyBoxMean.lean).

## Application to (14)

For the leading exponent set $S$ use $\ell_1=r$ and all other lengths
equal to $h$. If $0<a\le |S|$ and $|S+I|\le u$, the declaration
**Paley.Box.enlargement_count** gives

$$
 a^{1/j} + (rh^{j-1})^{1/j}\le u^{1/j}.
$$

Here the intended values are $a=\delta R E^{j-1}$ and
$u=\mu_j(E+h,R+r+(j-1)h)$. Positivity of $a$ ensures that $S$ is
nonempty. The [enlargement proof](enlargement-note.md) verifies both cardinality
hypotheses for the grid kernels in (14).
