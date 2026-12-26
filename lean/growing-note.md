# Grid descent in arbitrary dimension

Section 7 uses a recurrence to control the dimension of the kernel of
evaluation on a reciprocal grid. The recurrence moves from dimension
$k$ to dimension $k-1$ and keeps the separate degree parameter $E$ fixed.
[PaleyRecursion.lean](PaleyRecursion.lean) proves the paper's (13) as
**equation13** and a stronger estimate as **descent**. All declaration
names in this note belong to Paley.Growing.

## Statement

Let $B\subseteq\mathbb F_p$ have size $n$, with $p$ prime. Write $s$ for
the upper binomial index, $L$ for the manuscript's block length $F$, and
$A$ for $A_0$. In the application $s=p-t+E-1$. Put $b=2E-2$. For the
paper's range $E\ge 2$, the Lean proof uses the following hypotheses on
natural numbers.

$$
\begin{gathered}
k\ge 2,\quad R<s,\quad s+R<p,\quad P+b<p,\quad (k-1)b<n,\\
L>0,\quad A\le b,\quad L+2N+(k-1)b\le M<R,\\
(A+1)(P+A)<(n-A)(N-A),\qquad A<\min(n,N).
\end{gathered}
$$

The last two strict bounds on $A$ follow automatically in Lean because
subtraction in the naturals stops at zero. Suppress $p,s,B$ in the
notation. The strengthened conclusion is

$$
\begin{aligned}
(P+1)\mu_k(E,R)
&\le kR\,a_k(E,R)\\
&\quad+\left\lceil R/L\right\rceil
\left[(k-1)M\,a_{k-1}(E,M)
+n\sum_{j=1}^M\mu_{k-1}(E,j)
+L(P+1)(b-A)^{k-1}\right].
\end{aligned}
$$

The paper has $2(k-1)M$ in the first term inside the brackets. The
improvement only affects that term. No change to the asymptotic clique
constant is asserted.

## What the dimensions count

[PaleyGenerators.lean](PaleyGenerators.lean) indexes generators by a layer
$q<R$ and a monomial exponent $\lambda\in\{0,\ldots,E-1\}^k$.
At coordinate $\alpha$ the generator is zero off $|\alpha|=q$ and equals
$\prod_i\binom{s}{\alpha_i}\alpha_i^{\lambda_i}$ on that layer.
[PaleyGrowingMatrix.lean](PaleyGrowingMatrix.lean) selects a basis of
the span over the prime field. Its size is **aDim**. The rows of the
matrix evaluate those basis vectors at $x_i=(T+u_i)^{-1}$ for
$\mathbf u\in B^k$, clearing each coordinate by $(T+u_i)^R$.
The nullity over $\mathbb F_p(T)$ is **muDim**.

These are concrete matrix definitions. The proof works directly with
them throughout. It does not require a user-supplied basis, rank
estimate or assertion that a polynomial system exists. The intermediate
smaller matrices have extra zero coordinates. [PaleyTrim.lean](PaleyTrim.lean),
[PaleyReindex.lean](PaleyReindex.lean) and **mu_trim** bound their dimensions
and filtered nullities by the same functions used on the left.

The two accompanying bounds are proved independently.

* [PaleyDimension.lean](PaleyDimension.lean) injects multiples of
  $\sum Z_i-q$ into the kernel of the layer map. Rank and nullity give
  $a_k(E,R)\le R(E^k-(E-1)^k)\le kRE^{k-1}$ for $E,k\ge1$.
* [PaleyGridBase.lean](PaleyGridBase.lean) proves $\mu_k(E,R)=0$ for
  $R\le n$ by interpolation and the polynomial row count.

## Why a single power of M per coordinate suffices

Let $z=T-T^p$, $g=\prod_{u\in B}(T+u)$, and let $q_0$ be the top of a
degree block. Substitute $z^{-1}$ in the first coordinate of $V$,
multiply by $z^{q_0}$ and reduce the coefficients modulo $g^M$.
For the coefficient $C_\beta$ of $\mathbf y^\beta$, put $h=|\beta|$.
Since $g\mid z$, [PaleyFold.lean](PaleyFold.lean) gives $g^h\mid C_\beta$
when $h<M$ and $C_\beta=0$ when $h\ge M$.

On the smaller grid the cleared summand is

$$
 C_\beta \prod_{i=2}^k (T+v_i)^{M-\beta_i}.
$$

Fix $u\in B$. If some $v_i=u$, the coefficient already contributes at
least $\beta_i$ powers of $T+u$. Together with the displayed factor
this yields multiplicity at least $M$. A single matching label suffices,
even when several labels coincide. If no label matches, the other nodes
are units modulo $(T+u)^M$. Use $z\equiv T+u$ there and the original
grid relation. [PaleySmallerGrid.lean](PaleySmallerGrid.lean) proves
both cases in **grid_local**.

Thus $g^M$ divides the cleared sum. Clearing adds at most $(k-1)M$
to the degree, so removing the top $(k-1)M$ coefficient layers of the
remainder suffices to make the sum vanish identically. Each removed
layer costs at most $a_{k-1}(E,M)$ equations by
[PaleyGridCost.lean](PaleyGridCost.lean).

## The remaining terms

* **Weighted count.** In a nonzero vector of the smaller kernel choose
  a coordinate of maximal degree $h$ on its support. Setting that
  coordinate to zero drops the filtered dimension for every cutoff
  $j>h$. Divisibility by $g^h$ and the degree cap $nM$ bound its cost
  by $n(M-h)$ for $h<M$. Induction gives the sum of nullities in
  [PaleyFiltered.lean](PaleyFiltered.lean) and
  [PaleyRemainderCost.lean](PaleyRemainderCost.lean).
* **Leading layer.** After eliminating the first index on layer $q$,
  every separate degree is at most $b$. Vanishing on the slices
  $0,\ldots,A$ gives $A+1$ distinct linear factors, each consuming
  one degree in every remaining variable. This leaves at most
  $(b-A)^{k-1}$ degrees of freedom, including zero when $A=b$.
  See [PaleyEarly.lean](PaleyEarly.lean) and
  [PaleySliceCost.lean](PaleySliceCost.lean).
* **Exclusion and assembly.** [PaleyProfile.lean](PaleyProfile.lean)
  propagates divisibility along a line. The Wronskian estimate excludes
  a nonzero restriction on an early slice. [PaleyBlock.lean](PaleyBlock.lean)
  combines the costs and [PaleyFiltration.lean](PaleyFiltration.lean)
  sums over the blocks. [PaleyThirteen.lean](PaleyThirteen.lean)
  applies this argument to the explicit matrices.

The recurrence is one input to Theorem 6. The [next ingredient](enlargement-note.md) is (14),
which changes $E$ and $s$ and requires a lower bound on how much a
kernel grows under that change.
