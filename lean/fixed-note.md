# Fixed dimensions, character gaps and grid separation

The main comparison statements are in [TwoCheck](TwoCheck.lean),
[ThreeCheck](ThreeCheck.lean) and [FiveCheck](FiveCheck.lean).
The thresholds depend only on the fixed parameters. The prime, subgroup,
sets and preferred cosets are quantified after the thresholds.

## A dense estimate with one truncation

Theorem 1 is available with $500eJ\le n^2$. This extra room gives a
useful finite estimate. Given $0<r\le1$, there exists $M(r)$ such that

$$
 m,n,t\ge M(r),\quad mn\ge rt
 \quad\Longrightarrow\quad
 D\ge rmn/9000 .
$$

In [dense_defect](PaleyDense.lean), first work with
$n'=\min(n,\lfloor t/100\rfloor)$. The product $mn'$ is at least
$rt$ because $m$ and $t$ are sufficiently large. Set

$$
 J=\max(n',\lceil4t/m\rceil),\qquad e=\lfloor n'r/2100\rfloor .
$$

For $mr^2\ge10^8$ and $n'r\ge10^5$, the proof of
**dense_numbers** gives $100J\le t$, $Jr\le4.1n'$,
$n'r/2150\le e\le n'r/2100$ and $400J\le me$.
These imply $500eJ\le(n')^2$. In the inequality

$$
 meJ\le 2JD+2te+4eJ+4J^2
$$

the last three terms use at most $(1/2+4/m+1/100)meJ$.
This leaves enough for $9000D\ge rmn'$. To pass from $n'$ to
$n$, hold the row targets fixed. Remove a column with the largest
number of exceptions. Adding it back cannot decrease the average
over the remaining columns. **extend_column** proves this induction
for real-valued functions.

## Theorem 2

[printed_two](TwoCheck.lean) uses the deduction from Theorems 1 and 6
mentioned in Section 1. Put $X=\log(t/(mn))$, $a=\eta/d$,
$b=1/(d-1)$ and $C=(12\log4)^{1/3}+1$. Taking logarithms in the
two size hypotheses gives

$$
 a\log t\le\min\{\log n,\log(m^2n/t),\log m\}.
$$

See [size_logs](PaleyPower.lean). In particular both side lengths
tend to infinity. Choose $Z>0$ large enough for the threshold in
Theorem 6 and for $CX^{1/3}\le\min(a,b)X$ whenever $X\ge Z$.
As $X\le\log t$, Theorem 6 then gives $D\ge mn\exp(-bX)$.
When $X<Z$, use the dense estimate with $r=\exp(-Z)$.
The same constant $r/9000$ works in both cases.
[printed_two_balanced](PaleyBalanced.lean) also verifies the
specialization $t^{d/(3d-1)+\eta}\le m=n\le\sqrt t$.

## Corollary 3

Write $\sigma_k=\sin^2(\pi/k)$ when $k>2$, and $\sigma_2=2$.
The result in [printed_three](ThreeCheck.lean) is

$$
 \frac{mn-\sum_{a\in A}|\sum_{b\in B}\chi(a+b)|}{mn}
 \ \ge\ \frac{\sigma_k}{9000}\min(kc,1)
$$

as soon as $m,n$ are sufficiently large and $mn\ge cp$.
Revision 4 used $9600$ in the denominator and permitted an $o(1)$ loss.
The constant here uses the wider two-variable window.

For a row, discard zero entries temporarily. Let $S$ be the sum
of the $\ell$ remaining phases. If $\ell>0$, choose a phase $z$
among them with $\ell\operatorname{Re}(S\overline z)\ge |S|^2$.
This follows by summing over all choices with multiplicity.
For any different phase $w$,

$$
 1-\operatorname{Re}(w\overline z)\ge2\sin^2(\pi/k).
$$

The proof uses the principal argument of a nonidentity $k$th root
of unity. Summing and using $(\ell-|S|)^2\ge0$ gives the desired
penalty for each disagreement. For order two choose a majority
phase and use the exact count of the opposite phase. An all-zero
row permits any target. These steps are in [PaleyArc](PaleyArc.lean)
and **sharp_phase**. For $G=\ker\chi$, **kernel_order** shows
$k|G|\le p-1$ by raising every element of the image to its cardinality.
The earlier **phase_kernel** gives $p\le2k|G|$. These inequalities
suffice to apply the dense estimate.

For (3), [printed_three_power](PaleyPower.lean) gives the relative
gap $p^{-\varepsilon}$ for every $\rho,\varepsilon>0$ and both sizes
at least $p^{1/3+\rho}$, for all sufficiently large primes.
The earlier estimate with coefficient $8$ suffices because
$8(\log p)^{1/3}\le\varepsilon\log p$ eventually.

## Lemmas 4 and 5

The proof uses finite arrays of coefficients over $\mathbb F_p[T]$.
Here is the dictionary for comparing this formulation with the
rational functions in the paper.

* Clear a common nonzero denominator in $T$ from all the finitely
  many coefficients. Write $U_i=T+v_i$. Powers of $U_i$ of degrees
  below $e$ span the same space as powers of $v_i$, by translation.
* Put $x_i=1/U_i$. With $V=\prod_i U_i$, the coefficient array of
  $V^t W_j$ in the $x_i$ has entries
  $\prod_i\binom{t+\alpha_i-1}{\alpha_i}$ at $|\alpha|=j$ and
  zero elsewhere. This is **diagonal** in
  [PaleyManyWeights](PaleyManyWeights.lean).
* For a multiplier $U^b$, normalize by $V^{t-h}$ with
  $h\ge\max b_i$. The array shifts by $(h-b_i)_i$.
  The normalized sum is **initial** for $h=e-1$ in arbitrary
  dimension and **start** for $h=2e-1$ in two variables.
  The latter shift leaves room for the extra translations in
  [PaleyStart](PaleyStart.lean). Zero of the array means that every
  normalized Laurent coefficient vanishes. It permits dependencies
  among the original generators.
* Grid equalities multiply both sides by $V^{t+J}$.
  Each $T+v_i$ at a fixed grid point is a nonzero polynomial.

These conventions define the formal statements. The change of
coordinates and clearing of denominators above explain their relation
to the paper. There is no separate Lean development of an equivalence
with a multivariate field of rational functions.

For Lemma 4, [slice_of_no_agreement](PaleyManyConstruction.lean)
and [gap_of_slice](PaleyDefects.lean) give (4) and (5). The auxiliary
polynomial construction actually produces a nonzero image somewhere
on the grid. This strengthens the criterion needed for the count.

For Lemma 5, [separate_two and separate_fixed](FiveCheck.lean)
allow **every** polynomial image, including zero everywhere.
The two-variable version works under $500eJ\le n^2$.
For fixed $d\ge2$ the second version supplies a positive integer
$M=M(d)$ and assumes

$$
 Me\le n,\qquad Me\le J,\qquad MJ<t,\qquad MJe^{d-1}\le n^d .
$$

Each inequality holds eventually under the four little-o conditions of
Lemma 5(ii). As in the paper, $2t<p$ comes from the proper subgroup.
The finite theorem chooses $E=2de$, $K=256d^2\cdot8\cdot32768^{d-1}$
and $q=\lfloor n/(128KE)\rfloor$. The ratio estimate
$3J\le n q^{d-1}$ lets [fixed_plan](PaleyFixedPlan.lean) contradict
[initial_from_array](PaleyFifteen.lean) for any nonzero initial array.
