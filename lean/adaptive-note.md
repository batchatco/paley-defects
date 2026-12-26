# A finite iteration for Section 8

The first adaptive iteration is formalized in
[PaleyAdaptiveAsymptotic](PaleyAdaptiveAsymptotic.lean), in the namespace
Paley.Raise. They cover three applications of the descent. This note
describes their constants and how to trace the proofs.

Write $m=|A|$, $n=|B|$, $t=|G|$ for a proper subgroup $G$ of the
multiplicative group, and $D$ for the number of nonzero sums outside
the preferred coset in their row. Let $x=(\log p)^{1/3}$ and, when
$0<mn<t$, let $Y=(\log(t/(mn)))^{1/3}$.

| Assertion | Checked here | Manuscript |
| --- | --- | --- |
| $D\ge mn\exp(-CY)$ under the two logarithmic size conditions | $C>427/30$ | $C>(12\log 4)^{1/3}$ |
| Fixed-order relative gap at $m,n\ge p^\gamma$ | $c>399/50$ for $\gamma>1/3$ | $c>(12(1-2\gamma)\log4)^{1/3}$ for $1/3<\gamma<1/2$ |
| Prime Paley clique upper bound $p^{1/3}\exp(cx)$ | $c>399/50$ | $c=0.595$ |

The table compares the first adaptive iteration with the manuscript.
The [subsequent proof](sharp-note.md) establishes the manuscript column
in Lean, including the $c=0.70$ example for $\gamma=0.49$.

## How the iteration works

The [earlier argument](section3-note.md) used a fixed separate degree $E$.
Each descent gave up a factor $32768$ in the fraction of nullity to rule
out. Compounding that loss restricted the useful dimension. Here each
descent is followed by a box enlargement that recovers the fraction.

Choose a positive integer $H$. Use the constants

$$
 D_0=4\cdot131072^H,\qquad d=4H^2+1,\qquad
 K=256d^2D_0,\qquad q=2^{16H}.
$$

Here $D_0$ is the reciprocal target fraction, unrelated to the exception
count $D$. At dimension $i+1$, the goal is to prove
$\mu_{i+1}(E,R)<RE^i/D_0$. The total cutoff reduction available from
$4H^2$ steps is $q^{4H^2}=2^{64H^3}$. Meanwhile $K$ and the accumulated
degree enlargement cost only $\exp(O(H))$. This is the source of the
cube root.

### Conditions for a step

[adaptive_plan](PaleyAdaptivePlan.lean) uses the following invariants
with $s$ the index of the polynomial space,

$$
 \begin{gathered}
 E\ge H,\quad K\ge 256(i+1)^2D_0,\quad
 128KE(8q)(H+2)^i\le nH^i,\\
 0<R\le nq^i,\quad R<s,\quad s+R<p,\quad KR+2E<p.
 \end{gathered}
$$

At $R\le n$ the grid kernel is zero by interpolation. Otherwise $i\ge1$.
Set $u=\lfloor n/(128KE)\rfloor\ge8q$ and
$M=\lceil R/u\rceil$. Apply the [fixed window](PaleyFixedWindow.lean)
with $P=KR$, $L=N=\lfloor M/4\rfloor$ and $A_0=2E-2$.
The [strict cost inequality](PaleyFixedCharge.lean) and (13) reduce
the problem to proving
$\mu_i(E,j)<jE^{i-1}/(32768D_0)$ for **every** $n<j\le M$.
The smaller cutoffs already have zero nullity.

For such a $j$, set

$$
 h=\lceil E/H\rceil,\qquad r=j,\qquad
 E'=E+h,\quad R'=2j+(i-1)h,\quad s'=s+h .
$$

[PaleyAdaptiveStep](PaleyAdaptiveStep.lean) proves $h\le E$ and
$HE'\le(H+2)E$, so the room condition persists with $i-1$. Also
$4jq\le R$, $R'\le4j$ and $R'+2h\le R$. These preserve the remaining
conditions including the characteristic bounds. The induction applies
even if a branch stops before the last dimension.

### Recovering the fraction

Put $v=jE^{i-1}$, $a=v/(32768D_0)$, $b=jh^{i-1}$,
$w=h/E$ and $u_0=131072^{1/i}$. We have
$1/H\le w\le1$ and $a\,131072^{H+1}=v$. Hence

$$
 b\ge vw^i,\qquad
 b^{1/i}\ge a^{1/i}u_0^{H+1}w .
$$

Bernoulli's inequality gives
$1+u_0^{H+1}w\ge u_0(1+w)$ since $Hw\ge1$.
The exact lower bound on the enlarged nullity threshold is therefore

$$
 (a^{1/i}+b^{1/i})^i
 \ge \frac{4v(1+w)^i}{D_0}
 \ge \frac{R'(E')^{i-1}}{D_0}.
$$

Thus a violation at $j$ would give a violation at $R'$ by (14),
contradicting the induction hypothesis. This argument uses the rounded
$h$ throughout. See [adaptive_gain](PaleyAdaptiveRoot.lean) and
[Plan.via_box](PaleyFinitePlan.lean).

## Starting the iteration

Take $E=2de$, $R=2J+dE$ and $s=p-t+E-1$. The degree growth estimate
$(H+2)^H\le16H^H$ follows from $(1+2/H)^H\le\exp(2)\le16$.
It gives the initial room condition as soon as $Fe\le n$, with

$$
 F=2048Kd\,2^{32H}.
$$

[PaleyAdaptiveRoom](PaleyAdaptiveRoom.lean) accounts for both the growth
over $4H^2$ steps and the required ratio $8q$. The theorem
[plan_schedule](PaleyAdaptiveSchedule.lean) turns the numerical
conditions into the slice and defect bounds. It uses the nonzero
grid value in [agreement_of_excess](PaleyManyConstruction.lean) and
the initial fraction $1/8\ge1/D_0$ in (15).

## Unequal sizes

Choose $e=\lfloor n/F\rfloor$, $J=\lceil 8dt/m\rceil$ and
$L_0=128d^3F$. The hypotheses of
[unequal_defect](PaleyUnequalSchedule.lean) are

$$
 m>0,\quad F\le n,\quad mn\le t\le mn\,2^{48H^3},
 \quad 2t\le p,\quad L_0 t\le m^2n .
$$

Then $Fe\le n\le2Fe$ and $8dt\le mJ\le9dt$. The
[integer bounds](PaleyUnequalChoice.lean) give $4KJ<t$,
$8E,dE\le J$, $16d\le m$ and $4d^2J\le me$. The cutoff requirement
$3J\le nq^{4H^2}$ follows from $27d\le 2^{16H^3}$.
In the cleared form of (5), these estimates give $me\le 2dD$
and hence $mn\le L_0D$.

For $mn<t$ take $H=\lceil Y/3\rceil$. The elementary estimates
$125/192\le\log2\le7/10$ and $L_0\le2^{61H+34}$ give

$$
 \exp(Y^3)\le 2^{48H^3},\qquad
 L_0\le\exp((427/30)Y+133/2).
$$

Consequently [unequal_rate](PaleyUnequalResult.lean) gives
$D\ge mn\exp(-z)$ when $z\ge(427/30)Y+133/2$ and
$\min(\log n,\log(m^2n/t))\ge z$. In particular $z=CY$ works once
$Y\ge(133/2)/(C-427/30)$ for $C>427/30$.
The [conversion proof](PaleyUnequalLog.lean) keeps the additive
constant explicit.

## Cliques and character sums

A different initialization gives a better constant for these applications.
Take $H=\lceil x/5\rceil$, $y=\lceil p^{1/3}\rceil$, $e=y$ and
$J=y^2$. Then $p\le 2^{192H^3}$, $p\le y^3<8p$ and
$y\le 2^{64H^3}$. Write $P_0=2^{57H+26}$. The bounds in
[PaleyAdaptiveConstants](PaleyAdaptiveConstants.lean) and
[PaleyAdaptiveLog](PaleyAdaptiveLog.lean) include

$$
 2dF\le P_0,\qquad (128K)^2<P_0,\qquad
 2P_0\le\exp(7.98x+58.8).
$$

If $128K<y$, $4Ky^2<t\le y^3$, $2t\le p$ and $m,n\ge Fy$,
[PaleyAdaptiveGap](PaleyAdaptiveGap.lean) gives $mn\le 2dF D$.
First take exactly $Fy$ columns. Equation (5) gives $my\le 2dD$.
[PaleyAdaptiveAverage](PaleyAdaptiveAverage.lean) extends the result to
larger sets by removing a column of maximum cost and using induction.

For squares, $t=(p-1)/2$. If a clique had size $m$ with
$m^3\ge (2P_0)^3p$, then $P_0y\le m\le p$. This ensures $128K<y$
and $4Ky^2<t$. Taking the clique and its negative with preferred coset
$G$ in every row gives $D=0$, including the zero diagonal. This
contradiction proves [cube_clique](PaleyAdaptivePrime.lean).
[PaleyAdaptiveResult](PaleyAdaptiveResult.lean) gives the resulting
all-prime bounds with factors $\exp(7.98x+58.8)$ and $\exp(20x)$.
For the latter bound $x\le5$ is handled by $m\le p$.

### From exceptions to a complex character gap

Let $\chi\ne1$ satisfy $\chi^k=1$ with $k\ge1$. For its kernel on the
unit group, [phase_kernel](PaleyPhaseKernel.lean) gives $2t\le p\le2kt$.
For distinct $k$th roots of unity $v,w$ a geometric sum and the
parallelogram identity give

$$
 1\le k|v-w|,\qquad
 1\le4k^2(2-|v+w|).
$$

Indeed, for $z=v/w$, $\sum_{i<k}z^i=0$ and each
$|z^i-1|\le k|z-1|$. Summing proves the first inequality.
The [distance proof](PaleyPhaseDistance.lean) needs no choice of
primitive root.

For one row write $f_b=\chi(a+b)$, $S=\sum_b f_b$.
Summing $f_b+f_{b'}$ over ordered pairs and using the triangle
inequality gives some $b$ with $\sum_{b'}|f_b+f_{b'}|\ge 2|S|$.
Choose $a+b$ as coset representative when it is nonzero, and choose
$1$ otherwise. In the latter case $f_b=0$ and every pair has norm
at most one. Summing the pair inequality over exceptions and using
nonnegativity on the other pairs yields

$$
 D\le 8k^2\left(mn-\sum_a\left|\sum_b\chi(a+b)\right|\right).
$$

This is [phase_defect](PaleyPhaseRow.lean). If
$z\ge 7.98x+58.8+\log(4k^2)$ and $m,n\ge p^{1/3}\exp z$, then both
sizes exceed or equal $k^2P_0y$. The [size check](PaleyPhaseSize.lean)
gives $4Ky^2<t$ and [character_rate](PaleyPhaseResult.lean) gives a
gap of at least $mn\exp(-z)$. For fixed $k$, $\gamma>1/3$ and $c>7.98$,
the choice $z=cx$ works for sufficiently large primes when both sets
have size at least $p^\gamma$. Lean chooses a threshold before
quantifying over the prime, character and sets.

## The sharper iteration

The construction above uses a loss factor of $32768$, takes
$A_0=2E-2$ to eliminate the early-layer term and keeps the same target
fraction. The [sharper proof](sharp-note.md) charges the early layers
explicitly, uses a loss arbitrarily close to four and varies the
fraction with the dimension.
