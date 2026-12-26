# Theorem 6 with the manuscript constants

[SixCheck.lean](SixCheck.lean) gives the statements to compare with the
manuscript. Its four conclusions use only Mathlib definitions. This
note records the proof changes that make the uniformity explicit. The
underlying [grid descent](growing-note.md), [enlargement](enlargement-note.md),
[initial estimate](initial-note.md) and [slice construction](section3-note.md)
are shared with the earlier proofs.

## One estimate for three applications

Let $m=|A|$, $n=|B|$, $t=|G|$ for a proper subgroup of the units in
$\mathbb F_p$, and $D$ count the nonzero sums outside the row's
preferred coset. In [uniform_defect](PaleySharpUniform.lean), take
$U,C>0$ with

$$
 12 U\log 4<C^3 .
$$

For all sufficiently large real $Y$, uniformly over primes, sets,
subgroups with $2t\le p$ and row preferences, the conditions

$$
 0<m,\qquad mn\le t\le mn\exp(UY^3),\qquad
 \exp(CY)\le n,\qquad t\exp(CY)\le m^2n
$$

imply $D\ge mn\exp(-CY)$. The inequality $2t\le p$ follows from
properness in the prime field. The free parameter $U$ lets us use the
same proof with several scales.

| Application | $Y$ | $U$ |
| --- | --- | --- |
| Subgroup defect | $(\log(t/(mn)))^{1/3}$ | $1$ |
| Characters on sets of sizes at least $p^\gamma$ | $(\log p)^{1/3}$ | $1-2\gamma$ |
| Cliques | $(\log p)^{1/3}$ | $1/3$ |

For the first line, [theorem_six_defect](PaleySharpRatio.lean)
converts the threshold on $Y$ into a threshold on $X=\log(t/(mn))$.
This is uniform in all the data after choosing $C$. The other lines
require trimming, described below.

## Choice of constants and dimension

[choose_rates](PaleySharpRates.lean) first chooses $0<b<C$ with
$12U\log 4<b^3$, then constants satisfying

$$
 \log4<\tau<\frac{b^3}{12U},\qquad
 \frac{U}{b^3}<g<\frac1{12\tau},\qquad
 \frac12<a<1-6\tau g,\qquad
 0<\delta\le\frac1{100},\quad \log4+60\delta\le\tau.
$$

The dimension is $i+1$. Index the descent by the dimension left
and put

$$
 z_i=\sqrt{4\tau i},\qquad
 \theta_i=\exp(-z_i/2),\qquad K_i=\lceil\exp(a z_i)\rceil.
$$

Select one fixed integer $I$ so the estimates below hold for all
$i\ge I$. At level $i$, the numerical constraints used by
[sharp_plan](PaleySharpPlan.lean) are

$$
 \begin{gathered}
 z_i+1\le\delta E,\qquad E\exp(z_i)\le n,\qquad
 0<R\le n\exp\!\left(g(z_i^3-z_I^3)\right),\\
 R<s,\qquad s+R<p,\qquad K_iR+2E<p.
 \end{gathered}
$$

Here $E$ bounds the separate degrees, $R$ is the cutoff and $s$ is
the index in the grid matrix. The goal is the strict nullity bound

$$
 \mu_{i+1}(E,R)<\theta_i R E^i .
$$

At $i=I$ the cutoff constraint gives $R\le n$, so interpolation applies.
The same stopping rule is available at every earlier step.

### Uniform estimates

Write $z=z_i$, $k=i+1$, $\theta=\theta_i$ and $K=K_i$.
[ready_eventually](PaleySharpEventual.lean) proves the existence of
a single $I$ by exponential domination of fixed powers. In particular,
for $i\ge I$,

$$
 \begin{aligned}
 &0<z,\qquad 4\tau\le\delta z,\qquad
   \log 40\le(1-a-6\tau g)z,\qquad \theta\le1/8,\\
 &64k^2\le\delta\exp((a-1/2)z),\qquad
  256\le\delta\exp((1-a)z),\qquad \exp(-\delta i)\le\delta\theta .
 \end{aligned}
$$

For example $\delta i\ge z$ follows from $z^2=4\tau i$ and
$4\tau\le\delta z$. This permits a fixed lower stopping index even
as the starting dimension tends to infinity. The conversion in
[PaleySharpReady](PaleySharpReady.lean) yields

$$
 64k^2\le\delta\theta K,\quad
 128KE\le\delta n,\quad (1-\delta)^{k-1}\le\delta\theta .
$$

## The finite loss at descent

Suppose $R>n$. Take $P=KR$, $w=EP/n$ and choose integers

$$
 L=\lceil 2w\rceil,\qquad N=\lceil(1+10\delta)w\rceil,\qquad
 M=4N,\qquad A_0=\lfloor(1+\delta)E\rfloor .
$$

[PaleySharpRound](PaleySharpRound.lean) checks the integer errors.
In particular $2Ek\le\delta w$, $2E\le\delta n$, $128w\le\delta R$,
$2E\le\delta P$ and $M+1\le4(1+12\delta)w$. For the strict root
inequality, use

$$
 \begin{aligned}
 (A_0+1)(P+A_0)&\le (1+2\delta)(1+\delta)EP,\\
 (n-A_0)(N-A_0)&\ge (1-\delta)(1+9\delta)nw .
 \end{aligned}
$$

The second coefficient is strictly larger and $nw=EP$.
[PaleySharpWindow](PaleySharpWindow.lean) verifies all the remaining
constraints, including $L+2N+(k-1)(2E-2)\le M$.

Let $B_0=\lceil R/L\rceil$ and $K_0=4(1+50\delta)$. The proposed
smaller nullity threshold at cutoff $j$ is
$(\theta/K_0)jE^{k-2}$. To see the factor four, keep the triangular
sum $M(M+1)/2$ and use $B_0L\le(1+\delta)R$ with $L\ge2w$.
The triangular contribution relative to $\theta RPE^{k-1}$ is at most

$$
 \frac{4(1+\delta)(1+12\delta)^2}{K_0}\le 1-10\delta .
$$

The two dimension costs are at most $\delta$ and $\delta/2$ on the
same scale. For the second one use $B_0M^2n\le32REP$ and $K\le n$.
The early-layer term is at most $2\delta\theta R(P+1)E^{k-1}$ because
$2E-2-A_0\le(1-\delta)E$. The sum is strictly below
$(P+1)\theta RE^{k-1}$. See [PaleySharpCost](PaleySharpCost.lean) and
[sharp_charge](PaleySharpCharge.lean). This is an exact inequality
for each allowed step.

The descent rule now requires the smaller estimate for **every**
$n<j\le M$. No choice of $j$ is assumed to be maximal.

## Enlargement with the rounded ratio

For the step from dimension $i+1$ to dimension $i$, write
$v=z_{i-1}$. By [level_move](PaleySharpProfile.lean),

$$
 0\le z-v\le\delta,\qquad 2\tau\le z(z-v),\qquad
 z^3-v^3\le6\tau z .
$$

Take

$$
 h=\left\lceil\frac{(2\tau-\delta)E}{z}\right\rceil,\quad
 x=\frac hE,\quad r=\lceil jx\rceil,\quad
 E'=E+h,\quad R'=j+r+(i-1)h,\quad s'=s+h .
$$

The bound $z+1\le\delta E$ absorbs rounding in the height.
The inequalities $0<x\le z-v\le\delta$ give
$E'\exp v\le E\exp z$. The bound $1+(i-1)h\le\delta j$ gives
$R'\le(1+x+\delta)j$. See [PaleySharpBox](PaleySharpBox.lean).

Write $\alpha=z/2+\log K_0$, $\beta=v/2-\delta$. The margin
$\log 4+60\delta\le\tau$ gives $\alpha\le(1+x)\beta$.
Taking the tangent of the exponential at $-\beta/i$ gives

$$
 \exp(-\alpha/i)+x\ge(1+x)\exp(-\beta/i).
$$

This is [mean_boost](PaleySharpMean.lean). The two terms in (14) use
the smaller nullity threshold $\exp(-\alpha)jE^{i-1}$ and the box
volume $rh^{i-1}\ge jE^{i-1}x^i$. Taking roots, adding and raising
to power $i$ gives at least

$$
 \exp(-\beta)jE^{i-1}(1+x)^i
 \ge \exp(-v/2)R'(E')^{i-1}.
$$

Here $1+x+\delta\le\exp(\delta)(1+x)$. Thus (14) recovers the
required fraction at the new dimension. [sharp_gain](PaleySharpGain.lean)
uses exactly the ratio $h/E$ after rounding.

## The cubic potential

The key cutoff comparison in [PaleySharpCutoff](PaleySharpCutoff.lean)
uses $R'\le4j\le 20w$, $K\le2\exp(az)$ and $E\exp z\le n$.
It gives

$$
 R'\le 40\exp((a-1)z)R
 \le\exp(-g(z^3-v^3))R .
$$

The second inequality follows from $z^3-v^3\le6\tau z$ and the
threshold on $\log 40$. Inserting the bound on $R$ now yields
$R'\le n\exp(g(v^3-z_I^3))$. This telescopes exactly, replacing the
integral estimate for the sum of the successive cutoffs in the paper.
The proof separately checks $R'+2h\le R$ and $K_{i-1}\le K_i$
to preserve both characteristic constraints.

## Initial dimension and absorption of polynomial factors

Choose $i=\lceil(bY)^2/(4\tau)\rceil$ and $d=i+1$. For sufficiently
large $Y$ we have $i\ge I$, $bY\le z_i\le bY+1$ and
$d\le(b^2+2)Y^2$. With

$$
 F=\lceil2d\exp(z_i)\rceil,\qquad L_0=128d^3F,
$$

[PaleySharpCapacity](PaleySharpCapacity.lean) and
[PaleySharpUniform](PaleySharpUniform.lean) prove

$$
 L_0\le\exp(CY),\qquad
 27d\exp(UY^3)\le\exp(g(z_i^3-z_I^3)).
$$

The slack is $C-b>0$ for the first bound and $gb^3-U>0$ for
the second. The constants including $I$ are chosen before $Y$.

Set $e=\lfloor n/F\rfloor$, $J=\lceil 8dt/m\rceil$,
$E=2de$, $R=2J+dE$ and $s=p-t+E-1$. The starting estimates
[PaleySharpStart](PaleySharpStart.lean) include
$256d^2\le K$ and $2048K\le F$, which let us reuse the
[unequal-size arithmetic](PaleyUnequalChoice.lean). In particular,
$R\le3J$, $mJ\le9dt$ and $t\le mn\exp(UY^3)$ give the required
initial cutoff bound. The argument from (15) then excludes
the nonzero grid agreement forced by failure of (4).
Equation (5) yields $mn\le L_0D$ as shown in
[PaleySharpDefect](PaleySharpDefect.lean).

## The character and graph deductions

For $Y=(\log p)^{1/3}$ and $1/3\le\gamma<1/2$, let $U=1-2\gamma$.
Trim both sets to

$$
 n_0=\lceil \exp(\gamma Y^3+b_0Y)\rceil .
$$

Here $b_0\ge0$ is a size parameter independent of the auxiliary
constant $b$. Suppose $p\le2kt$ and $2t\le p$ for fixed $k$.
[PaleySharpSizes](PaleySharpSizes.lean) checks, eventually,

$$
 n_0^2\le t\le n_0^2\exp(UY^3),\qquad
 \exp(CY)\le n_0,\qquad t\exp(CY)\le n_0^3
$$

whenever $\gamma>1/3$ or $C\le3b_0$.
[PaleySharpTrim](PaleySharpTrim.lean) transfers the integer bound
$mn\le L_0 D$ back to the larger sets, keeping the preferred cosets
fixed. This uses the exact averaging argument in both coordinates
before passing to real numbers.

**Equation (11).** Take $b_0=0$, fix
$c>(12(1-2\gamma)\log4)^{1/3}$ and choose $C$ strictly between the critical value and $c$.
The [complex phase argument](PaleyPhaseRow.lean) yields some row
preferences with $D\le 8k^2\operatorname{gap}_\chi(A,B)$.
The factor $8k^2$ is absorbed by $\exp((c-C)Y)$ for large $Y$.
The threshold in [PaleySharpCharacter](PaleySharpCharacter.lean)
is chosen before the character and both sets. In particular, for
$\gamma=0.49$, the upper bound $\log2\le7/10$ already gives
$12(1-2\gamma)\log4<0.70^3$.

**Equation (12).** Take $\gamma=1/3$ and $C=3b_0$.
The strict condition is $b_0>(4\log4)^{1/3}/3$, satisfied by
$0.595$. The subgroup is the squares, with $t=(p-1)/2$.
A set with all distinct ordered differences square, paired with its
negative and the identity coset in every row, has $D=0$.
[PaleySharpClique](PaleySharpClique.lean) therefore excludes every
such set at or above the real size threshold. The final graph theorem
in [SixCheck.lean](SixCheck.lean) constructs the simple graph, proves
symmetry using that $-1$ is square for $p\equiv1\bmod4$, specifies
its adjacency relation for every pair and applies the inequality to
a maximum clique. This proves the strict inequality for the clique
number itself.

The conclusions specify sufficiently large primes. The proof gives
existence of the thresholds without extracting numerical values.
