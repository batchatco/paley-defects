# From exceptional pairs to the clique bound

All theorem names below are in Paley.Raise unless a different namespace
is shown. The fixed-degree proof ends with two results in
[PaleyCliqueLog.lean](PaleyCliqueLog.lean). For an odd prime $p$ suppose
that $\chi(a-b)=1$ for every ordered pair of distinct elements of $A$.
Then

$$
 |A|\le p^{1/3}\exp(8\sqrt{\log p}),\qquad
 |A|\le p^{1/3+\varepsilon}\quad
 (\varepsilon>0,\ p\ge\exp((8/\varepsilon)^2)).
$$

For $p\equiv1\bmod4$ the ordered pair hypothesis holds on every clique
of the ordinary prime Paley graph. This proves the qualitative
$1/3+o(1)$ exponent. The manuscript attributes that exponent to Hagi.
The [adaptive proof](adaptive-note.md) now gives a cube-root logarithm
in the exponential factor. The [moving threshold proof](sharp-note.md)
verifies (12) with the published coefficient 0.595.

## Counting conditions in Section 3

Let $A,B\subseteq\mathbb F_p$ have sizes $m,n$. Fix a multiplicative
subgroup $H$ of order $t$ and a choice of coset $c_aH$ for each row.
Write $r_a$ for the number of $b\in B$ with $a+b\ne0$ and $a+b\notin c_aH$.
Take $e\le n$ and $1\le J\le p$. The input to
[agreement_of_excess](PaleyManyConstruction.lean) is

$$
 J\sum_{a\in A}(e-r_a)_+^d >
 d(t+J)e^d+dJ\big(e^d+(J-1)(e^d-(e-1)^d)\big).
$$

The output is exactly the **GridAgreement** used in the
[initial nullity estimate](initial-note.md), including a point of $B^d$
at which its polynomial image is nonzero.

**Free coefficients.** For each row with $r_a<e$ choose $e-r_a$ live
labels in $B$ outside its exceptions. Interpolate on the live labels
and the exceptions together, retaining only basis elements indexed by
live labels. Products in $d$ coordinates carry independent data at the
live tuples and vanish if any coordinate is exceptional. Use $J$
coefficients at each live tuple modulo $(T-a)^J$. This construction
realizes the entire count on the left. The Chinese remainder theorem
combines the rows. See [PaleySlices](PaleySlices.lean) and
[PaleyManyCoordinates](PaleyManyCoordinates.lean).

**Short list.** Write $U_i=T+v_i$, $V=\prod_i U_i$, and form

$$
 F(Z)=\prod_i\sum_{j<J}\binom{t+j-1}{j}U_i^{J-j}Z^j,\qquad
 \Psi(Z)=\prod_i(U_i-Z).
$$

The coefficients $D_j=[Z^j]F$ for $j<J$ are the cleared weights
$V^{t+J}W_j$. With $\theta=Z\,d/dZ$ the coefficient recurrence in one
variable and the product rule give
$\Psi\theta F+t(\theta\Psi)F\equiv0\bmod Z^J$.
Expand each factor of $\Psi$ as $v_i+(T-Z)$. At order $j>0$ the
full subset of labels contributes $j(\prod_i v_i)D_j$.
The coefficient $j$ is invertible since $j<J\le p$. Every other
surviving term uses a proper subset. After multiplying by a label
monomial the individual exponents never exceed those of the target
and their sum strictly decreases. One induction on total label degree
therefore suffices. The retained indices have order zero or at least
one zero label exponent, giving exactly
$L=e^d+(J-1)(e^d-(e-1)^d)$ indices. See
[PaleySeriesODE](PaleySeriesODE.lean),
[PaleyManyRecurrence](PaleyManyRecurrence.lean) and
[PaleyManyShort](PaleyManyShort.lean).

**Degree tests and equality.** Work locally with $z=T-a$ at row $a$.
The short list expands the product of the interpolated polynomial $Q$
and $c_a^{dt}\sum_{j<J}z^jD_j$. Lift the reduced coefficient vectors by
the Chinese remainder theorem. Test the leading $d(t+J)$ coefficients
of each of the $e^d$ coordinates of $Q$ and the leading $dJ$
coefficients of each of the $L$ lifted coordinates. A nonzero data
vector survives by the dimension inequality. Recovery on the live
tuples supplies the nonzero grid value. This also forces the degree
cutoffs to be positive.

At each grid point, the difference between $V^{t+J}Q$ and the lifted
sum is divisible by $(T-a)^J$ for every $a$. An exceptional coordinate
kills the row through $Q$. On the other tuples, evaluate the finite
product at the nilpotent $z$ in the quotient ring. A coordinate with
$a+v_i=0$ has $U_i=z$ there, so every summand in that factor contains
$z^J$. Repeated labels cause no restriction. The product of the local
divisors has degree $mJ$, strictly above the degree of the difference.
Hence the difference is zero. Converting label monomials to powers of
$U_i$ after these tests supplies the required form of the agreement.
See [local evaluation](PaleyManyLocal.lean), [lifting](PaleyManyLift.lean),
[conversion](PaleyManyConvert.lean) and [global equality](PaleyManyGlobal.lean).

## From (13)–(15) to a finite bound

The numerical proposition **Plan** in
[PaleyFinitePlan](PaleyFinitePlan.lean) certifies that the nullity is
strictly below a real number. Its four rules are interpolation at
$R\le n$, weakening an upper bound, enlargement by (14), and descent
by (13). At a descent step the next bound must hold for **every**
cutoff $n<j\le M$. Smaller cutoffs already have nullity zero.
[PaleyFiniteBudget](PaleyFiniteBudget.lean) bounds the sum of nullities
by $\beta M(M+1)/2$ when the smaller bounds are $\beta j$.

A [Schedule](PaleyFiniteGap.lean) uses the initial lower bound from
(15) as the strict upper threshold. This rules out the agreement
constructed above. Thus (4) holds, and **Schedule.gap** gives (5)
with denominators cleared. Writing $D=\sum_a r_a$, we obtain

$$
 meJ\le dJD+dte+2deJ+d^2J^2.
$$

The quadratic case uses the exact contribution of zeros to the character
sum. For the clique application take $B=-A$, the subgroup of squares and
the preferred coset of $1$ throughout. The diagonal sums are zero and
all other pairs give squares, so $D=0$.

## One choice of parameters in every dimension

The following choices deliberately leave slack. The proof of
[fixed_plan](PaleyFixedPlan.lean) holds $E$ fixed. For dimension $k\ge1$,
cutoff $R\ge1$, and positive integers $E,D_0$, it proves a strict
nullity bound $RE^{k-1}/D_0$ whenever the following inequalities hold.

$$
 \begin{gathered}
 q\ge2,\qquad K\ge256k^2D_0\,32768^{k-1},\\
 128KEq\le n\le256KEq,\qquad R\le nq^{k-1},\\
 R<s,\qquad s+R<p,\qquad KR+2E<p .
 \end{gathered}
$$

If $R>n$, then $k\ge2$. Use $P=KR$, $M=\lceil R/q\rceil$,
$L=N=\lfloor M/4\rfloor$ and $A_0=2E-2$. The last choice removes
the contribution from the invisible early layers. The new cutoff is
at most $nq^{k-2}$. The induction replaces $D_0$ by $32768D_0$
in dimension $k-1$.

For the root count, $M\ge128KE$ and
$nM\ge128KER$. The left side $(A_0+1)(P+A_0)$ is at most $4EKR$,
whereas $(n-A_0)(N-A_0)\ge nM/16$. The number of blocks
$B_0=\lceil R/L\rceil$ satisfies $B_0M^2q\le36R^2$.
[PaleyFixedWindow](PaleyFixedWindow.lean) verifies the floor and
ceiling estimates. The strict cost comparison in
[PaleyFixedCharge](PaleyFixedCharge.lean) is first proved over the
natural numbers with denominators cleared, then transferred to the
real nullity bounds.

## Eliminating the parameters

Set $K=256d^2\cdot8\cdot32768^{d-1}$ and let $q$ be the smallest
integer with $p\le q^{3d-1}$. Write $y=q^d$. For the large range
$y>16K\,2^{3d-1}$, the ceiling estimate
$q^{3d-1}<2^{3d-1}p$ gives $16K(yq^{d-1})<p$.
[PaleyFixedSchedule](PaleyFixedSchedule.lean) uses

$$
 e=q^{d-1},\quad J=ye,\quad E=2de,\quad
 n=256Kdy,\quad R=2J+dE,\quad D_0=8 .
$$

If the clique has at least $n$ vertices, restrict it to exactly $n$.
With $m=n$ and $D=0$, divide (5) through by $eJ$ and use
$t\le p\le yJ$. This gives $n\le dy+2d+d^2y$, contradicting
$n=256Kdy$. See [PaleyFixedClique](PaleyFixedClique.lean).

For smaller $y$, use $|A|\le p\le y^3$. Combining both ranges in
[PaleyCliquePower](PaleyCliquePower.lean) gives
$|A|\le(16K\,2^{3d-1})^2y$. Since $y^{3d-1}\le2^{d(3d-1)}p^d$
and $d\le 2^d$, [PaleyCliqueThreshold](PaleyCliqueThreshold.lean)
proves

$$
 |A|^{3d-1}\le (2^{41d})^{3d-1}p^d,\qquad
 p\ge 2^{246d^2}\ \Longrightarrow\ |A|^{3d}\le p^{d+1}.
$$

For the real bound put $x=\sqrt{\log p}$. If $x\le12$, then
$\log p\le(\log p)/3+8x$. Otherwise take $d=\lceil x/16\rceil$.
The contribution $41d\log2$ is at most $16x/3$ using $\log2\le7/8$,
and $x\le8(3d-1)$ gives $x^2/(3(3d-1))\le8x/3$.
These two estimates prove the displayed square-root logarithmic bound.
The empty set is handled separately. Finally, $x\ge8/\varepsilon$
absorbs the entire extra term into $\varepsilon\log p$.
