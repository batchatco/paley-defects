# The initial nullity estimate in (15)

[PaleyFifteen.lean](PaleyFifteen.lean) proves a finite implication from
a grid agreement to a lower bound for the same **muDim** used in (13)
and (14). The declarations in this note belong to Paley.Raise.

## The grid agreement

The hypothesis **GridAgreement** in [PaleyManyWeights.lean](PaleyManyWeights.lean)
is the form needed for the auxiliary polynomial in Section 3. Put
$U_i=T+v_i$ and $V=\prod_i U_i$. For $0\le n<J$ use the cleared weight

$$
 D_n(v)=\sum_{|\alpha|=n}\prod_i
 \binom{t+\alpha_i-1}{\alpha_i} U_i^{J-\alpha_i}.
$$

The implementation uses this finite negative binomial expansion directly.
In the paper's notation it is $V^{t+J}W_n$. The array indices
$\alpha_i<J$ suffice because $|\alpha|=n<J$. The statement asks for
coefficients $z_{n,b}\in\mathbb F_p[T]$ and a polynomial image $g$ in
the span over $\mathbb F_p[T]$ of the products $U^b$ with $0\le b_i<e$
such that

$$
 \sum_{n,b} z_{n,b} U^b D_n(v)=V^{t+J}g(v)
 \qquad (v\in B^d).
$$

**GridAgreement** additionally asks that $g(v)\ne0$ at some grid point.
[agreement_of_excess](PaleyManyConstruction.lean) constructs this
witness from failure of (4). See the [construction note](section3-note.md).

The more general **initial_from_array** only requires that the normalized
Laurent coefficient array is nonzero. The polynomial image may vanish on
the entire grid. This is the version used for [Lemma 5](FiveCheck.lean).
The [fixed-dimension note](fixed-note.md) explains the normalization.

## The bound

Assume $d\ge1$, $1\le e\le E\le t\le p$, and $M=2J+dE\le p-t$.
Write $\mu$ for the nullity at index $p-t+E-1$, dimension $d$,
separate degree parameter $E$ and cutoff $M$.

The declaration **initial_bound** proves

$$
 (J+d+E-e+1)(E-e+1)^{d-1}\le \mu+E^d .
$$

The declaration **initial_count** gives the first inequality of (15)
by retaining just $J$ in the first factor. If also $2de\le E$,
$8E\le J$ and $dE\le J$, **equation15** gives the paper's pair of
inequalities with any $\theta\le1/8$. Indeed,

$$
 (E-e+1)^{d-1}\ge \tfrac12 E^{d-1},
 \qquad \mu\ge (J/2-E) E^{d-1}\ge \tfrac18 M E^{d-1}.
$$

The explicit $1/8$ is a fraction of the initial dimension scale in this
implication. It is not a defect bound or a density of primes.

## Proof

**Normalize once.** Set $s=p-t+e-1$, $R=J+d(e-1)$ and
$L=(d-1)(e-1)+t+J$. The negative binomial diagonal of total degree $n$
is $(-1)^n$ times the binomial layer with index $p-t$. For a monomial
$U^b$ translate its exponent array by $(e-1-b_i)_i$. The change of
binomial index is the one in [the enlargement proof](enlargement-note.md).
The resulting array $f$ has cutoff $R$ and separate degree parameter $e$.
With $H_R$ denoting the cleared evaluation, **initial_test** and
**grid_start** prove $H_R(f)=V^L g$ on the grid and $f\ne0$.

**Keep the error in a small space.** We have $s+L=R+p$ as integers.
The identity for the operator $L_s$ in the enlargement proof gives

$$
 H_{R+1}(L_s f)
 = V^{L+1}g' + (L+s-R)V^L V'g
 = V^{L+1}g'
$$

in characteristic $p$. Differentiating $g$ preserves its separate degree
bounds. Each coordinate shift $b_i'\le h=E-e$ multiplies the image by
$U_i^{h-b_i'}$ after a common factor is removed. Thus every shifted
image has individual degrees below $E$. [PaleyAgreement.lean](PaleyAgreement.lean)
checks the derivative, shifts and common factor.

**Count positions.** Let $r=J+d$. The cutoff identity is
$R+r+dh=M$. Use between $0$ and $r$ differentiations, then shift
every coordinate by at most $h$. The first leading coordinate can move
by any $k\in[0,r+h]$ using $\min(k,r)$ differentiations and the
remaining $k-\min(k,r)$ monomial shifts there. This gives
$(r+h+1)(h+1)^{d-1}$ distinct leading positions. Every array is tested
at the same final cutoff $M$, with the same clearing exponent
$L+M-R-h$ on its image. [PaleyAgreementLift.lean](PaleyAgreementLift.lean)
proves this construction.

**Subtract the image dimension.** Among those positions, consider
only ones absent from the exact grid kernel. Choose a polynomial
image coefficient vector of length $E^d$ for each. Any nontrivial
polynomial relation between the vectors produces a vanishing array
with the largest participating leading position, a contradiction.
Thus at most $E^d$ positions are absent. This is **image_bound** in
[PaleyAgreementRank.lean](PaleyAgreementRank.lean). The identity
**pivot_card** from (14) completes the proof.

## A worked example

Run `python3 check-grid.py` from this directory. The independent Python check
uses $p=97$, $B=\{0,1\}$, $t=4$, $d=2$, $e=1$, $E=4$ and $J=32$.
The first three weights give three distinct rows up to symmetry.
Multiplying those weights by $(U_1U_2)^6$ makes all entries polynomial.
Replacing a column by $(U_1U_2)^6$ in the resulting determinant gives
the corresponding coefficient by Cramer's rule with denominators
cleared. The original determinant supplies the constant image in $v$.
It is nonzero at 95 of the 97 values of $T$.

The script checks the equality after clearing by $(U_1U_2)^{36}$,
including the two singular specializations. Both sides have degree at
most 81 in $T$, so the 97 evaluations suffice. Independent elimination
on each homogeneous layer gives dimension 483. At $T=1$ the four
columns corresponding to $1,x_1,x_2,x_1x_2$ already have rank four.
The full grid has only four rows, so this is also its rank over the
rational function field. The nullity is 479. The paper's first lower
bound gives 112, and **initial_bound** gives 136. This example checks
the interpretation of the definitions independently of the Lean replay.
