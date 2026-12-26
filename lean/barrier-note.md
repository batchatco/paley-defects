# The sign-array obstruction in Section 9

[SevenCheck.lean](SevenCheck.lean) proves **Paley.Barrier.printed_seven**.
Fix $0<\gamma<1/2$ and $0<\eta<1/2$. For every sufficiently large
integer $p$, put $N=\lceil p^\gamma\rceil$ and $t=\lfloor(p-1)/2\rfloor$.
There is an $N$ by $N$ array of signs of mean within $1/\log p$ of
$1/2-\eta$ for which the dimension test fails on every subrectangle,
in both orientations and with every choice of row and column switches.

The construction uses abstract signs. No assertion of realizability in
a Paley graph or character table is required. The result limits the
specific test in the paper. It leaves the possibility of a fixed gap
at $p^{0.49}$ open.

## Reading the statement

* **Board** is a function on two copies of $\mathrm{Fin}(N)$ with
  Boolean values. The function **sign** sends true to $+1$ and false
  to $-1$. **flip** multiplies each entry by its row and column signs.
  **count** counts minus entries in the selected columns after switching.
  See [PaleyExtreme](PaleyExtreme.lean).
* **Blocked** in [PaleyTest](PaleyTest.lean) quantifies over all subsets
  of rows and columns, both switch functions, the dimension $d\ge1$,
  $J$, $e$, $L$ and a tuple of degrees $x_i\in[1,n]$. It assumes
  $1\le e\le n$ and uses $E=\prod_i x_i$. It asserts that

$$
 JE\le Le,\quad L\le n^d
 \quad\Longrightarrow\quad
 J\sum_a\prod_i h(x_i,r_a)\le d(t+J)E+dJL,
$$

where **slots** is $h(x,r)=(x-r)_++(x-(n-r))_+$.
For the printed test take $e=\min_i x_i$ and
$L=E+(J-1)(E-\prod_i(x_i-1))$. The result holds for any such $e,L$
satisfying the displayed hypotheses, without an upper bound on $J$.
This gives failure of (B) whenever (A) holds. The claims motivating
the dimension formulas in the prose preceding Theorem 7 are separate
from this numerical statement.

## A finite probability argument

The proof estimates the signed sums of **centered** entries on
squares of one size. Put $\mu=1/2-\eta$, $\delta=1/\log p$ and
$H=\lceil100(\log p)^3\rceil$. Choose independent signs $X$ with
probabilities $(1\pm\mu)/2$. The Lean proof in
[PaleyRandom](PaleyRandom.lean) uses explicit finite sums and products.

For $s=\pm1$, $0<\delta\le1$ and $u=(\delta/8)s(X-\mu)$, we have
$|u|\le\delta/4$ and $\mathbb E u=0$. The inequality
$|\exp u-1-u|\le u^2$ gives

$$
 \mathbb E\exp u\le\exp(\delta^2/16).
$$

**mgf** factors the expectation using the finite product-of-sums
identity. For a family of tests on $n$ entries, **simultaneous**
adds the exponential scores of all tests. If fewer than
$\exp(n\delta^2/16)$ tests are used, some array has every signed
centered sum below $\delta n$. Otherwise every array has total score
at least $\exp(n\delta^2/8)$, contradicting the expected score.

There are at most $(2N)^{2H}$ switched squares of side $H$. Each
tests $H^2$ entries. The condition $32\log(2N)<H\delta^2$ suffices.
[PaleyRandomBox](PaleyRandomBox.lean) counts just the switches on
the selected indices. The two applications of **extend_column**
extend the bound to every rectangle with both sizes at least $H$.
Thus the property **Good** holds, and it is invariant under transposition.

Taking all rows and columns and constant switches of both signs gives
the claimed mean. Also, every switched rectangle with both sizes at
least $H$ has mean at most $\mu+\delta\le1/2$. If $n\ge H$ and
at least $H$ rows were extreme, switch those with more than $3n/4$
minus entries and retain all extreme rows. Their rectangle would have
mean strictly above $1/2$. Hence the number $q$ of extreme rows
is less than $H$.

## Why no parameters pass

For a nonextreme row, $nh(x,r)\le x^2$. Multiplying across coordinates
and using (A) gives $J\prod_i h(x_i,r)\le eE$. An extreme row costs at
most $JE$. The sum on the left of (B) is at most $qJE+meE$.

Eventually $2\le H\le N$ and $HN^2\le t$. Consequently $2me\le t$.
For $n\ge H$ use $q<H$ and $e\le N$ to get $q^2e\le t$.
For $n<H$ use $q\le N$ and $e<H$ instead. The inequality
$2qeJ\le(qe)^2+J^2$ now gives $qJe+me^2\le te+J^2$.
Multiply by $E$, use $JE\le Le$ and cancel $e>0$ to obtain
$qJE+meE\le tE+JL$. This suffices for the claimed failure of (B).

[SevenCheck](SevenCheck.lean) supplies the growth estimates using
$\gamma>0$ and $1-2\gamma>0$. The parameter $p$ need not be prime
for any part of this proof.
