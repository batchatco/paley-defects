# Paley defects, grid descent and frame bounds in Lean

**The Lean companion covers all eight numbered results and the two
Fourier normalizations.** The statements use finite coefficient arrays
for grid separation and an explicit numerical test for the sign-array
obstruction. The proof map below identifies the comparison points.

Theorem 6 holds with the manuscript's constants. For all
sufficiently large primes $p\equiv1\bmod4$, the Paley graph satisfies

$$
 \omega(G_p)< p^{1/3}\exp\!\big(0.595(\log p)^{1/3}\big).
$$

For every fixed integer $k\ge2$ and all sufficiently large primes, every
complex multiplicative character $\chi$ of order $k$ satisfies

$$
 1-\frac{1}{mn}\sum_{a\in A}\left|\sum_{b\in B}\chi(a+b)\right|
 \ge \exp\!\big(-0.70(\log p)^{1/3}\big)
 \qquad(m=|A|\ge p^{0.49},\ n=|B|\ge p^{0.49}).
$$

The same formalization proves the full range of (11) and the subgroup
defect estimate for every $C>(12\log4)^{1/3}$. The prime thresholds
are existential. The [proof note](sharp-note.md) explains the uniform
bounds and the changes to the argument in Section 8.

Lean also proves Theorem 1, Corollary 8 and the finite estimates
(13)–(15) used in the descent. For the frame result the condition
number is strictly below 170 at the original support size and prime threshold.

This directory contains the Lean proofs for Bradley Arthur Taylor's
[Quantitative gaps in bilinear character sums over prime fields](https://doi.org/10.5281/zenodo.25663371).
[Revision 5](../paper/main.tex) incorporates the wider two-variable window
and stronger numerical bounds proved here. The original comparison was against
[Revision 4 with updated attribution](https://github.com/batchatco/paley-defects/blob/b1d85425873021def74f7a9aa96de7b5a044c710/paper/main.tex).

## Proof map for the published statements

| Manuscript | Main Lean declarations | Coverage |
|---|---|---|
| Theorem 1 | [printed_one](PaperCheck.lean), [explicit_wide, quantitative, balanced](PaleyTheoremOne.lean) | (1) in the wider window via explicit_wide, and both consequences |
| Theorem 2 | [printed_two](TwoCheck.lean), [printed_two_balanced](PaleyBalanced.lean) | General sizes and balanced specialization of (2) |
| Corollary 3 | [printed_three](ThreeCheck.lean), [printed_three_power](PaleyPower.lean) | Constant gap with denominator 9000, or 4500 at order two, and (3) |
| Lemma 4 | [slice_of_no_agreement](PaleyManyConstruction.lean), [gap_of_slice](PaleyDefects.lean) | Exact slice inequality (4) and consequence (5) |
| Lemma 5 | [separate_two, separate_fixed](FiveCheck.lean) | Separation in both regimes, including polynomial image zero |
| Theorem 6 | [printed_six, printed_11, printed_070, printed_12](SixCheck.lean) | Uniform defect, complex characters and clique number |
| Theorem 7 | [printed_seven](SevenCheck.lean), [Blocked](PaleyTest.lean) | Sign-array construction with mean error at most $1/\log p$ and failure of the comparison test |
| Corollary 8 | [frame_expanded](FrameCheck.lean), [corollary_eight](PaleyFrame.lean) | Real frame realization and the bounds for matrices with its Gram matrix |
| Fourier remarks | [gauss_exact](PaleyGauss.lean), [fourier_gram](PaleyFourierGram.lean), [weighted_frame, equal_frame](FourierCheck.lean) | Signed Gauss sum and condition numbers below 170 and 171, respectively |

The [fixed-dimension note](fixed-note.md) covers Theorem 2, Corollary 3
and the grid lemmas. The [sign-array note](barrier-note.md) describes
the different probability argument for Theorem 7. The [Fourier note](fourier-note.md)
derives the Gauss sum sign and explains both matrix conventions.

## Checking Theorem 6

Read [SixCheck.lean](SixCheck.lean) first. Its four statements use only
Mathlib definitions. The threshold in (11) is chosen before the prime,
the character and the two sets. The graph in (12) is specified by an
if-and-only-if for every pair of vertices.

| Declaration in PaperCheck | What the statement checks |
| --- | --- |
| printed_six | Uniform threshold on $X=\log(t/(mn))$ for unequal sizes, with the exceptional pairs counted explicitly. |
| printed_11 | Relative gap for $1/3<\gamma<1/2$ and $c>(12(1-2\gamma)\log 4)^{1/3}$. |
| printed_070 | Exact decimal specialization $\gamma=0.49$ and $c=0.70$. |
| printed_12 | Mathlib's clique number for the graph of distinct vertices with square difference, with coefficient $0.595$. |

The proof uses the [complete charge estimate](PaleySharpCharge.lean),
the [enlargement inequality](PaleySharpGain.lean) and a
[cubic potential](PaleySharpCutoff.lean) to prove a
[uniform descent](PaleySharpPlan.lean). The
[choice of dimension](PaleySharpUniform.lean) works for all sufficiently
large inputs. The [subgroup](PaleySharpRatio.lean),
[character](PaleySharpCharacter.lean) and [clique](PaleySharpClique.lean)
deductions use that same choice.

## Earlier explicit bounds

The [first adaptive iteration](adaptive-note.md) keeps the fractional
threshold fixed. It also gives bounds for every odd prime, useful when
no lower prime threshold is specified. In this table $x=(\log p)^{1/3}$.

| Declaration in Paley.Raise | Statement |
| --- | --- |
| [adaptive_plan](PaleyAdaptivePlan.lean) | Repeated descent and enlargement with a fixed target fraction. |
| [clique_cube_log and clique_rate](PaleyAdaptiveResult.lean) | All-prime clique bounds with exponents $20x$ and $7.98x+58.8$ in the exponential factor. |
| [character_rate](PaleyPhaseResult.lean) | A finite version with explicit dependence on $k$. |

## From exceptional pairs to cliques

The [construction note](section3-note.md) traces the argument from
the slice count to a first clique bound with a square-root logarithm.
The [iteration note](adaptive-note.md) explains how enlarging the kernel
at each step improves this to a cube-root logarithm.

| Declaration in Paley.Raise | Result |
| --- | --- |
| [agreement_of_excess](PaleyManyConstruction.lean) | Failure of (4) gives a polynomial agreement with nonzero grid value in any dimension. |
| [Plan.sound](PaleyFinitePlan.lean) | Numerical descent and enlargement steps certify strict nullity bounds. |
| [Schedule.gap and quadratic_gap](PaleyFiniteGap.lean) | Equation (5) and a quadratic character gap under the stated numerical conditions. |
| [fixed_plan](PaleyFixedPlan.lean) | A sufficient condition in every dimension, proved by induction over all smaller cutoffs. |
| [clique_explicit](PaleyCliqueThreshold.lean) | For each positive integer $d$, $\lvert A\rvert\le 2^{41d}p^{d/(3d-1)}$. |
| [clique_threshold](PaleyCliqueThreshold.lean) | If $p\ge 2^{246d^2}$, then $\lvert A\rvert^{3d}\le p^{d+1}$. |
| [clique_sqrt_log and clique_epsilon](PaleyCliqueLog.lean) | The earlier bound with factor $\exp(8\sqrt{\log p})$ and its explicit $\varepsilon$ version. |

## Growing-dimensional descent

[PaleyRecursion.lean](PaleyRecursion.lean) states the recursion for a finite
set B in the prime field, in every dimension k ≥ 2. The definitions
`aDim` and `muDim` are used on both sides. See the
[proof note](growing-note.md) for the matrix model, hypotheses and the
saving when a grid label occurs more than once.

| Declaration in `Paley.Growing` | Result |
| --- | --- |
| `equation13` | Section 7, equation (13), with denominators cleared. |
| `descent` | Replaces 2(k−1)M by (k−1)M in the first term inside the block estimate. |
| [`base_case`](PaleyGridBase.lean) | The grid kernel is zero for R ≤ cardinality of B. |
| [`aDim_bound`](PaleyDimension.lean) | For k, E ≥ 1, the dimension is at most R(Eᵏ−(E−1)ᵏ) ≤ kREᵏ⁻¹. |

## Kernel enlargement

[PaleyFourteen.lean](PaleyFourteen.lean) proves **Paley.Raise.equation14**
for the same matrix nullities used in (13). The stronger
**Paley.Raise.enlargement** allows the new cutoff to equal s and needs
only s+h < p for the characteristic bound. The [enlargement proof
note](enlargement-note.md) explains how polynomial witnesses count the
full nullity over the rational function field.

[PaleyBox.lean](PaleyBox.lean) proves **Paley.Box.lattice_box_root** in
every dimension j ≥ 1. For a finite nonempty set of lattice points,
adding an integer box increases the jth root of its cardinality
by at least the geometric mean of the box side lengths. The
[box estimate](box-note.md) gives the finite slicing argument.

## Initial nullity from a grid agreement

[PaleyFifteen.lean](PaleyFifteen.lean) proves **Paley.Raise.equation15**
from **GridAgreement** in [PaleyManyWeights.lean](PaleyManyWeights.lean).
The latter specifies the cleared negative binomial sums, the degree
bounds and a grid point with nonzero value. The more general
**initial_from_array** only needs a nonzero normalized coefficient array. Under the finite hypotheses
in [the proof note](initial-note.md), **initial_bound** improves the
first factor J to J+d+E−e+1. The second inequality holds for any initial
fraction at most 1/8. These are bounds on kernel dimensions.

## Paley frames

Start with [FrameCheck.lean](FrameCheck.lean). The statement of
`PaperCheck.frame_expanded` uses only standard Lean and Mathlib definitions.
It gives one real matrix Φ with (p+1)/2 rows and p+1 columns, specifies all
entries of ΦᵀΦ and proves ΦΦᵀ = 2I. For every prime p ≡ 1 mod 4 with p ≥ 10¹⁴,
the same matrix satisfies the following bounds on every nonempty support Ω
of size at most ⌊(1+1/20000)√p⌋. Write A for the selected columns.

| Quantity | Revision 4 | Revision 5 |
| --- | --- | --- |
| Euclidean operator norm of A* A − I | < 39999/40001 | ≤ 99993/100000 |
| Largest divided by smallest singular value | < 200 | < 170 |

[PaleyFrame.lean](PaleyFrame.lean) proves both statements for any real
or complex matrix with the exact Paley Gram matrix in Section 10. See
`Paley.Frame.corollary_eight` and `Paley.Frame.frame_bound`.
[PaleyRealization.lean](PaleyRealization.lean) supplies the real frame in
the stated dimension. The [proof note](frame-note.md) explains the constants,
the treatment of infinity and the singular-value indexing.

## Defect estimates

[PaperCheck.lean](PaperCheck.lean) states the Revision 4 versions of (1) and
(18) over the rationals. For the stronger Revision 5 versions use
[explicit_wide](PaleyTheoremOne.lean) and
[equation18_wide](PaleyQuadratic.lean) with denominators cleared.
All declaration names below are in namespace `Paley`.

For finite subsets A, B of the prime field of sizes m, n, let H be a proper
subgroup of the units of order t. Each row a has its own preferred coset
c(a)H. The [definition of D](PaleyDefects.lean) sums the number of b in B
such that a+b is nonzero and outside that coset. The function c is defined
on the whole field, but only its values on A enter the sum.

| Declaration | Result |
| --- | --- |
| `theorem_one` | For e positive, 0 < n ≤ J, 100J ≤ t and 600eJ ≤ n², equation (1) holds. |
| `explicit_wide` | The same conclusion holds under 500eJ ≤ n² with the other hypotheses unchanged. |
| `quantitative` | (mn)² ≤ 30000tD if m ≥ 500, mn ≤ t, mn² ≥ 6000t and m³n² ≥ 2000000t². |
| `balanced` | The same numerical bound for m = n > 0, n² ≤ t and 20⁵t² ≤ n⁵. |
| `quadratic_exact` | For the quadratic character, some choice of row signs gives an exact deficit of 2D plus the number of zero entries. |
| `equation18`, `equation18_wide` | The difference sum in Section 10 satisfies (18) with denominators 1200J and 1000J, respectively. |

The first two theorems use the integer form of (1), multiplied by 2J,

    m e J ≤ 2 J D + 2 t e + 4 e J + 4 J².

This avoids truncated subtraction when the bracket on the right of (1) is
negative. The wider window increases the allowed upper bound on eJ by a
factor of 6/5. The effect on D depends on the choice of integers e and J.
See the [two-variable descent note](descent-note.md) for the proof.

In (18), take an odd prime, t = (p−1)/2, U ⊆ A, b = |U| and
8 ≤ m ≤ J with 100J ≤ t and 4t ≤ mJ. With χ equal to Mathlib's
`quadraticChar (ZMod p)`, the stronger estimate is

    mb − ∑_{i ∈ A} |∑_{j ∈ U} χ(i−j)| ≥ (m−8)b²/(1000J) − m/2 − 4J.

The formal statement multiplies through by 1000J in the integers.
It includes U empty and the case in which the parameter e rounds to zero.

## Defect proof map

1. **Rows and exceptional slices.** `PaleyCRT`, `PaleySlices`, `PaleyLocal`
   and `PaleyDefects` encode local polynomial data and the zero convention.
   `PaleyReduction` defines the polynomial agreement that must be ruled out.
2. **Compression.** `PaleyRecurrence` and `PaleyShort` reduce the cleared
   weights to e² + (J−1)(2e−1) generators. `PaleyCoordinates`, `PaleyLift`
   and `PaleyCompression` construct the linear tests and prove `compression`.
3. **Independence and normalization.** `PaleyPole`, `PaleyDifferentiate`,
   `PaleyLayers`, `PaleySeed`, `PaleyStart` and `PaleyImages` construct
   Je independent polynomials whose grid values lie in a span of size at
   most 4e². `PaleyBasis`, `PaleyRows`, `PaleyEvaluation` and `PaleyEncoding`
   turn these data into polynomial relations.
4. **Separation.** `PaleyJets`, `PaleyMultiplicity`, `PaleyIndex` and
   `PaleyDescent` supply the Wronskian and finite-difference arguments.
   `PaleyRemainder`, `PaleyRank` and `PaleyGrid` give the rank contradiction
   with the integer cutoffs in `PaleyCutoffs` and `PaleyWide`.
5. **Conclusion.** `PaleyTheoremOne` proves `Norm.pole_step` and `encoding`
   and combines all steps. The intermediate propositions `Compression`
   and `Encoding` are fully discharged. `PaleyQuadratic` identifies the
   subgroup and counts wrong signs and zeros exactly before applying (1).

## Scope

The numbered conclusions have Lean proofs. Several proofs differ from
the manuscript. In particular Theorem 2 follows from the dense and
growing-dimensional estimates, Section 8 uses a telescoping cubic estimate
and Theorem 7 uses a finite exponential moment argument.

For Lemma 5 the formal statements work after clearing denominators in
$T$ and shifting Laurent exponents. The [dictionary](fixed-note.md)
explains the translation from the paper's rational functions. There is
no separate Lean equivalence theorem between the two representations.
Theorem 7 proves the obstruction to (A) and (B) directly. The surrounding
explanation of why those dimensions arise from the two-polynomial
construction is outside the formal statement.

This is a companion to the results in the cited version. It does not
certify every intermediate assertion in the prose, priority claims,
or any stronger form of the Paley graph conjecture.

## Reproduce the check

Use Git and elan with Lean 4.35.0. The Lake manifest pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all eight other
dependency revisions. From the repository root run

```bash
cd lean
set -eo pipefail
sha256sum -c SHA256SUMS
lake exe cache get
CHECK_JOBS=4 bash verify.sh | diff -u replay.txt -
```

With a compiled copy of this exact Mathlib checkout and its dependencies,
you can skip the cache command and set `MATHLIB_DIR` to its path.
The verifier builds the 163 proof modules from source in a temporary
directory with warnings treated as errors, then replays each in a fresh
`leanchecker` process. `CHECK_JOBS` sets the replay parallelism.
The [transcript](replay.txt) includes all 562 named checks in
[AxiomAudit.lean](AxiomAudit.lean). A successful diff prints nothing.

The final [exhaustive audit](audit/AllAxioms.lean) reports separately
on standard error. It checks 2,523 declaration constants, including
2,054 theorem constants and any generated declarations in the proof
modules. Permitted axiom dependencies are `propext`, `Classical.choice`
and `Quot.sound`. Temporary files are removed on exit.

The optional [worked example](check-grid.py) uses only the Python standard
library. Run `python3 check-grid.py` separately to check a concrete agreement
over the field of 97 elements and compute its matrix nullity.

Run `python3 check-adaptive.py` to check the [numerical examples](check-adaptive.py)
for the earlier fixed-fraction iteration. The script uses exact integers and rational
numbers and follows the largest smaller cutoff at each step. The Lean
induction covers the full range of cutoffs.

## Provenance

`PaleyJets.lean` uses selected parts of the author's local
`flt-case1-hasse/release/fp-poly-sparsity/FpPolySparsity/Inverse/Local/` files
`Wronskian.lean` (lines 74–175 and 202–217) and `Jets.lean` (lines 23–139,
144–155, 165–171 and 192–211). The namespace and imports were adapted to keep
the package independent of the rest of that project. OpenAI Codex prepared this
formalization checkpoint. See the manuscript for the mathematical references
and provenance of the original argument.
