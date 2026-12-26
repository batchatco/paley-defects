# How the condition-number bound improves to 170

Let p be prime, p ≡ 1 mod 4 and p ≥ 10¹⁴. Put x = √p and γ = 1 + 1/20000.
For a nonempty support Ω of size n ≤ γx let A be its finite indices, m = |A|.
The extra index ∞ is represented by `none`. The symmetric matrix S has finite
entries χ(i−j), entries 1 between ∞ and a finite index, and 0 at (∞,∞).
Write B for the principal restriction of S to Ω.

## Column sums

Fix k in Ω and write y for the sum of the absolute values in column k of B².
For n ≤ 0.99993x, the bound y ≤ n² suffices. Otherwise m ≥ n−1 ≥ 0.9999x.
The choice J = ⌊2.002x⌋ gives

    2.001x ≤ J ≤ 2.002x,    m ≤ J ≤ t/100,    4t ≤ mJ,    t = (p−1)/2.

In [PaleyColumns.lean](PaleyColumns.lean) the sets U₊ and U₋ consist of
finite j with Sⱼₖ equal to +1 and −1 respectively. Their sizes b₊ and b₋
sum to at least m−1, since at most one finite entry can vanish. For finite i
the contribution from finite j to (B²)ᵢₖ is the difference of two character
sums. Apply the triangle inequality and sum over i. Allow one unit of error
per finite row for j = ∞ and n further units for i = ∞, even when ∞ is absent.
Writing Δ(A,U) for the deficit in (18), this gives

    y + Δ(A,U₊) + Δ(A,U₋) ≤ n² + 2n.

[PaleyFrameBounds.lean](PaleyFrameBounds.lean) combines the two estimates
from `equation18_wide` with 2(b₊² + b₋²) ≥ (m−1)² to obtain

    y ≤ n² + 2n + m + 8J − (m−8)(m−1)²/(2000J).

Both m−8 and m−1 are at least 0.999x, so the subtracted term is at least
0.000248x². Consequently

    y/x² ≤ γ² − 0.000248 + (3γ + 8·2.002)/10⁷ < (0.99993)².

Every decimal in these estimates denotes an exact rational number.
The argument works separately for every support and needs no interlacing.

## From columns to singular values

[PaleySpectral.lean](PaleySpectral.lean) proves a finite Schur estimate
for the Euclidean operator norm. For wᵢⱼ = |(B* B)ᵢⱼ|, symmetry and
2|vᵢ||vⱼ| ≤ |vᵢ|² + |vⱼ|² bound ‖Bv‖² by the maximum column sum of w
times ‖v‖². Here B is real symmetric, hence B* B = B² even when the
coefficient field is complex.

For any Φ with Gram matrix I + S/x, let F consist of its columns in Ω.
[PaleyFrame.lean](PaleyFrame.lean) identifies F* F − I with B/x. The
operator norm is at most r = 99993/100000. Every squared singular value
of F with index below n is an eigenvalue of F* F and lies in [1−r,1+r].
Mathlib numbers singular values from zero in decreasing order, so the
extreme indices are 0 and n−1. Positivity at n−1 is proved explicitly.
The squared ratio is bounded by

    (1+r)/(1−r) = 199993/7 < 170².

## Existence of the frame

[PaleyConference.lean](PaleyConference.lean) proves the character
correlation using the permutation x ↦ 1 + (b−a)(x−b)⁻¹ for a ≠ b.
The inverse of zero is zero in the field, so the value at b is 1.
The original character product vanishes at b, accounting for the
correction of −1. Including the infinity row gives S² = pI.
Thus G = I + S/x is symmetric, has trace p+1, and satisfies G² = 2G.

[PaleyRealization.lean](PaleyRealization.lean) diagonalizes G. Its
eigenvalues are 0 and 2, with exactly (p+1)/2 occurrences of 2. Taking
the corresponding orthonormal eigenvectors as rows and scaling by √2
gives ΦᵀΦ = G and ΦΦᵀ = 2I. The construction precedes the quantifier
over Ω in [FrameCheck.lean](FrameCheck.lean).
