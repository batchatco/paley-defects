# Saving half the remainder conditions in two variables

[PaleyTheoremOne.lean](PaleyTheoremOne.lean) proves equation (1) under
500eJ ≤ n² in `Paley.explicit_wide`. The other hypotheses are unchanged.
The key saving is in the normalized relation space in Section 5.
The passage from a grid agreement to this space is proved in
`Paley.Norm.family_of_agreement` and `Paley.Norm.family_system`.

## The local calculation

Let the top degree be q, the upper end of its block be q+r, and
write U = T+u and V = T+v. Clear the first variable with exponent q+r.
For the coefficient of the j-th power of the second variable write W_j.
Triangular support gives U^(r+j) dividing W_j. Let L_j be the CRT lift of
W_j modulo U^M over the labels u, for 0 ≤ j < M.

Consider the polynomial in T

    S_v = sum_{j<M} L_j V^(M-j).

For v different from u, multiply by V^(q−M) and use the original cleared grid
identity. Terms j ≥ M vanish modulo U^M. Cancel V^(q−M) by coprimality.
For v = u the divisibility U^j | W_j gives U^j | L_j. Each term already
contains U^M. Thus S_v is divisible by the full product over u.

The strict cutoff deg L_j < nM−M now forces S_v = 0. Interpolating the
reversed coefficients at the n distinct labels T+v forces every L_j to vanish
because M < n. This uses the additional factor in the coefficient on the
diagonal, saving M top coefficients in each of M rows relative to the
Revision 4 degree cutoff nM−2M.

## One map for all blocks

Use the fixed block endpoints l = hN + N−1 for 0 ≤ h ≤ floor(R/N).
For each endpoint truncate first, take the CRT lift, and read out its top
M coefficients for each of the M rows. This defines a single linear map.
For a nonzero relation use the block h = floor(q/N). The truncated row at
this endpoint is exactly the cleared row with r = l−q. If all recorded
coefficients vanish, the local calculation supplies the divisibilities,
contradicting the index and Wronskian bound. Thus the map is injective,
and its dimension cost is at most

    (floor(R/N)+1) M².

See `Presented.detected` and `relation_rank` in [PaleyRank.lean](PaleyRank.lean).
This choice includes a possible extra block rather than requiring a ceiling
division identity.

## Numerical consequence for normalized relations

Use 500eJ ≤ n², n ≤ J, 100J ≤ t and 2t < p with n,e positive. Put

    b = 4e−2,     R = 2J+4e,
    P = floor(159J/4),     N = floor(165eJ/n),     M = 3N+b.

Lean checks M < n, b < N, P+b < p and the strict Wronskian inequality.
The integer estimates 100M² ≤ 302JeN and 100(floor(R/N)+1)N ≤ 234J
bound the cost by 7.0668 J²e. If the normalized dimension a and nullity ν
satisfy a ≤ 4eR and ν ≥ Je−4e², the lower bound for the dimension of
polynomial relations is at least

    ((159/4)(496/500) − 8(1004/500)²) J²e = 7.175488 J²e.

The two bounds contradict one another. The Lean proof uses integer
inequalities throughout. See [PaleyWide.lean](PaleyWide.lean) and
`normalized_descent` in [PaleyGrid.lean](PaleyGrid.lean).

## Effect on the quadratic estimate

For the difference sum in (18), let b be the number of selected columns.
Choose e = floor(b²/(500J)) and write Δ for the deficit. When e is
positive, the exact wrong-sign identity gives Δ ≥ 2D. With 4t ≤ mJ,
equation (1) gives

    Δ ≥ e(m−8)/2 − 4J.

This inequality also holds for e = 0 since Δ ≥ 0. Using m ≥ 8 and
e ≥ b²/(500J) − 1 and dropping a positive constant gives

    Δ ≥ (m−8)b²/(1000J) − m/2 − 4J.

See `Paley.equation18_wide` in [PaleyQuadratic.lean](PaleyQuadratic.lean).
