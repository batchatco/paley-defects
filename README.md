# Quantitative gaps in bilinear character sums over prime fields

[Bradley Arthur Taylor](https://orcid.org/0009-0006-5164-4676) · 26 December 2026

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25652875.svg)](https://doi.org/10.5281/zenodo.25652875)
[![Lean verification](https://github.com/batchatco/paley-defects/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/batchatco/paley-defects/actions/workflows/lean.yml)

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification scripts](checks/)

[Zenodo v1.1.0](https://doi.org/10.5281/zenodo.25663371) · [Lean proofs and replay instructions](lean/README.md) · [Tagged source](https://github.com/batchatco/paley-defects/tree/v1.1.0)

Revision 5 adds a Lean 4.35.0 companion for all eight numbered results and both Fourier normalizations. Compared with [Revision 4](https://doi.org/10.5281/zenodo.25652876), the two-variable grid argument admits $500eJ\le n^2$ in place of $600eJ\le n^2$. This strengthens the character gap and the frame bound. The clique bound is unchanged.

## Results

For the quadratic character $\chi$ modulo an odd prime $p$, take sets $A,B$ of sizes $m,n$ sufficiently large in terms of $c$. When $mn\ge cp$ for fixed $c>0$, Corollary 3 gives

$$
\frac{1}{mn}\sum_{a\in A}\left|\sum_{b\in B}\chi(a+b)\right|
\le 1-\frac{\min(2c,1)}{4500}.
$$

The absolute values allow the preferred sign to vary by row. The proof counts exceptions to a prescribed multiplicative coset in each row using an auxiliary polynomial.

- For a character of any fixed order at least two and $m,n\ge p^{0.49}$, Theorem 6 gives a relative deficit of at least $\exp(-0.70(\log p)^{1/3})$ for sufficiently large $p$. A fixed positive deficit at this scale remains open here.
- For sufficiently large primes $p\equiv1\pmod4$, the clique number of the Paley graph is less than $p^{1/3}\exp(0.595(\log p)^{1/3})$.
- For primes $p\equiv1\pmod4$ with $p\ge 10^{14}$, every nonempty selection of at most $\lfloor(1+1/20000)\sqrt p\rfloor$ columns of the Paley equiangular tight frame has singular-value condition number below 170. This is a constant-factor improvement in support size. The power gain in [Bandeira’s Conjecture 29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/) remains open here.

The paper includes the grid proofs and builds on [Cochrane](https://arxiv.org/abs/2612.36673v1) and [the note contributed by Hagi](https://hexagonmath.org/2612.06635v1).

## Formal verification

[Lean verification](https://github.com/batchatco/paley-defects/actions/workflows/lean.yml) runs on GitHub-hosted Linux runners for pushes, pull requests and manual runs. It uses the pinned Lean toolchain and Mathlib dependencies, builds every local proof module from source, replays each with `leanchecker` and runs both axiom audits. It also compares the complete standard output of `lean/verify.sh` with [the saved transcript](lean/replay.txt).

The badge tracks `main`. CI was added after v1.1.0. On GitHub the v1.1.0 verifier compiled and replayed every module, then reached its memory limit loading the combined audit. The current verifier allows 8192 MB for the two audits and retains the 3800 MB limit for individual proofs. The Lean sources, audit criteria and expected transcript are unchanged.

The job summary gives a digest covering all 165 tracked `.lean` files, including both audits. For [v1.1.0](https://github.com/batchatco/paley-defects/tree/v1.1.0/lean) the digest is `1d8d057273d2dde948912e23b697094114062c584686f46d0b750c27c62f0760`. Reproduce it from the root of a clean Git checkout with GNU coreutils.

```bash
cd lean
git ls-files -z -- '*.lean' | xargs -0 sha256sum | sha256sum
```

The [proof map](lean/README.md) links the statements to Lean declarations and gives the commands for a fresh build, kernel replay and axiom audit. Lemma 5 uses coefficient arrays after clearing denominators. Theorem 7 formalizes the numerical obstruction to satisfying (A) and (B) simultaneously. The discussion motivating that test is outside the formal statement.

## Reproduce the finite checks

From the repository root use Python 3.10 or later with assertions enabled, GNU Make, diff and sha256sum. The Python scripts need only the standard library.

    sha256sum -c SHA256SUMS
    make check

The first command checks the included manuscript, code and expected outputs. The second verifies the Lean source manifest, compares the four scripts below with their expected outputs and runs two additional [grid](lean/check-grid.py) and [adaptive](lean/check-adaptive.py) examples. Run the Lean replay separately as described above.

| Script | Scope |
| --- | --- |
| [local.py](checks/local.py) | Local polynomial identities and congruences |
| [bounds.py](checks/bounds.py) | Exact numerical bounds, trimming cases and algebraic identities |
| [extension.py](checks/extension.py) | Early slices, kernel filtrations and sign arrays |
| [frame.py](checks/frame.py) | Corollary 8 constants, column decompositions and Fourier normalizations |

## Build the manuscript

Run `make local` with a local TeX Live installation or `make` with Podman and a local TeX Live image. Both targets run pdfLaTeX twice without shell escape, writing `tmp/pdfs/main.pdf`. The PDF in `paper/` remains unchanged. The bibliography is inline. The manuscript uses newpxtext, newpxmath, fancyhdr, titlesec, microtype, xcolor, hyperref, geometry, amsthm and amsmath. The distributed PDF was built with TeX Live 2026.

## Provenance and AI disclosure

Bradley Arthur Taylor directed the investigation toward the Paley graph problem and coordinated successive rounds of review. AI assistants, including OpenAI Codex, Claude, and Gemini Neon, contributed extensively to developing and checking the arguments, preparing computational tests, drafting the manuscript and reviewing revisions. The Python checks cover finite examples and arithmetic estimates. OpenAI Codex developed the Lean companion and Gemini Neon independently rebuilt and checked it.

## Citation

For the exact release used here, cite [version 1.1.0](https://doi.org/10.5281/zenodo.25663371). The [all-versions DOI](https://doi.org/10.5281/zenodo.25652875) resolves to the latest release.

```bibtex
@misc{taylor2026paley,
  author       = {Taylor, Bradley Arthur},
  title        = {Quantitative gaps in bilinear character sums over prime fields},
  year         = {2026},
  publisher    = {Zenodo},
  howpublished = {Preprint},
  version      = {1.1.0},
  doi          = {10.5281/zenodo.25663371},
  url          = {https://doi.org/10.5281/zenodo.25663371}
}
```

## Licenses

- [CC BY 4.0](LICENSE-PAPERS.md) for the manuscript and its LaTeX source
- [MIT](LICENSE) for the Lean companion, scripts, expected outputs, software documentation and build configuration
