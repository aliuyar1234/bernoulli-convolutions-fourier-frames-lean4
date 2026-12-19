# Verification of Fu–Song–Wang, Conjecture 5.1

19 December 2026 · [Original question](https://arxiv.org/pdf/2607.10547v2#page=14) · [Lean statements](./Interface.lean) · [Proof map](./README.md) · [Paper](PAPER.pdf)

**Lean proves the negation of the proposed equivalence.** The counterexamples have ordinary, unweighted Fourier frames. The two public results `exact_negation` and `generic_frames` use only `propext`, `Classical.choice` and `Quot.sound`. Three checkers accepted an export of their proofs and dependencies.

## What the two statements say

Fu, Song and Wang ask whether, for every $0<\rho\le 1/2$ and $d>0$, the symmetric two-digit law admits a Fourier frame if and only if $\rho=1/(2k)$ for a positive integer $k$. The following comparison uses [arXiv:2607.10547v2](https://arxiv.org/abs/2607.10547v2). The checked file spells out the measure, integrals and bounds without using project definitions in the two theorem statements.

| In the source | In `exact_negation` |
| --- | --- |
| [Conjecture 5.1, p. 14](https://arxiv.org/pdf/2607.10547v2#page=14) | The outer negation covers the universally quantified equivalence. Both parameters are real. The domain includes $r=1/2$, requires $r,d>0$ and imposes no arithmetic hypothesis. The right side requires a natural $k>0$ with $r=1/(2k)$. |
| [Series (1.2), p. 2](https://arxiv.org/pdf/2607.10547v2#page=2) | `infinitePi` is the product of equal half-masses at the two Booleans. The pushforward uses independent signs, summands $d\xi_{i+1}r^{i+1}/2$ and indices $i=0,1,\ldots$. [Law.lean](./BernoulliFrames/Law.lean) proves convergence, measurability and probability on the counterexample interval. |
| [Fourier convention and (2.1), p. 4](https://arxiv.org/pdf/2607.10547v2#page=4) | For every complex $L^2(\mu)$ class, the coefficient is the integral of $f(x)\overline{\exp(2\pi i t x)}$. The quantified frequencies form a countable **set** of reals. There are no weights or repetitions. Both finite real bounds $0<A\le B$ are fixed before $f$. The squared moduli must be summable, so the inequalities cannot use Lean's default sum for a divergent series. |

`generic_frames` proves the stronger positive result on a dense $G_\delta$ of full Lebesgue measure relative to $(0,1/3)$. Each member is transcendental. For each such $r$, **one set $S\subseteq\mathbb Z$ works for every $d>0$**. The frame is the image of $S$ under $k\mapsto k/d$. The separate orthogonality assertion excludes a triple of arbitrary real frequencies, not just frequencies in this image.

In the [root proof](./BernoulliFrames.lean), `counterexample` applies `good_between` to $(0,1/3)$ to prove that such an $r$ exists. It rules out every reciprocal of a natural number. Applying the conjectured necessity at this $r$ and $d=1$ would give the forbidden reciprocal with denominator $2k$. The proof does not use the known sufficient direction.

## Reproduce the build and signature tests

Run the following from `BernoulliFrames/` with `elan` and Python 3. The [toolchain](./lean-toolchain) selects Lean 4.36.0 (Linux x86-64, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The [manifest](./lake-manifest.json) pins 13 packages, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Matrix/KadisonSingerPartition.lean#L670). All 13 local revisions and origins matched, and the checkouts were clean.

```sh
export LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe mathlib/cache get Mathlib  # optional dependency cache
lake clean bernoulliFrames
lake build
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -o .lake/build/lib/lean/Interface.olean Interface.lean
lake env python3 -B scripts/check_interface.py
```

The project rebuilt with cached dependencies: 7,772 Lake jobs, no warnings. The public `.olean` files for all 23 sources, including the separately compiled interface, matched the first build byte for byte. The project contains 2,681 lines of Lean. It introduces no axioms or proof placeholders.

[check_interface.py](check_interface.py) first checks that the restricted search path cannot import the proof project. It elaborates both statements using only Lean, Mathlib and Mathlib's dependencies. Then a separate module imports the project and supplies each theorem directly at the corresponding type. No conversion lemma intervenes. The expected types come from the interface, so the comparison to the authors' text above is a distinct step.

Inspecting the compiled types with `Lean.Expr.getUsedConstants` found 118 constants in `exact_negation` and 136 in `generic_frames`. **None came from the project.** An inventory of the 23 modules after importing `Interface` found 447 declarations, including 143 private names. None was an axiom, unsafe or partial. `Lean.collectAxioms` found no dependency outside the three permitted axioms for any of them.

All 34 changed statements first elaborated successfully. The original proof terms then failed with type mismatches at exactly the 34 intended lines: 23 changes to `exact_negation`, 11 to `generic_frames`. These include changing the endpoint, the law, the start exponent, the bounds, the quantifiers on $S,d$ and the domain of the orthogonality test. This checks the signatures, not the truth of the alternatives.

## Axioms and replay

`Interface.lean` runs twelve `#print axioms` queries. The two top-level results printed:

```text
'exact_negation' depends on axioms: [propext, Classical.choice, Quot.sound]
'generic_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same list appeared for `not_fu_song_wang_5_1`, `counterexample`, `generic_counterexamples`, `ae_good`, `Good.weighted`, `Good.frame`, `Good.no_triple`, `Small.probability`, `Sampling.discretize` and `Matrix.kadisonSinger_iterated_partition`. The last is a proved finite-dimensional theorem. [Sampling.lean](./BernoulliFrames/Sampling.lean) derives the infinite selection of a set from finite tests. The proof does not assume a continuous-frame sampling theorem.

Run the following in the same directory and shell. The release supplies the export tools. Allow about 470 MB for the exported proof.

```sh
d="$PWD/.lake/replay"
mkdir -p "$d"
lake env leanexport Interface -- exact_negation generic_frames \
  BernoulliFrames.Small.probability > "$d/proof.ndjson"
cat > "$d/nanoda.json" <<EOF
{
  "export_file_path": "$d/proof.ndjson",
  "num_threads": 1,
  "stack_size_bytes": 134217728,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": ["exact_negation", "generic_frames"],
  "print_success_message": true
}
EOF
lake env leanchecker-paranoid --from-export "$d/proof.ndjson"
lake env nanoda_bin "$d/nanoda.json"
lake env lean4lean --import "$d/proof.ndjson"
```

| Checker | Result for the same export |
| --- | --- |
| Lean's kernel, starting from the export | `Lean default kernel accepts the solution` |
| Nanoda, other axioms disallowed | `Checked 63848 declarations with no errors` |
| Lean4Lean | `checked 61593 declarations` |

The checkers count dependencies differently. The export covers the three requested theorems and their dependencies. It includes all twelve audited results as theorems with proof terms, just the three standard axiom records and no unsafe or partial records. It was 469,258,742 bytes, SHA-256 `348ea1a03f655c670cf594eb8686a7ec295e11fda353b8d9f0a9380588f5e39f`.

**All 23 compiled modules passed individual replay against their imports.** The additional combined `leanchecker -v BernoulliFrames Interface` command and the `BernoulliFrames` prefix alone stopped with signal 11. This grouped mode launches several replays in one process. The following commands instead run one module per process, including a direct call to the same checker for the root so that its name is not treated as a prefix.

```sh
ulimit -s 65536
for file in BernoulliFrames/*.lean; do
  base=${file##*/}
  lake env leanchecker -v "BernoulliFrames.${base%.lean}" || exit 1
done
printf '%s\n' 'import LeanChecker' '#eval replayFromImports `BernoulliFrames' | lake env lean --stdin
lake env leanchecker -v Interface
```

## What remains outside the formal claim

The [paper](PAPER.pdf) gives a mathematical proof, with an infinite-product argument for Fourier zeros where Lean uses bit flips. The [source comparison](README.md#source-comparison-19-december-2026) explains the counting-measure corollary for Wang and Tang, Conjecture 5.11 at $N=2$. That corollary is not a separate Lean theorem. No step in the refutation of Fu–Song–Wang depends on it. The construction is noncomputable and leaves the exceptional ratios unclassified. The checks do not establish priority or replace independent human review.

Three pdfLaTeX runs in each of two output directories produced identical six-page PDFs without final warnings and with all 19 fonts embedded. PDF SHA-256: `8a65088b38739623f6fd6618b097f7fab0a720892798f9e7a41782e580da7989`.
