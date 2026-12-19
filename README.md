> **Preprint DOI:** [10.5281/zenodo.25418352](https://doi.org/10.5281/zenodo.25418352) · **PDF:** [PAPER.pdf](PAPER.pdf) · **Web page:** https://aliuyar.dev/math/bernoulli-fourier-frames/

# Fourier frames for non-spectral Bernoulli convolutions

**Fu–Song–Wang, Conjecture 5.1: false.** For almost every $0<r<1/3$ the fair two-digit Bernoulli convolution admits an unweighted Fourier frame, although $1/r$ is not an integer. There are no three pairwise orthogonal exponentials, even with arbitrary real frequencies.

[Paper](PAPER.pdf) · [TeX](PAPER.tex) · [Lean statements](./Interface.lean) · [Proof map](./README.md) · [Verification](VERIFICATION.md) · [Metadata](metadata.json)

The result holds on a dense $G_\delta$ of full measure in that interval, every member transcendental. For a fixed such $r$ one set $S\subset\mathbb Z$ works for the law of $\sum_{j\ge1}\omega_jr^j$ with independent fair bits. The symmetric law of $\sum_{j\ge1}d(2\omega_j-1)r^j/2$ has the frame $S/d$ for every $d>0$. The proof is an existence proof. It does not give a numerical list of frequencies or a classification of exceptional ratios.

## Why the block lengths matter

A positive trigonometric filter approximates the subtraction of the mean on a block of digits. It has many unwanted modes. For a typical ratio, each fixed finite list of modes separates from the wrong digit differences modulo one. We can therefore choose a narrow enough tent **after fixing the filter**. This cutoff need not have any uniform rate.

The resulting block contributes a lower estimate on the new prefix and an upper estimate extending arbitrarily far into the tail. We choose the **next** block long enough that the remaining tail costs only a summable error, uniformly for all test functions. Each prefix difference then contributes to at most two upper estimates. A discrete sampling argument extracts a set without multiplicities from the weighted sum.

## Source comparison, 19 December 2026

| Reference | Relation to the result |
| --- | --- |
| [Fu, Song and Wang, v2, pp. 2, 4, 14](https://arxiv.org/pdf/2607.10547v2#page=14) | Their equivalence includes $r=1/2$. We disprove only necessity. The converse follows from Dai's classification of exponential orthonormal bases. |
| [de Dios Pont, Liehr and Taylor](https://arxiv.org/abs/2607.08656), [Fu and Wang](https://arxiv.org/abs/2608.19676) | The odd-integer and odd-reciprocal-power obstructions concern algebraic ratios. In particular this work does not assert a frame for the middle-third Cantor measure. |
| [Wang and Tang, v1, §5.3 and Conjecture 5.11](https://arxiv.org/pdf/2611.09190v1#page=33) | Their undecided subcritical set includes the parameters used here. For $N=2$ their law has digits $0,1$. Counting measure on $S$ gives a frame measure by (1.1), contradicting the proposed necessity for $N=2$. This is a corollary in prose. The examples $2/5$ and $1/\sqrt6$ lie outside our interval. |
| [Wang, frame measure rigidity](https://arxiv.org/abs/2611.14002) | The almost-sure injectivity requirement holds here by strong separation. |
| Lai and Wang, *Non-spectral fractal measures with Fourier frames*, J. Fractal Geom. 4 (2017), 305–327 | Non-spectral measures with frames were known with varying scales. Here the ratio and the digit alphabet are both fixed. |
| [Freeman and Speegle, Theorem 1.3](https://arxiv.org/pdf/1611.06469v2) | Discretization gives a short route from the weighted estimate to a frame. The formal proof instead derives the discrete selection step from a finite matrix partition. |

The search distinguished frames from spectra, Bessel systems, varying-scale constructions and planar additive measures. It found no earlier resolution of the stated equivalence. This is not a claim of priority: unindexed, private or concurrent work may exist. The draft has not undergone independent human peer review.
