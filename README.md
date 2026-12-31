# Bounded additive gain in binary good-box expansions

**Juan Camilo Osorio-Oviedo · December 2026 · Research manuscript**

[Article](paper/boxes.pdf) · [TeX](paper/boxes.tex) · [Formal statement](lean/BoxTomar.lean) · [Definition of a strip](lean/BoxStrip.lean)

The answer to [Tomar, Section 10, Question 5](https://hexagonmath.org/pdf/2612.04819v3#page=28) is **yes**. Fix the number $k$ of output coordinates. For every input half-length $m$ and every binary good-box expansion with output half-lengths $a_1 \le \cdots \le a_k$, the article proves

$$a_1\le m+C_k.$$

Moreover, for $k\ge 2$, if $a_1>m$, then $a_2\le 2m+D_k$. Both errors are bounded solely in terms of $k$. The written proof works even with repetitions in nonconsecutive layers and unequal layer sizes as long as each adjacent pair contains $2^k$ rows meeting the pair condition.

These results limit the gains from one family of lower-bound constructions for [Erdős–Graham problem 609](https://www.renyi.hu/~p_erdos/1975-23.pdf#page=12). **The growth order for the complete-graph problem remains open.**

## Context and scope

* [Zhu, §2](https://arxiv.org/pdf/2402.10025v3#page=3) introduced good boxes in this setting. His two outputs $m+1,2m$ attain the leading coefficients.
* [Davis](https://github.com/1337isnot1337/solved-conjectures/blob/3b89b5afbe4fcb9efadc402045f52a2634e04b31/research/erdos-609-short-odd-cycles/fixed-dimension.md) proved the square-root error for the first side and used parity prescriptions on runs of labels. [Tomar, Theorem 7.2](https://hexagonmath.org/pdf/2612.04819v3) obtained a constant error under a parity condition. [Seijo, Theorem 2](https://github.com/palmentropyc/erdos-609/blob/59d64df0a2f5138470524e5555a17e0c1e8aaae6/PROOF.md) gave a trade-off for the first two sides and the square-root error for the second. The argument in Section 6 uses his central-layer idea.
* We use moving cuts. Where all restrictions have constant answers, a single coordinate determines how the answer can change. Counting ordered rectangles of such changes bounds the gain, uniformly in the path length. With the first coordinate left free, two matches and a four-row comparison control the second side.
* Section 7 concerns a cycle of length $2m+1$ with one vertex retained and each other vertex replaced by a clique of order $2^{k-1}$, with complete joins on the cycle edges. The extremal shortest monochromatic odd cycle has length $2m+O_k(1)$. If every colour has odd girth greater than $2m+1$, two colours must have odd girth at most $4m+O_k(1)$. The two coefficients are sharp. At $m=1$ this graph is $K_{2^k+1}$ and the upper bound here is weaker than [Davis's quadratic estimate](https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/proof/).

## Formal scope

The 14 Lean modules prove the original uniform bounded-gain assertion for the first side, with $2^{k-1}$ rows per layer. Global injectivity is unnecessary. The conclusion of `GoodBox.bounded_gain` places the existential constant before $m$, the side vector and the entire map. Layers and labels are numbered from one. The finite sets of coordinates and copies are indexed from zero. The definition explicitly includes distinct copies within a single layer.

[BoxBase](lean/BoxBase.lean) through [BoxCount](lean/BoxCount.lean) prove the window, switch, persistence and counting lemmas. [BoxFront](lean/BoxFront.lean) through [BoxBound](lean/BoxBound.lean) prove the depth argument. [BoxStrip](lean/BoxStrip.lean), [BoxIndex](lean/BoxIndex.lean) and [BoxTomar](lean/BoxTomar.lean) put the original layers into this form and handle reflection.

The Lean proof uses the larger counting bound given after Lemma 5. The improved constants, unequal layer sizes, several inputs, second-side result and colouring results are written mathematics. They are not prerequisites for the Lean theorem.

## Reproduction

Python 3.10 or newer suffices for the finite checks. Only standard-library modules are needed.

```sh
python -B verify.py --finite-only
```

[examples.py](examples.py) verifies 100 explicit expansions or compositions, enumerates every four-point window in the squares of side 2, 4 and 6 (579 windows and 74,636 tests), checks the colour girths of 39 constructions by walks with parity states, and evaluates both counting recurrences up to index 40. The examples are not inputs to the proof.

For a fresh formal build use the actual binaries of Lean **4.33.1** and an existing Lake packages directory containing compiled Mathlib at [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies. One possible invocation is

```sh
python -B verify.py --bin /path/to/lean-4.33.1/bin --packages /path/to/project/.lake/packages --show
```

The verifier rebuilds all fourteen local modules from source in a temporary directory with `--trust=0`, audits named public declarations, checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, runs `leanchecker --fresh` on the concluding module and repeats the finite checks. Use a trusted local installation with matching dependency builds. No network install is performed. File digests are in `SHA256SUMS`. The PDF builds with pdfLaTeX and standard TeX Live packages, including newtx and microtype. Run pdfLaTeX twice from `paper/` for cross-references.

## Attribution and limits

Juan Camilo Osorio-Oviedo set the research objective and publication conditions. OpenAI Codex developed the arguments, wrote the manuscript, and implemented the checks and Lean proofs with assistance from other OpenAI agents. Separate AI reviewers examined the source statements, attempted to falsify the arguments and examined computations. The main proof uses the standard Lean axioms only. No independent human mathematical review is claimed. This repository contains original files from this project. The cited papers and external libraries remain with their respective authors and distributors.
