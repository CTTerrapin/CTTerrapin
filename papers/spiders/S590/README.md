# A Lean 4 Formalization of the Smallest Counterexample to Wang and Wang’s e-Positivity Conjecture

**C. T. Terrapin · 30 December 2026 · Preprint, version 3**

[Read the paper (PDF)](Spider_1170.pdf) · [Main theorems](lean/Spider1170.lean) · [Replay the Lean proof](lean/) · [LaTeX source](Spider_1170.tex) · [Numerical checks](checks/)

## Prior work

David G. L. Wang, Watson Z. Y. Wang and K. Zhang established that $S(590,576,3)$ is the unique smallest counterexample to [Conjecture 5.1 of David G. L. Wang and Monica M. Y. Wang](https://doi.org/10.1016/j.dam.2022.10.012). See Theorem 1.2 and Corollary 1.3 on page 2 of [*Elementary positivity of three-legged spiders and the conjectures of Tom and Wang–Wang*](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf), posted on [16 December 2026](https://github.com/watsonzywang7/three-legged-spiders/commit/435c5d44750097a8cac2bebb8726e315a4df488b).

The contribution here is a Lean 4 formalization of those results for three-legged spiders with $a\ge b\ge c\ge3$. Each leg length counts edges. The order is $a+b+c+1$.

## What Lean verifies

The proof begins with proper vertex colourings. It constructs one family of nonnegative integer coefficients for the elementary expansion that works for every finite palette. A separate exclusion proof covers all 43,751,753 eligible triples of order at most 1,170.

| [Declaration](lean/Spider1170.lean) | Conclusion |
| --- | --- |
| `Spider1170.positive` | $S(590,576,3)$ is $e$-positive. |
| `Spider1170.classification` | The complete list through order 1,170 is $S(8,5,3)$, $S(14,9,5)$ and $S(590,576,3)$. |
| `Spider1170.counterexample` | The conjectured list of two spiders is incomplete. |
| `Spider1170.unique_minimum` | Every counterexample has at least 1,170 vertices. Equality forces the triple $(590,576,3)$. |

To replay the complete proof from this directory, run

```sh
cd lean
python3 replay.py --cache --jobs 2
```

Lean 4.19.0 checks 529 batches of inequalities and the separate minimum-order calculation. The finite evaluations use `native_decide`, which trusts the Lean compiler. The proof uses exact arithmetic and takes no program output from Wang, Wang and Zhang or from the C++ checks below as a premise. See [requirements, partial builds and the axiom audit](lean/) and Sections 2–4 of the paper.

## Version history

- [Version 1](https://github.com/CTTerrapin/CTTerrapin/blob/d7254ccc3591dd7b61bba31d4b47926a8e1dec7a/papers/spiders/S590/Spider_1170.pdf) presented the numerical argument following the [initial certificate](https://github.com/CTTerrapin/CTTerrapin/tree/9bea365bd9cdbd9379d3c00d0e46b2d961e8bb0a/papers/spiders/S590).
- [Version 2](https://github.com/CTTerrapin/CTTerrapin/tree/aa37aee061115d090eb0e9ceda82d878ac804056/papers/spiders/S590) added the Lean verification of positivity and the unique minimum.
- [Version 3](Spider_1170.pdf) corrects the omission of Wang, Wang and Zhang’s earlier work, retitles the paper and puts the formalization first. The theorem statements and proof code are unchanged.

Compile the paper with two runs of `pdflatex Spider_1170.tex` from this directory.

## Numerical certificate

The appendices give a separate numerical argument. Wang, Wang and Zhang also use labelled cuts, complementary cut weights and a concave bound after deleting a uniformly chosen label. See [Lemma 2.2, Section 9 and Lemma 10.1 of their manuscript](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf).

The [path and spider identities](https://arxiv.org/abs/2008.05038v4) reduce the sign question to cuts in an ordering of the parts of a partition. With no ones, the negative terms come from prefix sums of 577, 578 and 579. Reading the ordering backwards adds the reflected window 591 through 593 and doubles the expectation. The positive terms give an explicit threshold for this sum.

One way to bound these terms is to condition on a set of labels and remove its last member. The deleted label is uniform, so the mean weight left is known. A concave upper bound then controls the expected cost over every completion, even while many part sizes are unspecified. Further bounds separate odd and even parts. The calculation branches on multiplicities only where a bound is insufficient.

The [technical certificate](certificate.tex) compiles with two runs of `pdflatex certificate.tex`. Its sections cover the [identities and bounds](proof.tex), [one singleton](singleton.tex), [long partitions](long.tex) and [short partitions](short.tex).

| Partitions | Verification |
| --- | --- |
| At least three ones | The coefficient vanishes. |
| Two ones | Deletion of a labelled two proves nonnegativity. |
| Exactly one singleton | Integer bounds cover all 584 lengths. |
| No ones, one part | Only the full path contributes. |
| No ones, 293–585 parts | The first calculation closes 71,292 of 71,298 groups. |
| No ones or threes, 2–292 parts | The parity calculation closes 38,211 of 42,777 groups. |
| Remaining groups and short partitions with threes | The branch calculation finishes all 873 runs with zero unresolved cases. |

There is also a separate minimality check. Among 43,751,753 ordered triples $a\ge b\ge c\ge3$ of order at most 1,170, explicit negative coefficients eliminate every triple except these three. Full expansion checks the two smaller survivors. Thus this example has minimum order among counterexamples in the stated range.

## Reproduce the certificate

Use Python 3.10 or later, GCC with C++17, GMP development headers and an IEEE binary64 environment in round-to-nearest mode. Keep assertions enabled and avoid fast-math. From this directory run

```sh
cd checks
python3 verify.py 4
```

The argument is the number of concurrent workers. The run is CPU-intensive. The driver compiles in a temporary directory, computes both residual lists, derives all final ranges from those computed lists, and compares the results with the recorded outputs. A successful run ends with `All cases certified. Zero unresolved branches.`

* [single.cpp](checks/single.cpp) and [single.log](checks/single.log) cover one singleton.
* [length.cpp](checks/length.cpp) produces [long.txt](checks/long.txt). [length_report.tsv](checks/length_report.tsv) gives counts by length.
* [parity_bound.cpp](checks/parity_bound.cpp) produces [short.txt](checks/short.txt).
* [branch.cpp](checks/branch.cpp) gives [branches.txt](checks/branches.txt). Its ten columns are length, minimum and maximum twos, minimum and maximum threes, tests, profiles constructed, row positions, successful shortcuts and unresolved leaves.
* [certify.cpp](checks/certify.cpp) and [small.py](checks/small.py) give [census.txt](checks/census.txt). The four successive sieve stages test uniform sizes, one exceptional part, small mixed sizes, then a wider mixed range. Each discarded triple has a specific negative elementary coefficient.

For optional checks, run `python3 example.py`, `python3 audit_single.py` and `python3 audit_parity.py` in the same directory. The latter two compare against path expansions at smaller orders. For a second implementation of the census, install NumPy and run `python3 check_again.py`. See [second-results.txt](checks/second-results.txt).

## Status and credit

The numerical certificate uses integer bounds and controlled floating-point operations. The Lean proof establishes the conclusions separately. This preprint has not undergone independent peer review. C. T. Terrapin directed the project and selected the target. OpenAI’s ChatGPT and Codex developed the arguments, wrote and ran the programs, formalized the proofs and drafted and revised the exposition. Corrections and independent reproductions are welcome.
