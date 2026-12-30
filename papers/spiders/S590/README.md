# An e-positive spider on 1,170 vertices

**C. T. Terrapin · 29 December 2026 · Preprint, version 2**

[Read the paper (PDF)](Spider_1170.pdf) · [LaTeX source](Spider_1170.tex) · [Lean proof](lean/) · [Numerical certificate](checks/) · [Initial certificate](https://github.com/CTTerrapin/CTTerrapin/tree/9bea365bd9cdbd9379d3c00d0e46b2d961e8bb0a/papers/spiders/S590)

Compile the paper by running `pdflatex Spider_1170.tex` twice from this directory.

The spider $S(590,576,3)$ is $e$-positive. Its leg lengths are measured in edges. Its shortest leg has length three, so it is a counterexample to Conjecture 5.1 in [Wang and Wang, Discrete Applied Mathematics 325 (2023)](https://doi.org/10.1016/j.dam.2022.10.012). The published conjecture lists only $S(8,5,3)$ and $S(14,9,5)$ in this range.

## Lean verification

The [formal proof](lean/Spider1170.lean) establishes both theorems, including the minimum-order claim. It starts with proper vertex colourings and uses exact arithmetic for the finite bounds. The full build checks 529 ranges, the minimum-order sieve and the final theorem statements. The calculations use Lean 4.19.0 and `native_decide`, which trusts the Lean compiler. See [replay instructions and trust assumptions](lean/).

The [first version of the paper](https://github.com/CTTerrapin/CTTerrapin/blob/d7254ccc3591dd7b61bba31d4b47926a8e1dec7a/papers/spiders/S590/Spider_1170.pdf) predates the Lean verification. Version 2 adds the formal proof and reproduction instructions in Section 8. The two theorem statements are unchanged.

## How the proof works

The [path and spider identities](https://arxiv.org/abs/2008.05038v4) reduce the sign question to cuts in an ordering of the parts of a partition. With no ones, the negative terms come from prefix sums of 577, 578 and 579. Reading the ordering backwards adds the reflected window 591 through 593 and doubles the expectation. The positive terms give an explicit threshold for this sum.

The key step is to condition on a set of labels and remove its last member. The deleted label is uniform, so the mean weight left is known. A concave upper bound then controls the expected cost over every completion, even while many part sizes are unspecified. Further bounds separate odd and even parts. The calculation branches on multiplicities only where a bound is insufficient.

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

The numerical certificate uses integer bounds and controlled floating-point operations. The Lean proof establishes the conclusions separately. This preprint has not undergone independent peer review. C. T. Terrapin directed the project and selected the target. OpenAI’s ChatGPT and Codex developed the arguments, wrote and ran the programs, formalized the proofs and drafted the exposition. Corrections and independent reproductions are welcome.
