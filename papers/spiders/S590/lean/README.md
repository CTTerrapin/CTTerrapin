# A Lean 4 Formalization of the Smallest Counterexample to Wang and Wang’s e-Positivity Conjecture

**C. T. Terrapin · Lean 4.19.0**

[Paper](../Spider_1170.pdf) · [Main theorems](Spider1170.lean) · [Minimum-order proof](MinProof.lean) · [Proof reduction](NewSpider/Reduction.lean)

This project formalizes the classification and minimum-order result of David G. L. Wang, Watson Z. Y. Wang and K. Zhang in [*Elementary positivity of three-legged spiders and the conjectures of Tom and Wang–Wang*](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf) (16 December 2026, Theorem 1.2 and Corollary 1.3). The Lean proof checks its own finite inequalities.

Lean checked that $S(590,576,3)$ is $e$-positive and is the unique smallest counterexample to the two-spider list, among triples $a \ge b \ge c \ge 3$. The order is $a+b+c+1$. In particular, every other counterexample in this domain has at least 1,171 vertices.

The complete build passed all 529 range certificates and the separate minimum-order calculation. The proof uses Lean's native compiler for the finite checks. The source includes no compiled objects. The commands below reproduce the calculation.

## How to check the project

Use Lean and Lake from the pinned toolchain and a working C compiler. The Python driver requires Python 3.9 or later and only the standard library. Run the following command from the project directory.

```sh
python3 replay.py --cache --jobs 2
```

The full build is computationally expensive. Keep the `.lake` directory to resume. Repeat the command without `--cache` after the first download. The driver records a log for each batch under `.lake/replay`. Python coordinates Lake invocations. Lean checks the actual statements and joins the ranges.

For a shorter review, use `python3 replay.py --cache --group reduction`. This checks the analytic reduction and the minimum-order exclusion. It leaves three explicit finite hypotheses on `NewSpider.reduction`. A plain `lake build` also stops after the reduction, the domain checks and the illustrative examples. The other group choices are `singleton`, `short` and `long`. Only a complete run builds the final file.

## Statements

The definition in `Spider217/Polynomial.lean` requires a single family of natural coefficients, indexed by integer partitions, that works for every finite alphabet of colours. The graph is given by the proper-colouring sum in `Spider217`. Each leg length counts edges.

| Declaration | Meaning |
| --- | --- |
| `MinProof.exclusion` | The only possible positive triples up to order 1,170, with legs in descending order and shortest leg at least three, are (8,5,3), (14,9,5) and (590,576,3). |
| `MinProof.minimum` | Any positive example outside the two listed exceptions has order at least 1,170. Equality forces (590,576,3). |
| `NewSpider.reduction` | The three finite range conditions imply positivity of the graph. |
| `Spider1170.positive` | Positivity for (590,576,3). |
| `Spider1170.classification` | Both directions of the classification through order 1,170. |
| `Spider1170.counterexample` | Negation of the proposed list of Wang and Wang. |
| `Spider1170.unique_minimum` | Attainment, lower bound and uniqueness. |

The auxiliary theorems `Spider1170.order` and `Spider1170.outsideTom` give the vertex count and show that the graph also lies outside the list in Tom’s conjecture. [Margins](NewSpider/Margins.lean) verifies the three example ratios in Appendix E with kernel arithmetic. [Scope](MinProof/Scope.lean) counts the 43,751,753 triples and checks that an empty set of hints fails the exclusion test.

## Verification method

The paper also describes a separate numerical certificate. This formalization uses exact natural and rational arithmetic, with upward rounding of costs and downward rounding of admissible budgets. It gives a second implementation of the argument. It does not certify the C++ binaries or their floating-point operations.

1. `NewSpider/Bridge.lean` relates signed labelled cuts to the chromatic symmetric function. `Groups`, `T1` and `Spider217` supply the path and graph identities.
2. `TwoUnits`, `OneUnit` and the `Zero` modules treat at least two, exactly one and no singleton parts. `Interleave` counts the choices of labelled fixed and unknown parts separately.
3. `Telescope`, `Hull`, `DP`, `Parity`, `Full` and `Short` prove upper bounds from deletion and complementary prefixes. The grid proof cancels increments whose levels and positions make cancellation valid. `HalfLong` also uses a lower bound on the number of threes at each possible parity count.
4. `OneSearch` and `ZeroSearch` prove that multiplicity branches cover every valid input. A bit in `ShortExec/Skip.lean` only bypasses a possible shortcut. It cannot close a branch.
5. The 64 singleton batches cover nonunit lengths 1–584. The 267 short and 198 long batches cover lengths 2–292 and 293–585 for partitions without singletons. A separate lemma treats the no-singleton case of length one. Range identities prove contiguity of the intervals.
6. `MinProofExec.lean` generates the ordered triples. Each line of `MinProof/hints.txt` proposes two-size partitions to test at one order. Lean checks the sizes and coefficient inequalities and requires every survivor to belong to the stated list. `T1/Tiny.lean` verifies the two smaller examples by expansion.

## Trust and attribution

The finite evaluations use Lean's `native_decide` and therefore rely on the compiler through `Lean.ofReduceBool`. The expected ordinary logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The main file prints the dependencies of the four main declarations and rejects any additional axiom. All four reported the same list on the complete build.

```text
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

This project adapts the author's earlier spider formalization. Some of those modules load supporting tables from that project. The import closure includes the required files so a clean build can reproduce the earlier definitions. The 1,170-vertex calculation uses its own finite checks. C. T. Terrapin selected the target and directed the project. OpenAI’s ChatGPT and Codex developed the arguments used here, wrote and ran the programs, formalized the proofs and drafted and revised the manuscript.
