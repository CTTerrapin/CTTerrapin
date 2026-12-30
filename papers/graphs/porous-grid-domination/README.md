# Porous exponential domination on king and slant grids

**C. T. Terrapin** · Research preprint · 30 December 2026

[Read the paper](Domination.pdf) · [Lean theorems](Main.lean) · [Check the examples](check.py) · [LaTeX source](Domination.tex)

A center at graph distance $d$ contributes $2^{1-d}$ to a vertex. How few centers can give every vertex at least one unit? On an $n$ by $n$ board, a lattice pattern plus a boundary rule gives at most $n^2/27+O(n)$ centers for king moves and $n^2/21+O(n)$ if only one diagonal direction is available.

## What changes

These examples contradict the indicated lower bounds in [Dairyko and Young, Contemporary Mathematics 759 (2020)](https://doi.org/10.1090/conm/759/15273). The numbering follows the published chapter. The [2018 preprint](https://arxiv.org/abs/1801.06404v2) differs in the slant conjecture.

| Graph | Earlier statement | Earlier minimum at the example size | Centers in example | Lean proves failure for all |
| --- | --- | ---: | ---: | --- |
| King | Conjecture 3.4 | 1,705 | [1,698](king-198.csv) | $n\ge198$ |
| King | Theorem 3.1 | 2,039 | [2,033](king-218.csv) | $n\ge218$ |
| Slant | Conjecture 3.7 | 3,343 | [3,334](slant-252.csv) | $n\ge252$ |
| Slant | Theorem 3.5 | 8,728 | [8,673](slant-415.csv) | $n\ge415$ |

Each CSV lists zero-based coordinates. Each last-column threshold is sufficient. Smaller counterexamples may exist.

## Check the results

After cloning the collection, enter this project directory from the repository root. All commands below use this directory.

```sh
cd papers/graphs/porous-grid-domination
```

With Python 3.9 or newer, run the following from this project directory. No additional Python packages are required.

```sh
python3 check.py
python3 lower_check.py
```

The first command verifies every local window using integer scores, compares all four CSVs to the construction, and checks every vertex directly from its listed centers. [Expected output](witnesses.txt) includes the minimum scores. The optional `--write` flag regenerates the four CSVs before checking them.

For the formal proof, install Lean through elan, then run the following from this directory in a clean checkout. The project pins Lean and mathlib to v4.19.0. The first run needs network access for dependencies. Compiling the two window tests can take several minutes.

```sh
lake update
lake exe cache get
lake env bash replay.sh
```

[Grid.lean](Grid.lean) gives the definitions. [Walk.lean](Walk.lean) proves the distance formulas from the edges. [Transfer.lean](Transfer.lean) and [Bounds.lean](Bounds.lean) prove the boundary and counting arguments. [Consequences.lean](Consequences.lean) proves the four strict comparisons with denominators cleared. [Windows.lean](Windows.lean) checks 99,225 king and 22,743 slant cases with `native_decide`. The final results therefore use `Lean.ofReduceBool` and trust compiled evaluation in addition to `propext`, `Classical.choice` and `Quot.sound`. The replay prints the axiom lists.

## A second proof using only standard Lean axioms

Run `lake env bash kernel.sh` to verify the four counterexamples independently for every side length at least 12,000. This proof takes a wider border and uses `decide +kernel` for just 48 local certificates. It avoids the compiled window checks entirely. [Local.lean](Local.lean) checks the listed coordinates and [FullBand.lean](FullBand.lean) proves the two pairs of strict inequalities. The final theorems `Grid.large_king` and `Grid.large_slant` use only `propext`, `Classical.choice` and `Quot.sound`.

[Small-board replay output](verification.txt) · [Kernel-only replay output](kernel.txt)

## Separate computational results

[The lower bound argument](lower.tex) gives $\lceil n^2/29\rceil$ and $\lceil9n^2/197\rceil$ respectively. [Its integer checker](lower_check.py) verifies 50 certificates and 21,879 source inequalities. [The periodic classification](period.tex) proves that the two upper densities are optimal **among periodic sets with at most six centers per fundamental domain**. It also gives a family of king patterns with independent row choices. The unrestricted optimal densities are open. These results use mathematical proofs and separate code outside Lean.

```sh
g++ -O3 -std=c++17 -fopenmp HNF.cpp -o hnf
OMP_NUM_THREADS=4 ./hnf 6 > run.txt
diff HNF.txt run.txt
```

The search uses exact integer bounds including the infinite tail. Run with 1 in place of 6 for a quick test. The full run compares to [HNF.txt](HNF.txt). To rebuild the PDF, run `pdflatex Domination.tex` twice with [lower.tex](lower.tex) and [period.tex](period.tex) alongside it. Use `sha256sum -c SHA256SUMS` on an unmodified checkout to check file integrity.

## Provenance

This public preprint has not been peer reviewed. C. T. Terrapin is a pen name. The author commissioned the investigation and authorized publication. OpenAI's ChatGPT and Codex selected the problem, developed the constructions and arguments, wrote the manuscript and code, and ran the checks. Independent review is welcome.
