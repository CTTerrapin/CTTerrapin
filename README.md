# C. T. Terrapin

Preprints, research notes and computational work in graph theory, algebraic combinatorics, representation theory and number theory. The links below lead to papers and their supporting files.

## Grid graphs

[**Packing colorings of the diagonal grid below the conjectured bound**](https://github.com/CTTerrapin/diagonal-grid-packing/blob/main/Packing.pdf)

Counterexamples to Kittipassorn and Suriya’s Conjecture 5 at 18, 22, 24, 26 and every even radius at least 30. The construction saves one color for every 24 units of radius, up to rounding. [Lean theorems](https://github.com/CTTerrapin/diagonal-grid-packing/blob/main/Main.lean) · [Code and replay instructions](https://github.com/CTTerrapin/diagonal-grid-packing)

[**Porous exponential domination on king and slant grids**](https://github.com/CTTerrapin/CTTerrapin/blob/main/papers/graphs/porous-grid-domination/Domination.pdf)

Rectangular constructions with limiting densities 1/27 and 1/21. Four finite examples test the earlier bounds directly. [Lean theorems](https://github.com/CTTerrapin/CTTerrapin/blob/main/papers/graphs/porous-grid-domination/Main.lean) · [Coordinate lists and checks](https://github.com/CTTerrapin/CTTerrapin/tree/main/papers/graphs/porous-grid-domination)

## Featured Lean formalization

[**A Lean 4 Formalization of the Smallest Counterexample to Wang and Wang’s e-Positivity Conjecture**](papers/spiders/S590/Spider_1170.pdf)

[David G. L. Wang, Watson Z. Y. Wang and K. Zhang](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf) established that $S(590,576,3)$ is the unique smallest counterexample (Theorem 1.2 and Corollary 1.3). This preprint presents a Lean 4 verification of $e$-positivity and the classification through 1,170 vertices for spiders with three legs of length at least three.

[Formal theorems](papers/spiders/S590/lean/Spider1170.lean) · [Replay instructions and trust assumptions](papers/spiders/S590/lean/) · [Paper, sources and version history](papers/spiders/S590/)

## Project repositories

| Subject | Repositories |
| --- | --- |
| Grid graphs | [Packing colorings](https://github.com/CTTerrapin/diagonal-grid-packing) · [Porous exponential domination](https://github.com/CTTerrapin/CTTerrapin/tree/main/papers/graphs/porous-grid-domination) |
| Spiders | [1,170-vertex Lean proof](https://github.com/CTTerrapin/spider-1170-lean) · [Classification with shortest leg two](https://github.com/CTTerrapin/spider-classification-lean) · [Tom’s conjecture through 277 vertices](https://github.com/CTTerrapin/tom-spider-counterexamples) |
| Kostka–Foulkes coefficients | [Common recurrence](https://github.com/CTTerrapin/kostka-foulkes-recurrence) · [Monotonicity](https://github.com/CTTerrapin/kostka-foulkes-monotonicity) · [Equality cases](https://github.com/CTTerrapin/kostka-foulkes-equality) |
| Representation theory | [Verma module signatures](https://github.com/CTTerrapin/singular-verma-signatures) · [Bruhat matchings](https://github.com/CTTerrapin/bruhat-matchings) |
| Number theory | [Factorial separation in Lean](https://github.com/CTTerrapin/factorial-separation) · [Legendre symbol runs](https://github.com/CTTerrapin/factorial-legendre-runs) |
| Set systems | [Frequencies in union-closed families](https://github.com/CTTerrapin/union-closed-frequencies) |

## Reading guide

The papers and notes below are working research. Several use substantial AI assistance, including draft proofs, writing and code. The individual documents give their own credits and assumptions. This collection includes unsigned notes and makes no claim of peer review. Some working copies retain the draft labels used when they first circulated.

### Spiders and chromatic symmetric functions

[Wang, Wang and Zhang](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf) also established the classification of 6,053 spiders with shortest leg two and the unique smallest counterexample to Tom’s conjecture (Theorem 1.1 and Corollary 1.3).

- **[A classification of e-positive spiders with shortest leg two](papers/spiders/Spider_Classification_v3.pdf)** · 22 pages  
  Version 3. Includes the classification of 6,053 spiders and a bound on the shortest leg.
- **[Counterexamples to Tom’s conjecture on e-positive spiders](papers/spiders/Spider_Counterexamples.pdf)** · 10 pages  
  Earlier paper on the search through order 277.
- **[A 217-vertex counterexample to Tom’s list](papers/spiders/Spider217_Lean_Report.pdf)** · 1 page  
  One-page account of the Lean proof for S(193, 21, 2).
- **[A possible counterexample to Conjecture 2.16](papers/spiders/Spider_217_Review.pdf)** · 2 pages  
  Initial calculation for the 217-vertex example.

[All 6,053 triples (CSV)](supplements/Spider_Classification.csv) · [Version 3 manuscript, Lean source and checks (ZIP)](supplements/Spider_Classification_v3.zip)

### Kostka–Foulkes coefficients

- **[The minimal common recurrence for stretched Kostka–Foulkes coefficients](papers/kostka-foulkes/Kostka_ALCO.pdf)** · 16 pages  
  Includes the seven-letter construction.
- **[One witness for the seven-letter Kostka–Foulkes denominator](papers/kostka-foulkes/Seven_Letter_Witness.pdf)** · 3 pages  
  The construction as a standalone note.
- **[Monotonicity along a Kostka–Foulkes ray](papers/kostka-foulkes/Kostka_Ray_Audit.pdf)** · 6 pages  
  Two proofs using a filtration and a tableau injection.
- **[When is the coefficient bound sharp?](papers/kostka-foulkes/Kostka_Equality.pdf)** · 10 pages  
  Equality in the addition bound.
- **[Fifteen equality patterns in five letters](papers/kostka-foulkes/Five_Letter_Equality.pdf)** · 14 pages  
  A case study with restrictions on the initial coefficients.

[Reproducibility files for the recurrence paper (ZIP)](supplements/Kostka_checks.zip)

### Verma modules and signature characters

- **[A chamber-dependent correction to the Lariviere–Yee recurrence for signature characters of Verma modules](papers/signatures/Chamber_Sign_Review.pdf)** · 6 pages  
  Expanded manuscript proposing a correction in the compact case.
- **[A chamber sign in the signature character recurrence of Lariviere and Yee](papers/signatures/Chamber_Sign_v1.pdf)** · 4 pages  
  Version 1 of the preprint.
- **[The braid relation in type A₂](papers/signatures/Theorem_8_1_A2.pdf)** · 1 page  
  The two reduced expressions for the longest element give different values in the proposed test.
- **[Recovering a table from one row](papers/signatures/Signature_Recovery.pdf)** · 6 pages  
  Selected entries modulo three identify a table in this setting.

[Expanded paper, version 1 and verification material](https://github.com/CTTerrapin/singular-verma-signatures)

### Bruhat matchings and weak order

- **[Bruhat matchings for Lusztig’s q-weight multiplicities](papers/weyl-groups/Bruhat_Matchings.pdf)** · 8 pages  
  A proposed matching algorithm and a rule for squarefree differences.
- **[Trying to disprove Theorem 1](papers/weyl-groups/Bruhat_Counterexample_Search.pdf)** · 3 pages  
  Examples that rule out two stronger matching conditions.
- **[Separating hyperplanes and weak order](papers/weyl-groups/weak_order_intersection_proof.pdf)** · 2 pages  
  An unsigned note on intersection classes under meets and joins.
- **[Shifted signature characters and affine weak order](papers/weyl-groups/counterexample.pdf)** · 2 pages  
  An unsigned note on a counterexample in affine type A₂.

### Factorials and perfect powers

- **[Factorial separation from perfect powers in Lean 4](papers/factorials/Factorial_Separation_v2.pdf)** · 8 pages  
  Version 2. The formalization builds on earlier results and code credited in the paper.
- **[Brocard revisited](papers/factorials/Brocard_Revisited.pdf)** · 9 pages  
  Exploratory note on factorial gaps and Legendre symbols.
- **[Factorial separation from a signed height inequality](papers/factorials/Factorial_Separation.pdf)** · 4 pages  
  Earlier conditional argument.
- **[Factorial separation, verification and extensions](papers/factorials/Separation_Supplement.pdf)** · 4 pages  
  An alternative argument and conditional extensions.

[Formal proof and attribution](https://github.com/CTTerrapin/factorial-separation)

### Legendre symbols and runs of nonresidues

- **[Long runs of Legendre symbols of n! + 1 near a prime](papers/legendre-symbols/Factorial_Runs.pdf)** · 12 pages  
  Poisson approximation and the length of the longest negative run.
- **[Runs of quadratic nonresidues among shifted factorials near a prime](papers/legendre-symbols/Brocard_Runs.pdf)** · 14 pages  
  Broader working draft with separate questions about exclusions.
- **[One prime can rule out a whole block](papers/legendre-symbols/Brocard_Block_Proof.pdf)** · 3 pages  
  An early example of a prime excluding consecutive indices.

[Appendix computations for the run law (ZIP)](supplements/Computations.zip)

### Partitions and set systems

- **[Cubic partitions and the square of a prime](papers/partitions-and-sets/Cubic_Partitions_Pilot.pdf)** · 2 pages  
  Candidate proof for the primes 3, 5 and 7.
- **[Frequencies in union-closed families with a small member](papers/partitions-and-sets/Frankl_Union_Closed_Research_Note.pdf)** · 8 pages  
  Restricted cases and finite certificates. The general conjecture remains open in this note.

[Union-closed families, proof files and verifiers (ZIP)](supplements/Frankl_Proofs_and_Verifiers.zip)

## Earlier drafts

These copies show how the arguments developed. Later versions may change the assumptions, scope or proof.

- [Classification of e-positive spiders, early draft](papers/spiders/Spider_Classification.pdf) · 17 pages
- [Classification of e-positive spiders, version 2](papers/spiders/Spider_Classification_v2.pdf) · 21 pages
- [The minimal common recurrence, earlier 14-page manuscript](papers/kostka-foulkes/Terrapin_Kostka_Recurrences.pdf) · 14 pages
- [A recurrence for graded Kostka stretches, initial proof](papers/kostka-foulkes/Kostka_Recurrences.pdf) · 6 pages
- [A recurrence for graded Kostka stretches, revised proof](papers/kostka-foulkes/Kostka_Recurrences_v2.pdf) · 8 pages
- [Monotonicity along a Kostka–Foulkes ray, short proof](papers/kostka-foulkes/Kostka_Monotonicity.pdf) · 2 pages
- [A chamber sign in the signature character recurrence, early note](papers/signatures/Chamber_Sign_Research_Note.pdf) · 4 pages
- [A sign in Theorem 8.1, initial calculation](papers/signatures/Singular_Signatures.pdf) · 9 pages
- [A sign in Theorem 8.1, expanded note with a conditional Lean proof](papers/signatures/Singular_Signatures_Lean_Review.pdf) · 12 pages
- [The longest run of nonsquares among factorials plus one, original draft](papers/legendre-symbols/Theorem_B.pdf) · 12 pages
- [The longest run of nonsquares among factorials plus one, revised draft](papers/legendre-symbols/Theorem_B_Revised.pdf) · 14 pages
- [Poisson limits for runs of quadratic nonresidues, annotated draft](papers/legendre-symbols/Theorem_B_Annotated.pdf) · 15 pages

## Versions and attribution

The public reading copies and accompanying materials use C. T. Terrapin for project credits. Updates to credit lines, document metadata and links leave the mathematical content unchanged. Checksums for downloadable files refer to these copies. When citing a paper, use the authors and version printed in that PDF. A link to a specific GitHub commit identifies the exact copy. The [SHA-256 checksums](SHA256SUMS) cover all PDFs, the supplements and this guide.

The expanded chamber-sign paper and the Legendre-symbol manuscript omit contact or affiliation details in these reading copies. Their mathematical text and disclosures are unchanged.
