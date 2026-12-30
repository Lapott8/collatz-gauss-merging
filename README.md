# Merging of nearby orbits for a Collatz-type map on the Gaussian integers

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25800567-blue)](https://doi.org/10.5281/zenodo.25800567)

Paper, Lean 4 proofs and Python scripts by Giovanni Piva. The dated versions are deposited on Zenodo: https://doi.org/10.5281/zenodo.25800567. This link always leads to the latest one.

## The result in short

Let π = 1+i. On the Gaussian integers, let T(z) = z/π if π divides z, and T(z) = 3z + u(z) otherwise, where u(z) is the unit congruent to z modulo π³. Take two starting points z and z+d, with d ≠ 0 fixed. The question is when their orbits reach the same point after the same number of steps and of divisions.

Let 1 − f_k(d) be the proportion of residue classes modulo π^k in which this is not decided by the first k digits of z.

| Statement | Status |
|---|---|
| f_k(d) → 1 for every d ≠ 0 | checked by Lean |
| 1/(2√m) ≤ 1 − f_k(d) ≤ C_d/√k, with m = ⌊(k+2)/3⌋ | checked by Lean |
| the lim inf of (1 − f_k(d))√k is at least 1.38, and at least 2.30 for d = 1 | checked by Lean |
| (1 − f_k(d))√k converges, to about 4.29 for d = 1 | conjecture, with numerical evidence |

The paper contains further results proved by hand. Those proofs have not been refereed or formalized. Table 1 of the paper gives the status of every result.

## Contents

- `paper/`: the paper (PDF and LaTeX source). On Zenodo these two files are next to the archive, not inside it.
- `lean/`: eight Lean 4 files.
- `scripts/`: the Python scripts of the numerical experiments.

## Checking the proofs

The files are written for Lean 4.33.0 and use no library (no Mathlib). Each file stands alone. With [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lean proposition14.lean

Lean prints linter warnings about unused variables and no errors. The files contain no `sorry`. For the theorems named in Table 6 of the paper, `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound` and nothing else.

| file | lines | main content | SHA-256 (first 16 hex digits) |
|---|---|---|---|
| theorem7.lean | 951 | Theorem 4.8 | abc6226324127c70 |
| clock.lean | 625 | a step towards Theorem 5.1 | 4933becd969d3fde |
| theorem10.lean | 3128 | Theorem 5.1 | a333aabda9181835 |
| theorem11.lean | 3626 | Theorem 6.1 | 5e2d1b02282cd17a |
| theorem12.lean | 4630 | Theorem 6.2 | 11d1d993606b5767 |
| proposition14.lean | 6412 | Proposition 6.3 | b5f4d23916930820 |
| waiting_lemma.lean | 847 | Lemma 7.7, algebraic part | 5223428388fafb10 |
| fair_coin.lean | 3536 | Lemma 7.7, complete | 1dba2ccdcd75d13d |

Each file from theorem10.lean to proposition14.lean repeats the material of the ones before it,
so proposition14.lean and fair_coin.lean together contain every formal result of the paper.
Checking proposition14.lean takes a few minutes.

The numbers in the names of files and theorems (theorem10, prop14_a) are those of the working notes.
The table above gives the corresponding numbers in the paper. Section 10 of the paper reproduces the
definitions and the main statements and says what each one means.

## Scripts

`cycles_check.py` is a short self-contained script. It recomputes the data of Section 9:

    python3 cycles_check.py 120     # 29,040 odd starting points, 12 cycles
    python3 cycles_check.py 500     # 501,000 odd starting points, the shares quoted in the paper

The other files are the cells of the numerical experiments, exported by the tool that ran them.
They are a record, not a packaged pipeline. Their comments and printed messages were translated from
Italian after the runs; the translation did not touch the rest of the code, and many variable names
are still Italian. Some cells read intermediate files written by earlier cells, and some save figures.
We have not checked that every measured value of the paper can be regenerated from them alone.
In two files a machine-specific default folder was replaced by ".".

Main topic of each file (not a complete index):

- collatz_gauss_map.py, collatz_gauss_merging.py: the map and the first merging experiments.
- collatz_gauss_checks.py: counts of merged classes, the level walk, the bound on the gap.
- collatz_gauss_constant.py: simulator that draws digits when needed; the mean number of
  level-zero active times and the constant.
- collatz_gauss_factor8.py, collatz_gauss_coin.py: parity of the gap by level and the
  spacing of active times.
- collatz_gauss_destination.py: final cycles and arrival times.
- collatz_gauss_rule_w.py, collatz_gauss_multiplier_threshold.py: variants of the map.
- collatz_gauss_tao.py, collatz_gauss_tao_fourier.py: Fourier measurements.
- collatz_gauss_decomposition.py: the identity for the gap and the independence test.
- collatz_gauss_unit_sequences.py: unit sequences compatible with the step types of both orbits.
- collatz_classical_merging.py, collatz_classical_synchrony.py: the same questions for the classical 3x+1 map.

## Versions

Version 1 of the Zenodo deposit (30 December 2026) contains the same Lean files and scripts with Italian
names and comments. Version 2 has English names and comments. Lean has checked the renamed files again.
The mathematical content of the paper is the same in both versions.

## Use of AI tools

The questions are the author's. The specific rule, the statements, the hand proofs, the experiments, the Lean formalization and the text were produced by Claude, an AI model made by Anthropic, in sessions directed by the author. See Section 12 of the paper.

## How to cite

Piva, G. (2026). *Merging of nearby orbits for a Collatz-type map on the Gaussian integers*. Zenodo. https://doi.org/10.5281/zenodo.25800567

## License

[CC BY 4.0](LICENSE), for the paper and the code.
