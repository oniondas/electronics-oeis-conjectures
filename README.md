# Electronics-flavoured OEIS conjectures: written proofs

Shounak Das, Department of Electronics & Telecommunication Engineering, IIEST Shibpur, India.

This repository collects proofs of conjectures stated in the OEIS about counters, registers, cellular automata, codes, lattice walks and resistor lattices. Each result here comes with a complete human-readable proof. A result is included only if, as of 28 November 2026, we found no earlier public written proof of it. Where someone had already posted a formal (Lean) proof without a written argument, the table says so and links to it. Our proofs were found independently, and we do not claim to be first in those cases.

## Contents

- `proofs/digital-logic-and-codes.md`: counters, registers over F2, cellular automata, Huffman, Levenshtein and Hamming codes, and one correction.
- `proofs/lattice-and-resistors.md`: self-avoiding walks in a strip, rectangles, the triangular resistor lattice and Lights Out on the king graph.
- `lean/`: Lean 4 + Mathlib formalizations (no `sorry`; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `scripts/`: Python checks of each statement against its OEIS definition and data.

## Results

| OEIS | Conjecture (author) | Written proof | Lean | Earlier public work |
|---|---|---|---|---|
| [A215020](https://oeis.org/A215020), [A182105](https://oeis.org/A182105) | Skew-binary counter, leftmost changed digit (Arndt) | digital-logic-and-codes.md | `SkewBinary.lean` | None found |
| [A339451](https://oeis.org/A339451) | Gray-code-like counter (Wechsler) | digital-logic-and-codes.md | `A339451.lean` | None found |
| [A045412](https://oeis.org/A045412) | A045412 lists the indices where A182105 > 1 (Quines) | digital-logic-and-codes.md | `A045412.lean` | None found |
| [A050602](https://oeis.org/A050602) | Add-without-carry loop equals longest carry chain (Sloane) | digital-logic-and-codes.md | | None found |
| [A359509](https://oeis.org/A359509) (with [A359507](https://oeis.org/A359507), [A359508](https://oeis.org/A359508)) | Number of zero-XOR subsets is 2^A000295(A359508(n)) | digital-logic-and-codes.md | `A359509.lean` (key lemmas) | A359507 and A359508: Lean proofs in [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/main/proofs) (28 Nov 2026). A359509: none found |
| [A337442](https://oeis.org/A337442) | LFSR cycle counts are even | digital-logic-and-codes.md | | None found |
| [A337742](https://oeis.org/A337742) | XOR-and-rotate register period divisible by 3 and n | digital-logic-and-codes.md | | The separate claim a(2n)=2a(n) has a Lean proof in [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a337742.lean) |
| [A267804](https://oeis.org/A267804) | Rule 214 recurrence and g.f. (Barker) | digital-logic-and-codes.md | `ECAGroup1.lean` | Lean proof, [OMA PR #37855](https://github.com/lefttosolve2/open-math-agents/pull/37855) (28 Nov 2026) |
| [A267211](https://oeis.org/A267211) | Rule 109 recurrence and g.f. (Barker) | digital-logic-and-codes.md | `ECAGroup1.lean` | Lean proof, [OMA PR #37936](https://github.com/lefttosolve2/open-math-agents/pull/37936) (28 Nov 2026) |
| [A126235](https://oeis.org/A126235) | Minimum Huffman codeword length (Hickerson) | digital-logic-and-codes.md | `A126235.lean` | Formal statement only, [OMA PR #2311](https://github.com/lefttosolve2/open-math-agents/pull/2311) |
| [A126269](https://oeis.org/A126269) | Huffman: n where symbol n is shorter than symbol n−1 (closed form, g.f.) | digital-logic-and-codes.md | | None found |
| [A248336](https://oeis.org/A248336) | Least number at Levenshtein distance n from its reversal | digital-logic-and-codes.md | | None found |
| [A182336](https://oeis.org/A182336) | Next number at Hamming distance 4 is at most 9n/8+1 for n > 96 (Greathouse) | digital-logic-and-codes.md | `A182336.lean` | Lean proof, [OMA PR #37381](https://github.com/lefttosolve2/open-math-agents/pull/37381) (28 Nov 2026) |
| [A381457](https://oeis.org/A381457) | Generalized bitonic sorter: false as coded, corrected version proved | digital-logic-and-codes.md | | None found |
| [A022444](https://oeis.org/A022444), [A022445](https://oeis.org/A022445) | G.f.s for closed walks in the strip {0,1,2}×Z (Stephan) | lattice-and-resistors.md | | Lean proofs: A022445 in [OMA PR #36615](https://github.com/lefttosolve2/open-math-agents/pull/36615), A022444 in [OMA PR #39559](https://github.com/lefttosolve2/open-math-agents/pull/39559) (both 28 Nov 2026) |
| [A121782](https://oeis.org/A121782) | Summed squared radius of gyration of rectangles (Noe, Barker) | lattice-and-resistors.md | | None found |
| [A355585](https://oeis.org/A355585) | Triangular resistor lattice, rational part of R(n,0) (Pfoertner; Mathar, Conj. 1) | lattice-and-resistors.md | | None found |
| [A254460](https://oeis.org/A254460) | Lights Out on the king graph: predecessor count of the all-ones state | lattice-and-resistors.md | | None found |

## Related repositories

- [oniondas/fibonacci-resistor-rings](https://github.com/oniondas/fibonacci-resistor-rings): A401899, the Fibonacci conductance ring, a(4F(k)) = 3F(k), generalized to any two conductances.
- [oniondas/oeis-counting-conjectures](https://github.com/oniondas/oeis-counting-conjectures): the sums-of-cubes characterization (A254073, A276919 and its converse), the corrected A227784, A367175, A277548 and A334386.

## Not included

These were left out because a public written proof already exists, or the result is classical:
A266660 (the Rule 47 row structure is proved in D. Blair's preprint on A266662), A267610 (Hwang–Janson–Tsai, arXiv:2210.10968), A212797 (follows at once from Kreweras' formula a(n) = 2n·A001108(n)), A185378, A087726, A087412, A216971 and A224902.

## Building the Lean files

```
cd lean
lake exe cache get
lake build
```

Lean toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.

## Running the checks

```
pip install sympy
python3 scripts/verify.py
python3 scripts/a022444_a022445.py
python3 scripts/a121782.py
```
