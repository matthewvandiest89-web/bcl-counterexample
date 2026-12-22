# A counterexample to a conjecture of Balogh, Clemen and Lidický

Lean 4 formalisation and numerical checks for the paper *A counterexample to a conjecture of Balogh, Clemen and Lidický on
unbalanced partitions of triangle-free graphs* by Matthew Leroy van Diest (ORCID 0009-0004-7741-2537).

**Result.** Conjecture 1.4 of J. Balogh, F. C. Clemen and B. Lidický, *10 problems for partitions of triangle-free graphs*
(European J. Combin. 121 (2024) 103841, [arXiv:2203.15764](https://arxiv.org/abs/2203.15764)), is false for every α with
(11 − √41)/8 < α < 3/5. The counterexamples are balanced blow-ups of the Clebsch graph. On n = 16m vertices, the minimum of
e(A) + e(Aᶜ) over the sets A of size k is exactly 3mk − 16m² for 8m ≤ k ≤ 10m. For n = 32r and |A| = 19r this is 50r²,
while the conjecture predicts 48r² (up to o(n²)).

**Paper and archive.** [doi:10.5281/zenodo.25522033](https://doi.org/10.5281/zenodo.25522033)

**Status.** The theorem is fully formalised in Lean 4. The paper has not yet been peer reviewed.

## Contents

- `lean/`: the formalisation, see [`lean/README.md`](lean/README.md).
- `checks/check_clebsch.py`: all 2^16 vertex sets of the Clebsch graph and the 19 + 13 case.
  Run `python3 checks/check_clebsch.py`.
- `checks/exhaustive_32.c`: all 3^16 class occupancies for 16 and 32 points, compared with the formula.
  Run `gcc -O3 -o checks/exhaustive_32 checks/exhaustive_32.c && ./checks/exhaustive_32`.
- `checks/weighted_search.c`: a heuristic search over unequal class sizes. It proves nothing and is only used for a remark.
  Compile with `gcc -O3 -o checks/weighted_search checks/weighted_search.c -lm`.

The checks are not part of the proof.

## Use of AI

The author initiated and directed the research and coordinated the work between AI systems. The research was conducted with
assistance from ChatGPT (OpenAI) and Claude (Anthropic). ChatGPT found the counterexample and the proof and wrote
`check_clebsch.py`. Claude checked the proof and wrote the Lean formalisation and the other two programs.

## Licence

Code (Lean, Python, C): [Apache License 2.0](LICENSE). The paper, archived on Zenodo, is under CC BY 4.0.
