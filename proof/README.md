# The split-plane problem is NP-hard, already for two nets

[split-two-nets.pdf](split-two-nets.pdf) is a ten-page note. It shows that the
[split-plane problem](../docs/split-plane-problem.md) is NP-hard with only two
nets, for every fixed ratio of gap to width from 0 to 1, and that the largest
possible width cannot be approximated within any factor below √2 unless
P = NP.

The proof is a reduction from Grid Graph Connected Partition Completion
(Demaine, Lynch, Rudoy, Uno, "Yin-Yang Puzzles are NP-complete", CCCG 2021,
[arXiv:2106.15585](https://arxiv.org/abs/2106.15585)). The board is a grid of
streets, one net wide, between square holes. It has a split exactly when the
colouring of the grid graph can be completed so that both colours are
connected. The squares can be replaced by round obstacles, so the same holds
on a board without holes.

| Path | Content |
|---|---|
| `split-two-nets.pdf` | The note. |
| `note/` | Its LaTeX source, the figure and the script that draws it. Build with `lualatex split-two-nets.tex`, twice. |
| `lean/` | A Lean 4 proof of the equivalence "the board has a split if and only if the colouring can be completed" (18 files, about 9400 lines, on top of Mathlib). [lean/README.md](lean/README.md) says what is proved, what is not, and how to check it. |

Citable copy of the note and these files: [doi:10.5281/zenodo.25015271](https://doi.org/10.5281/zenodo.25015271).

Status: not peer-reviewed. The argument was worked out with Claude, an AI
assistant. Lean checks the equivalence; it does not check the cited theorem,
nor that the formal definitions say what the problem statement says. The note
lists both.

The hard boards are artificial: many pads and many holes or obstacles that
leave no room except the streets. Nothing here changes what the tool does on
real boards.
