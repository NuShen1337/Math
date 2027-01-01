import Statement
import Theoretical
import Paper

/-! # One Missing Dimension

On 24 December 2026 I answered the two questions on page 28 of
Mančinska and Roberson's Quantum Homomorphisms (arXiv:1212.1724).
Must some finite representation attain the infimum defining projective
rank? Is projective rank always rational? A graph with irrational
projective rank settles both questions, since a finite representation
always gives a ratio of integers.

It took me only half an hour to solve a series of problems and extend the
results, so I was in no hurry to formalize the work at the time. It isn't
cheap to formalize the proofs and write a full paper.

When I finished the Lean proof, I learned that David Ganz had already
answered both questions in a preprint. I nearly deleted my draft. I kept
it because my Boundary Domains (BD) argument gave me the first dimension
in which a packing reaches a given total rank. I used that calculation to
answer the question he left open in Section 16.

I can work efficiently with AI on mathematical research and save a lot of
tokens that way. But writing proofs in Lean takes far more tokens than you
might think, and I don't have enough money to formalize all my results.

I won't say I've solved a problem or put out a paper on it until I've
formalized the whole proof and the formalization covers every mathematical
expression in the paper. I hold every result I publish to the same
standard as the work in this repository. This doesn't mean that other
mathematicians are any less rigorous for publishing papers without
formalizing their proofs. I just need to hold myself to a strict standard
of mathematical rigor.

I have to choose which results are worth the cost of formalization, so
even though I've obtained quite a few results, I can't formalize them all
right away. I think I've solved some bigger problems, but I know from my
work on BD what an enormous job it would be to put those proofs into Lean.

I'm very sorry. I'm short of both money and time. I've spent less than $60
in total on mathematical research. I also have to spend a lot of time and
money on computer engineering, so I can barely spare the time or energy to
formalize my proofs.

The files in Audit compare the statements, inspect dependencies and
replay the proofs.

See `Fifteen.specified_graph` for the original counterexample and
`Fifteen.specified_twist` for rational nonattainment. The effect on
Turing degree is unconditional. `PackingToRank.halting_rank` states
the two external hypotheses used in Boundary Domains II, Theorem 28.1.
`TreeRank.section16` and `TreeRank.same_ranks` answer the later question.
-/
