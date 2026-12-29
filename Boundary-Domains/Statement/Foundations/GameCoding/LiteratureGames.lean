import Statement.Foundations.SourcePrograms.InterpreterInputs
import Statement.Foundations.TwoPlayers.TensorStrategies
import Statement.Foundations.TracialGames.TracialStrategies
import Statement.Foundations.TaggedGames.QuestionPrefixes

/-! # Independent finite-game inputs for the two reductions -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

open Matrix
open scoped Matrix

/-- Ji, Natarajan, Vidick, Wright and Yuen, v4, Theorem 12.6, with
Definitions 5.9–5.11 and 5.29. Only self-consistency of the two projective
families is used from the PCC witness. The non-halting bound is restricted
to projective measurements on equal finite local spaces. -/
def MIPHalting : Prop :=
  ∃ H : Games, ruleAlgorithm H ∧ sampledQuestions H ∧ ∀ c,
    (programHalts c 0 → ∃ d, ∃ M N : Strategy (H.questions c) (H.answers c) d,
      Measurement M ∧ Measurement N ∧ ∃ R : Square d, Bounds.energy R = 1 ∧
        selfConsistent M R ∧ selfConsistent N R ∧ tensorSuccess (H.arena c) M N R = 1) ∧
    (¬programHalts c 0 → ∀ d, ∀ M N : Strategy (H.questions c) (H.answers c) d,
      Measurement M → Measurement N →
        ∀ R : Square d, Bounds.energy R = 1 → tensorSuccess (H.arena c) M N R ≤ 1/2)

def plays (G : Arena m n) (t : ℝ) : Prop :=
  ∃ d, 0 < d ∧ ∃ M : Strategy m n d,
    Measurement M ∧ G.compatible M ∧ G.loss M ≤ t

/-- Once a question pair has a possible rejection, all the answers to
those two questions must commute during compression, including pairs of
weight zero (Mousavi, Nezhadi and Yuen, Definition 2.14). -/
def oracularPlay (G : Arena m n) (t : ℝ) : Prop :=
  ∃ d, 0 < d ∧ ∃ M : Strategy m n d, Measurement M ∧
    (∀ x y, (∃ u v, G.bad x y u v = true) → ∀ a b, Commute (M x a) (M y b)) ∧
    G.loss M ≤ t

/-- For each true input, retain the tail of the super-compressed games.
The base test and the compressed test each occupy one quarter. Each has
its own approximation allowance. Index zero denotes the specified game. -/
def tailStep (G : Arena m n) : Prop :=
  ∃ L : Games, ∀ t : ℝ, 0 < t → t ≤ 1 →
    oracularPlay G t → (∀ i, oracularPlay (L.arena i) t) → ∀ δ : ℝ, 0 < δ →
    oracularPlay G (δ/4 + (t/2+δ)/4) ∧
    ∀ i, oracularPlay (L.arena i) (δ/4 + (t/2+δ)/4)

/-- The verifier construction of Mousavi, Nezhadi and Yuen, v2.
The base games use Theorem 6.6 on bounded computation witnesses. The
decider is Pseudocode 6 beyond the timeout in Claim 6.3. For equal
tags Pseudocode 7 calls the corresponding branch checker. Completeness
for each compressed test is Theorem 6.1(2). Only items (4) and (5) of
Theorem 6.2 are used for the initial game. -/
def MNYCompression : Prop :=
  ∃ H : Games, ruleAlgorithm H ∧ (∀ c, uniformQuestions (H.arena c)) ∧ ∀ c,
    ∃ (κ : ℕ) (L U V : Games),
    Nonempty (PrefixTest (H.arena c) (U.arena 0) (V.arena 0)) ∧
    (∀ i, Nonempty (PrefixTest (L.arena i) (U.arena (i+1)) (V.arena (i+1)))) ∧
    (∀ i, haltingSentence c (κ+i) →
      ∀ δ : ℝ, 0 < δ → finiteScore (U.arena i) true (1-δ)) ∧
    (∀ i, ¬haltingSentence c (κ+i) → ¬fullSync (U.arena i)) ∧
    (∀ (i : ℕ) (s : ℝ), finiteScore (L.arena i) true s →
      finiteScore (V.arena i) true ((1+s)/2)) ∧
    ((∃ i, ¬fullSync (U.arena i)) → ¬fullSync (H.arena c)) ∧
    ¬finiteScore (H.arena c) false 1

end BoundaryDomains.Effective
