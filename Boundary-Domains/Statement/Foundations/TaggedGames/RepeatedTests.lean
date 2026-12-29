import Statement.Foundations.TaggedGames.TaggedTest

/-! # Finite tracial mixtures and the data of the super-compression construction -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

/-- A finite tracial state written as its normalized matrix blocks. -/
def mixedPlay (G : Arena m n) (t : ℝ) : Prop :=
  ∃ (k : ℕ) (D : Fin k → ℕ) (M : ∀ i, Strategy m n (D i)) (w : Fin k → ℝ),
    (∀ i, 0 < D i) ∧ (∀ i, Measurement (M i)) ∧
    (∀ i x y, (∃ u v, G.bad x y u v = true) → ∀ a b, Commute (M i x a) (M i y b)) ∧
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * G.loss (M i) ≤ t

/-- At level i the base test concerns halting of the given program on (e,κ+i).
The game L i is the next super game. Its compression occupies the second
equal-tag branch. All the numerical hypotheses concern individual verifiers.
No error estimate for their combination is assumed. -/
def CodedStages (G : Arena m n) (f : ℕ × ℕ →. ℕ) (e : ℕ) : Prop :=
  ∃ (κ : ℕ) (L U V : Games),
    Nonempty (TaggedTest G (U.arena 0) (V.arena 0)) ∧
    (∀ i, Nonempty (TaggedTest (L.arena i) (U.arena (i+1)) (V.arena (i+1)))) ∧
    (∀ i, ((f (e,κ+i)).Dom) →
      ∀ δ : ℝ, 0 < δ → mixedPlay (U.arena i) δ) ∧
    (∀ i, (¬(f (e,κ+i)).Dom) →
      ∃ ε, 0 < ε ∧ (U.arena i).sound ε) ∧
    (∀ i d, 0 < d → ∀ M : Strategy (L.questions i) (L.answers i) d,
      Measurement M →
      (∀ x y, (∃ u v, (L.arena i).bad x y u v = true) → ∀ a b, Commute (M x a) (M y b)) →
      ∀ δ : ℝ, 0 < δ → mixedPlay (V.arena i) ((L.arena i).loss M / 2 + δ)) ∧
    ((∃ i, ∃ ε, 0 < ε ∧ (U.arena i).sound ε) → ∃ ε, 0 < ε ∧ G.sound ε)

end BoundaryDomains.Effective
