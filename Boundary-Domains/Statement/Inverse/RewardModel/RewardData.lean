import Statement.Inverse.Payment.GroupedQuestions
import Statement.Inverse.Programs.PositionData
import Statement.Inverse.Shared.SharedData
import Statement.Foundations.Coefficients.EntriesData

/-! # Three registers and the defects of a hard game in unnormalized ranks -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

def sensor (V : Square d) := defect (-V)

def answersAt (P Z V : Square d) (i : Fin n) :=
  probe P Z (sensor V) i.val

structure Registers (F : Coeff) (P Z V : Square d) : Prop where
  proj : IsProjection P
  move : Z ∈ unitary (Square d)
  read : V ∈ unitary (Square d)
  fieldP : Entries F P
  fieldZ : Entries F Z
  fieldV : Entries F V

structure Perfect (G : Game n q) (f : Fin n → Square d) : Prop where
  proj : ∀ i, IsProjection (f i)
  complete : ∀ j, ∑ i ∈ G.answers j, f i = 1
  within : ∀ a ∈ G.inner, f a.1*f a.2=0
  across : ∀ a ∈ G.cross, f a.1*f a.2=0

def Game.failed (G : Game n q) (P Z V : Square d) : ℕ :=
  let f := answersAt (n:=n) P Z V
  (∑ j ∈ (range n).erase 0, (P*Z^j*P).rank) +
  ((∑ i, (f i-f i*f i).rank) +
  (∑ j, (P-∑ i ∈ G.answers j, f i).rank) +
  (∑ a ∈ G.inner, (f a.1*f a.2).rank)) +
  (∑ a ∈ G.cross, (f a.1*f a.2).rank)

def Game.soundMatrix (G : Game n q) : Prop :=
  ∀ (d : ℕ) (P : Square d) (g : Fin n → Square d), IsStarProjection P → Partial G P g →
    (P.rank:ℝ)/2 ≤ (∑ j, ((P.rank:ℝ)-∑ i ∈ G.answers j, ((g i).rank:ℝ))) +
      ∑ a ∈ G.cross, (g a.1 * g a.2).trace.re

end BoundaryDomains.Payment
