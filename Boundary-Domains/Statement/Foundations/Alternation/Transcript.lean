import Statement.Foundations.Experiments.Model
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Sum.Order

/-! # Signed comparison, legal flip blocks and their conflict graph -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} [LinearOrder ι]

structure Signs (ι : Type*) where
  pos : ι → ι → Prop
  neg : ι → ι → Prop

def Acyclic (R : Signs ι) : Prop := ∀ i j, R.pos i j ∨ R.neg i j → i < j

abbrev Word (ι : Type*) := ι → Bool

def History (R : Signs ι) (x y : Word ι) (j : ι) : Prop :=
  (∀ i, R.pos i j → x i ≤ y i) ∧ ∀ i, R.neg i j → y i ≤ x i

def Compatible (R : Signs ι) (x y : Word ι) : Prop :=
  ∀ j, x j = true → History R x y j → y j = true

def Legal (R : Signs ι) (g : Word ι → Bool) (B : Word ι × Word ι) : Prop :=
  toLex B.1 < toLex B.2 ∧ Compatible R B.1 B.2 ∧
    g B.1 ≠ g (fun _ => false) ∧ g B.2 = g (fun _ => false)

abbrev Flip (R : Signs ι) (g : Word ι → Bool) := {B // Legal R g B}

def Before {R : Signs ι} {g : Word ι → Bool} (B C : Flip R g) : Prop :=
  toLex B.val.2 < toLex C.val.1 ∧ Compatible R B.val.1 C.val.1 ∧
    Compatible R B.val.1 C.val.2 ∧ Compatible R B.val.2 C.val.1 ∧ Compatible R B.val.2 C.val.2

def conflict (R : Signs ι) (g : Word ι → Bool) : SimpleGraph (Flip R g) where
  Adj B C := B ≠ C ∧ ¬ Before B C ∧ ¬ Before C B
  symm := by constructor; rintro B C ⟨h,p,q⟩; exact ⟨h.symm,q,p⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end BoundaryDomains.Flips
