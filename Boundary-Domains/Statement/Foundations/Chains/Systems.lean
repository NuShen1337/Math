import Statement.Foundations.Alternation.Transcript
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Increasing local systems and the number of output changes -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*}

abbrev System (ι : Type*) := ι → Word ι → Bool

def Local (R : Signs ι) (f : System ι) : Prop :=
  ∀ j x y, History R x y j → f j x = true → f j y = true

def Reads (f : System ι) (x : Word ι) : Prop := ∀ j, f j x = x j

/-- The list records the intermediate systems. The bottom and top systems
are fixed, and bound each intermediate value pointwise. -/
def Realizable (R : Signs ι) (l : List (Word ι)) : Prop :=
  ∃ f : Fin l.length → System ι, Monotone f ∧
    ∀ i, Local R (f i) ∧ Reads (f i) (l.get i)

def upward (R : Signs ι) (l : List (Word ι)) (i : Fin l.length) : System ι :=
  fun j x => decide (∃ k ≤ i, l.get k j = true ∧ History R (l.get k) x j)

def delta (g : Word ι → Bool) : ℕ :=
  if g (fun _ => false) = g (fun _ => true) then 0 else 1

def changes (g : Word ι → Bool) : Bool → List (Word ι) → ℕ
  | _, [] => 0
  | b, x :: l => (if g x = b then 0 else 1) + changes g (g x) l

def Alternates (g : Word ι → Bool) (e a : Bool) (l : List (Word ι)) : Prop :=
  l.foldr (fun x tail b => g x ≠ b ∧ tail (g x)) (fun b => b = e) a

def counts (R : Signs ι) (g : Word ι → Bool) : Set ℕ :=
  {k | ∃ l, Realizable R l ∧ changes g (g (fun _ => false)) (l ++ [fun _ => true]) = k}

def alternation (R : Signs ι) (g : Word ι → Bool) : ℕ := sSup (counts R g)

def unpack [LinearOrder ι] {R : Signs ι} {g : Word ι → Bool} (L : List (Flip R g)) :=
  L.flatMap fun B => [B.val.1,B.val.2]

end BoundaryDomains.Flips
