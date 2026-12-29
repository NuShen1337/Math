import Statement.Inverse.CounterCode.Commands
import Mathlib.Computability.PartrecCode

/-! # Register specifications for vector-valued primitive recursion -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector

abbrev Args (n : ℕ) := List.Vector ℕ n

def Loaded (a : Fin n → ℕ) (s : File) (v : Args n) : Prop :=
  ∀ i, s (a i)=v.get i

def Below (a : Fin n → ℕ) (r : ℕ) : Prop := ∀ i, a i < r

def ComputesAt (p : Cmd) (a : Fin n → ℕ) (r : ℕ) (f : Args n → ℕ) : Prop :=
  ∀ s v, Loaded a s v → ∃ t, Does p s t ∧ Keeps r s t ∧ t r=f v

def Implements (f : Args n → ℕ) : Prop :=
  ∀ r (a : Fin n → ℕ), Below a r → ∃ p, ComputesAt p a r f

def inputs (r : ℕ) (i : Fin n) := r+1+i.val

def recursiveInputs (r : ℕ) (a : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (r+2) (Fin.cases r a)

def recursion (f : Args n → ℕ) (g : Args (n+2) → ℕ) (v : Args n) : ℕ → ℕ
  | 0 => f v
  | j+1 => g (j ::ᵥ recursion f g v j ::ᵥ v)

def updateValue (r : ℕ) (p : Cmd) := Cmd.seq p
  (.seq (returnTo (r+3) r) (.seq (bump (r+2)) (lower (r+1))))

def iterateValue (r i : ℕ) (p q : Cmd) := Cmd.seq p
  (.seq (duplicate i (r+1) (r+2)) (.seq (clear (r+2)) (.loop (r+1) (updateValue r q))))

end BoundaryDomains.Counter
