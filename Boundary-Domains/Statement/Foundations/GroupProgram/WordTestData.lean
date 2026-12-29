import Statement.Foundations.GroupProgram.KeyData

/-! # Right-to-left multiplication with disjoint intermediate products -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

abbrev Text := List (Symbol Order)

def atLetter (w : Text) (k : ℕ) := w[k]?.getD ((0,1),false)

def tailValue (T U V : Table d) (w : Text) (k : ℕ) : Sq d :=
  ((w.drop k).map fun s => (evaluate (readRoots T U V) s).val).prod

def partialName (n : ℕ) (w : Text) (i : Fin b) (k : ℕ) : Atom (Register b n) :=
  if k = 0 then power b n 0
  else if h : k - 1 < n then .var (.inr (.inr (i,⟨k-1,h⟩)))
  else nameRoot b n (atLetter w k)

def wordTest (n : ℕ) (w : Text) (i : Fin b) (k : Fin (n+1)) : Gate (Register b n) :=
  .record (partialName n w i k.val) (nameRoot b n (atLetter w k.val))
    (partialName n w i (k.val+1))

def prodTest (b n : ℕ) (i : Fin 3) (g h : K) : Gate (Register b n) :=
  .record (item b n i (g*h)) (item b n i g) (item b n i h)

def powerTest (b n : ℕ) (i : Fin 3) : Gate (Register b n) :=
  .record (power b n i.succ) (power b n i.castSucc) (power b n 0)

end BoundaryDomains.RootTable
