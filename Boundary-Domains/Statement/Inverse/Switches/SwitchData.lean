import Statement.Inverse.Shared.SharedData

/-! # A common gating variable for arithmetic and limiting tests -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {W K : Type}

def quarticTest (e : Expr V) : Expr V :=
  .add (difference (difference (difference (power e 4) (power e 3)) (power e 2)) e)
    (.const 1)

abbrev Switched (V W : Type) := V ⊕ Option W

def gate : Expr (Switched V W) := defectExpr (.var (.inr none))

def guarded (f : Expr V) : Expr (Switched V W) :=
  .mul (rename Sum.inl f) (difference (.const 1) gate)

def switched (g : Expr W) : Expr (Switched V W) :=
  .mul (rename (fun i => Sum.inr (some i)) g) gate

def arithmetic (L : J → Expr V) : J ⊕ J → Expr (Switched V Unit) :=
  Sum.elim (fun j => guarded (L j)) (fun _ => switched (quarticTest (.var ())))

def switchTuple (X : Table V d) (U : Square d) (T : Table W d) : Table (Switched V W) d :=
  Sum.elim X (Option.elim · U T)

def auxiliary (X : Table (Switched V W) d) : Table W d := fun i => X (.inr (some i))

def chargeCross (i : W) : Expr (Switched V W) :=
  difference (.mul gate (.var (.inr (some i)))) (.mul (.var (.inr (some i))) gate)

abbrev CutRow [DecidableEq W] (G : K → Expr W) :=
  K ⊕ (Σ j : K, Σ i : W, Fin (occurrence i (G j)))

def cutList [DecidableEq W] (G : K → Expr W) : CutRow G → Expr (Switched V W)
  | .inl j => switched (G j)
  | .inr ⟨_,i,_⟩ => chargeCross i

def limitGate [DecidableEq W] (L : J → Expr V) (G : K → Expr W) :
    J ⊕ J × CutRow G → Expr (Switched V W) :=
  Sum.elim (fun j => guarded (L j)) (fun jk => cutList G jk.2)

end BoundaryDomains.Program
