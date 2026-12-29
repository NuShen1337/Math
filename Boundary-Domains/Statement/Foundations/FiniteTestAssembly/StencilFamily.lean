import Statement.Foundations.FiniteTestIncidence.Stencil

/-! # Simultaneous instances of finitely many bounded equations -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

def family : J × I → Expr V := fun i => Program.rename (q.wire i.1) (L i.2)

def Stencil.expand (q : Stencil V J W) (U : Type) :
    Stencil (V ⊕ J × U) J (W ⊕ U) where
  first := q.first
  wire j w := match w with
    | .inl a => .inl (q.wire j a)
    | .inr u => .inr (j,u)
  cover := by
    rintro (v|⟨j,u⟩)
    · obtain ⟨j,w,rfl⟩ := q.cover v
      exact ⟨j,.inl w,rfl⟩
    · exact ⟨j,.inr u,rfl⟩

def linked (X : Table V d) (Y : J → Table U d) : Table (V ⊕ J × U) d :=
  joined X (fun x => Y x.1 x.2)

def moduleAt (X : Table V d) (Y : J → Table U d) (j : J) : Table (W ⊕ U) d :=
  joined (X ∘ q.wire j) (Y j)

end BoundaryDomains.Template
