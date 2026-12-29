import Statement.Foundations.FiniteTestPatterns.BoundedList

/-! # A unary header and a rectangular one-hot table of equation names and variables -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

def BoundedList.width := Fintype.card (Option I) + Fintype.card W * p.vars

def BoundedList.cell (j : Fin p.count) (k : ℕ) : Bool :=
  let c := Fintype.card (Option I)
  if k < c then decide (((Fintype.equivFin (Option I)) (p.kind j)).val = k)
  else decide (∃ w, k = c + ((p.wire j w).val + p.vars * ((Fintype.equivFin W) w).val))

def BoundedList.line (j : Fin p.count) :=
  List.ofFn (fun k : Fin p.width => p.cell j k.val)

def BoundedList.tape : List Bool :=
  unitCode p.count ++ unitCode p.vars ++ (List.ofFn p.line).flatten

def BoundedList.address (i k : ℕ) :=
  ((p.count+1)+(p.vars+1)) + (p.width*(i%p.count)+k)

def BoundedList.port (w : W) (v : ℕ) :=
  Fintype.card (Option I) + (v + p.vars*((Fintype.equivFin W) w).val)

def listInput (I W : Type) [Fintype W] [Fintype I] :
    BlockInput (BoundedList I W) (fun p => Fin p.vars) (fun p => Fin p.count) W :=
  ⟨BoundedList.tape,BoundedList.rows,fun _ => finCongr (Fintype.card_fin _).symm⟩

end BoundaryDomains.Bounded
