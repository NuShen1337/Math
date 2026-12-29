import Statement.Inverse.SoftReward.SoftPayData
import Mathlib.Data.Finset.Sort

/-! # Two consecutive banks for the certificate slots -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

def sortedSlots {α : Type} [LinearOrder α] (s : Finset α) : s ≃ Fin s.card :=
  (s.orderIsoOfFin rfl).symm.toEquiv

/-- Sort by the row and column number so the printer can compute the slot. -/
def Game.code (G : Game n q) : G.cross ≃ Fin G.cross.card :=
  @sortedSlots _ (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective) G.cross

def Game.label (G : Game n q) (i : Fin n) : Fin G.len :=
  ⟨i.val,by unfold Game.len; omega⟩

def Game.check (G : Game n q) (a : G.cross) : Fin G.len :=
  ⟨n + (G.code a).val,by unfold Game.len; have := (G.code a).isLt; omega⟩

def Game.pad (G : Game n q) (a : G.cross) : Fin G.len :=
  ⟨n + G.cross.card + (G.code a).val,by unfold Game.len; have := (G.code a).isLt; omega⟩

def Game.cert (G : Game n q) (P Z V : Square d) (a : Fin n × Fin n) :=
  if h : a ∈ G.cross then probe P Z V (G.check ⟨a,h⟩).val else 0

def Game.ranks (G : Game n q) (P Z V : Square d) : ℕ :=
  let f := answersAt (n:=n) P Z V
  (∑ j ∈ (range G.len).erase 0, (P*Z^j*P).rank) +
  ((∑ i, (f i-f i*f i).rank) +
  (∑ j, (P-∑ i ∈ G.answers j, f i).rank) +
  (∑ a ∈ G.inner, (f a.1*f a.2).rank) +
  ∑ a ∈ G.cross, (errorPair (tau n) P (G.cert P Z V a) (f a.1*f a.2)).rank)

end BoundaryDomains.Payment
