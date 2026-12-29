import Statement.Inverse.CornerPayment.SlotCost

/-! # Independent copies used to test the value of a corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

def many (k : ℕ) (G : SimpleGraph I) : SimpleGraph (Fin k × I) where
  Adj a b := a.1=b.1 ∧ G.Adj a.2 b.2
  symm.symm _ _ h := ⟨h.1.symm,G.adj_symm h.2⟩
  loopless.irrefl a h := G.loopless.irrefl a.2 h.2

end BoundaryDomains.Payment
