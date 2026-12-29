import Statement.Inverse.Payment.PayData
import Statement.Inverse.TerminalValues.ExactPacking
import Statement.Foundations.Experiments.JoinData

/-! # The payment earned by a graph instruction -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

def Covers (G : SimpleGraph (Fin n)) (e : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j, G.Adj i j → (i,j) ∈ e ∨ (j,i) ∈ e

def account (D : Scale R) (e : Finset (Fin n × Fin n)) (P Z W : R) :=
  let f := fun i : Fin n => probe P Z W i.val
  shifts D P Z n + defects D f + clashes D f e

def paid (n : ℕ) (P Z W : R) :=
  posted Z (fun i : Fin n => probe P Z W i.val)

end BoundaryDomains.Payment
