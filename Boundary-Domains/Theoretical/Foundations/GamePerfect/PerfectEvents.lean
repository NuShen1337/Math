import Theoretical.Foundations.GamePerfect.ZeroEvents

/-! # Perfect consistency and zero vector loss imply the matrix relations -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem Arena.perfect_of_consistent (hM : Measurement M) (hT : T ≠ 0)
    (hc : ∀ x a, M x a * T = T * (M x a)ᵀ) (hl : G.vectorLoss M M T = 0) :
    G.perfect :=
  ⟨d,M,hM,T,hT,hc,fun _ _ _ _ hr => Arena.zero_event hT hl hr⟩

end BoundaryDomains.Saturation
