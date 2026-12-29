import Theoretical.Foundations.GamePerfect.MatrixConsistency
import Theoretical.Foundations.Saturation.AcceptedRows

/-! # Perfect answers on all forbidden pairs in a common positive dimension -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.perfect_rows (ht : G.perfect) :
    ∃ d, 0 < d ∧ ∃ M : Strategy m n d, Measurement M ∧
      ∀ x y a b, G.rejects x y a b → M x a * M y b = 0 := by
  obtain ⟨d,M,hM,T,hT,hs,hf⟩ := ht
  obtain ⟨k,hk,U,B,hu,ht,hb⟩ := carrier_basis hT
  have hr (x a) := preserve_columns hu ht hb (hs x a)
  exact ⟨k,hk,_,compress_rows hM hu hr,fun x y a b h =>
    compress_reject hu hb (hr y b) (hs y b) (hf x y a b h)⟩

theorem perfect_table (hM : Measurement M)
    (hv : ∀ x y a b, G.rejects x y a b → M x a * M y b = 0) :
    Fits .complex G.graph.Adj 0 (anchored (flat M)) := by
  exact anchor_fits (fun u => (hM.clique u.1).proj u.2)
    (fun x => (hM.clique x).orth) (fun u v => hv u.1 v.1 u.2 v.2)

end BoundaryDomains.Saturation
