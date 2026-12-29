import Theoretical.Inverse.TerminalValues.TerminalCut
import Theoretical.Inverse.Calibration.TestMass

/-! # Comparing control gain with the trace lost at the terminals -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

variable [Fintype J] [Fintype S] [Fintype L] [Fintype V]
variable {A : Terminals I J S V} {Z W : V → R} {D : Scale R} {B : ℕ}

theorem Terminals.payment (hb : C.cost*A.bill < B) (h : C.Valid X)
    (ht : ∀ i, D.tr (Z i) ≤ D.tr (W i) + (A.neighbors i).card * (C.cost*C.deficit D X)) :
    B*C.fee (fun u => D.tr (X u)) + A.fee (fun i => D.tr (Z i)) ≤
      (B:ℝ)*controlSize J S L + A.fee (fun i => D.tr (W i)) := by
  have he : (C.cost:ℝ)*A.bill ≤ B := by exact_mod_cast hb.le
  have hf := mul_le_mul_of_nonneg_right he (h.charge D).1
  have hg := A.price D ht
  unfold Layout.deficit at hf hg
  linarith

end BoundaryDomains.Free
