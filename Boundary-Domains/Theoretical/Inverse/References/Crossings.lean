import Theoretical.Inverse.References.Triangles
import Theoretical.Inverse.Calibration.TwoPorts

/-! # A signed comparison works in either ordering of two reference axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

open Forms

variable {P : Table (Node L) (11*m)}

theorem Accurate.cross_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (hu : activeTest L j u) (v : Ref) (s : Bool)
    (he : (Sum.inl v,!s) ∈ contactsAt L u) :
    Near a (2^31) (Y.block u v.val.2) (Reader.flip s (Y.block u v.val.1)) := by
  have hv := h.signed hp hc hu (active_ref _ _ _) he
  have hw := ((near_flip (!s) (h.all_references hp hc hs v)).right (Y.bounded u v.val.1)).neg
  have hd : -(Reader.flip (!s) (1 : Square m) * Y.block u v.val.1) =
      Reader.flip s (Y.block u v.val.1) := by cases s <;> simp [Reader.flip]
  rw [hd] at hw
  exact (hv.trans hw).weak (by decide)

theorem flip_back {B C : Square m} (s : Bool) (h : Near a k B (Reader.flip s C)) :
    Near a k C (Reader.flip s B) := by
  have ht := (near_flip s h).rev
  cases s <;> simpa [Reader.flip] using ht

theorem Accurate.cross_at (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (hu : activeTest L j u) (i q : Axis) (hi : i ≠ q) (s : Bool)
    (he : cross L i q (!s) ⊆ contactsAt L u) :
    Near a (2^31) (Y.block u q) (Reader.flip s (Y.block u i)) := by
  have hx : (Sum.inl (pairRef i q hi),!s) ∈ cross L i q (!s) := by
    apply Finset.mem_image.mpr
    exact ⟨_,by rw [between,dite_eq_left hi]; exact Finset.mem_singleton_self _,rfl⟩
  have hw := h.cross_edge hp hc hs hu (pairRef i q hi) s (he hx)
  rw [pairRef] at hw
  split at hw
  · exact hw
  · exact flip_back s hw

theorem Accurate.cross_forward (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (hu : activeTest L j u) (i q : Axis)
    (he : cross L i q true ⊆ contactsAt L u) :
    Near a (2^31) (Y.block u q) (Y.block u i) := by
  by_cases hi : i = q
  · subst i
    exact Near.refl _ _ _
  · exact h.cross_at hp hc hs hu i q hi false he

end BoundaryDomains.Compiler
