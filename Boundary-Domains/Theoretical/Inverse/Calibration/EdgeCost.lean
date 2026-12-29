import Theoretical.Inverse.Calibration.Compression
import Theoretical.Inverse.Cells.MarkCharges
import Statement.Inverse.Calibration.RotationData

/-! # Pulling an imperfect edge back to the test columns -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

theorem edge_on_column {B R S : Square d} {l : ℕ} (hb : Near a k B R)
    (ha : Near a l (plane A) S) (hs : Aᴴ*A = 1) (hr : IsProjection R)
    (he : Near a 1 (R*S) 0) : Near a (k+l+1) (B*A) 0 := by
  have ht := ((hb.mul ha (plane_proj hs).norm_le_one hr.norm_le_one).trans he).right
    (frame_contraction hs)
  rwa [Matrix.zero_mul,Matrix.mul_assoc,plane,Matrix.mul_assoc _ Aᴴ,hs,Matrix.mul_one] at ht

theorem edge_on_planes {A B : Block ℂ d m} {R S : Square d} {l : ℕ}
    (hb : Near a k (plane B) R) (ha : Near a l (plane A) S)
    (ht : Bᴴ*B = 1) (hs : Aᴴ*A = 1) (hr : IsProjection R)
    (he : Near a 1 (R*S) 0) : Near a (k+l+1) (Bᴴ*A) 0 := by
  have hv := (edge_on_column hb ha hs hr he).left (adj_bound ht)
  rwa [Matrix.mul_zero,← Matrix.mul_assoc,plane,← Matrix.mul_assoc,ht,Matrix.one_mul] at hv

variable {P : Table (Node L) (11*m)}

theorem Accurate.ban (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hu : activeTest L j u)
    {x : Node L} (hx : (setup L).ban u x) {B : Square (11*m)}
    (hb : Near a k B (P x)) :
    Near a (k+102701+1) (B * Y.test u) 0 := by
  have he := hp.edge x (testSite u) (Or.inr ⟨u,rfl,hx⟩)
  exact edge_on_column hb (h.trial _ hu) (Y.iso u) (hp.proj _) (Covers.edge hc.frame he)

theorem Accurate.excluded (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hu : activeTest L j u)
    {i : Axis} (hi : i ∉ trialSupport L u) :
    Near a 205403 (Y.block u i) 0 := by
  have he := h.ban hp hc hu (Or.inl ⟨i,hi,rfl⟩) (h.axis i)
  have ht := he.left (adj_bound (Y.ortho.iso i))
  rw [Matrix.mul_zero,← Matrix.mul_assoc,spaces,plane,← Matrix.mul_assoc,
    Y.ortho.iso,Matrix.one_mul] at ht
  exact ht

end BoundaryDomains.Compiler
