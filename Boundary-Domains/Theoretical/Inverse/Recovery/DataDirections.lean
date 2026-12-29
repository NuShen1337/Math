import Theoretical.Inverse.Readout.WordDistance
import Theoretical.Inverse.Readout.SignDistance
import Theoretical.Inverse.Recovery.PrivateComplement
import Theoretical.Inverse.Recovery.ReverseRank
import Theoretical.Inverse.Recovery.ScaleTest

/-! # The rank of a data vertex pays once for each excessive singular value -/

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

variable {X : Table J (11*m)}

theorem Accurate.data_column (h : Accurate P a j Y)
    (hp : Fits F (sharpEdge L) z (Sum.elim P X)) (hc : ChargedRow L P z a j)
    (hs : Calibrated Y) (he : Near a 241 ((1-P (Wnode L j))*X j) 0) :
    Near a (2^52) ((1-plane ((L j).trailCol Y.axes (tuple Y.var)))*X j) 0 ∧
      Near a (2^52) (plane ((L j).signCol Y.axes)*X j) 0 := by
  have ht := h.sign_distance (sharp_control hp) hc hs
  have hw := h.word_distance (sharp_control hp) hc hs
  have hx : IsProjection (X j) := hp.proj (.inr j)
  have h₁ := ((Near.refl a 0 (1 : Square (11*m))).sub hw).right hx.norm_le_one
  have h₂ := (ht.right hx.norm_le_one).trans (Covers.edge hc.frame (data_sign hp j))
  exact ⟨(h₁.trans he).weak (by decide),h₂.weak (by decide)⟩

theorem Accurate.recovered_rank (hz : 0 ≤ z) (ht : z ≤ 1/2^102)
    (h : Accurate P (localAllowance .split (11*m) z hz (missing L P j)) j Y)
    (hp : Fits F (sharpEdge L) z (Sum.elim P X)) (hs : Calibrated Y)
    (he : Near (localAllowance .split (11*m) z hz (missing L P j)) 241
      ((1-P (Wnode L j))*X j) 0) :
    (X j).rank + badCount ((L j).value (tuple Y.var)) (2^107*z) ≤
      m + 2^53 * missing L P j := by
  obtain ⟨hw,hv⟩ := h.data_column hp (row_charge .split P hz j) hs he
  have hx : IsProjection (X j) := hp.proj (.inr j)
  have hl : ((2^52:ℕ):ℝ) * z ≤ 1/4 := by norm_num; linarith
  have hr := separated_count ((L j).trail_iso Y.ortho (tuple_feasible Y.var))
    ((L j).sign_iso Y.ortho) hx hz hl (missing L P j) hw hv
  have hh := (L j).scale_read (tuple Y.var) Y.ortho
    (z := 4*(((2^52:ℕ):ℝ)*z)) (t := 2^107*z) (by positivity) (by norm_num;linarith)
  exact (Nat.add_le_add_left hh _).trans hr

end BoundaryDomains.Compiler
