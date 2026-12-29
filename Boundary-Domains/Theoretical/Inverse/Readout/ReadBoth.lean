import Theoretical.Inverse.Readout.WordDistance
import Theoretical.Inverse.Readout.SignDistance
import Theoretical.Inverse.Recovery.ScaleTest
import Statement.Inverse.GraphScore.LightData

/-! # Recovering a residual from the last edge of the unweighted graph -/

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

theorem finish_control (h : Fits F (finish L) z P) : Fits F (setup L).control z P := by
  exact ⟨h.proj,h.coeff,fun x y he => h.edge x y (Or.inl he)⟩

theorem Accurate.read_value (h : Accurate P a j Y)
    (hp : Fits F (finish L) z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y) :
    Near a (2^58) ((L j).value (tuple Y.var)) 0 := by
  have ht := h.sign_distance (finish_control hp) hc hs
  have hw := h.word_distance (finish_control hp) hc hs
  have he := hp.edge (Tnode L j) (Wnode L j) (Or.inr ⟨j,rfl,rfl⟩)
  have hv := edge_on_planes ht hw ((L j).sign_iso Y.ortho)
    ((L j).trail_iso Y.ortho (tuple_feasible Y.var)) (hp.proj _) (Covers.edge hc.frame he)
  exact ((L j).scale_near (tuple Y.var) Y.ortho hv).weak (by decide)

theorem Accurate.read_split (h : Accurate P (localAllowance .split (11*m) 0 le_rfl
    (missing L P j)) j Y) (hp : Fits F (finish L) 0 P) (hs : Calibrated Y) :
    ((L j).value (tuple Y.var)).rank ≤ 2^58 * missing L P j := by
  have hv := h.read_value hp (row_charge .split P le_rfl j) hs
  obtain ⟨R,hr,hl⟩ := hv.at_zero
  simp only [localAllowance,mul_zero,norm_le_zero_iff,sub_eq_zero] at hr
  rw [hr]
  change (R.rank:ℝ) ≤ ((2^58:ℕ):ℝ) * (missing L P j:ℝ) at hl
  exact_mod_cast hl

theorem Accurate.read_mean (hz : 0 ≤ z)
    (h : Accurate P (localAllowance .meanSquare (11*m) z hz (missing L P j)) j Y)
    (hp : Fits F (finish L) z P) (hs : Calibrated Y) :
    Bounds.energy ((L j).value (tuple Y.var)) ≤
      (2:ℝ)^116 * (((11*m:ℕ):ℝ)*z^2 + (missing L P j:ℝ)) := by
  have hv := h.read_value hp (row_charge .meanSquare P hz j) hs
  have he := hv.at_zero
  simp only [small,localAllowance,Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at he
  exact he

end BoundaryDomains.Compiler
