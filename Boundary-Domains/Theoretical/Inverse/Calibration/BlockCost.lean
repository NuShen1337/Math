import Theoretical.Inverse.Calibration.EdgeCost

/-! # The signed coordinate equation read from either output -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

variable {j : Axis}

theorem signed_compression (hz : Orthogonal Z) (hn : i ≠ j) (U : Square m) (s : Bool) :
    (2:ℂ) • ((Z j)ᴴ * axisGraph Z i j U s) =
      (Z j)ᴴ + Reader.flip s U * (Z i)ᴴ := by
  rw [axisGraph,graph,Matrix.mul_smul,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  cases s <;> simp [spaces,plane,axisMap,Reader.flip,Matrix.mul_add,
    ← Matrix.mul_assoc,hz.gram,hn.symm]

theorem signed_comparison (hz : Orthogonal Z) (hn : i ≠ j) {U : Square m} (s : Bool)
    (h : Near a k (axisGraph Z i j U s * A) 0) :
    Near a (2*k) (coord Z A j) (-(Reader.flip s U * coord Z A i)) := by
  have ht := scalar_cost (l := 2) (h.left (adj_bound (hz.iso j)))
    (c := (2:ℂ)) (by decide) (by norm_num)
  rw [Matrix.mul_zero,smul_zero,← Matrix.mul_assoc,← Matrix.smul_mul,
    signed_compression hz hn,Matrix.add_mul,Matrix.mul_assoc (Reader.flip s U)] at ht
  rw [Near,sub_neg_eq_add]
  exact ht.at_zero

variable {P : Table (Node L) (11*m)} {j : J}

theorem Accurate.signed (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hu : activeTest L j u)
    (hr : activeReader L j r) (he : (r,s) ∈ contactsAt L u) :
    Near a 2605446 (Y.block u (readerPair L r).dst)
      (-(Reader.flip s (Y.maps r).val * Y.block u (readerPair L r).src)) := by
  have hv := h.ban hp hc hu (Or.inr ⟨(r,s),he,rfl⟩) (h.port r hr s)
  exact signed_comparison Y.ortho (readerPair L r).distinct (U := (Y.maps r).val) (A := Y.test u) s hv

theorem Accurate.forward (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hu : activeTest L j u)
    (hr : activeReader L j r) (he : (r,true) ∈ contactsAt L u) :
    Near a 2605446 (Y.block u (readerPair L r).dst)
      ((Y.maps r).val * Y.block u (readerPair L r).src) := by
  simpa only [Reader.flip,ite_true,Matrix.neg_mul,neg_neg] using h.signed hp hc hu hr he

end BoundaryDomains.Compiler
