import Theoretical.Inverse.References.Crossings

/-! # Parsing the sign column, including a negative sign at the chosen root -/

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

theorem Accurate.sign_at (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (b : Fin (L j).terms) :
    Near a (2^31) (Y.block (Tsite L j) ((L j).out b))
      (Reader.flip ((L j).minus b ^^ (L j).minus (L j).start)
        (Y.block (Tsite L j) ((L j).out (L j).start))) := by
  by_cases he : (L j).start = b
  · subst b
    simp only [Bool.xor_self,Reader.flip,Bool.false_eq_true,ite_false]
    exact Near.refl _ _ _
  · apply h.cross_at hp hc hs (active_t L j) _ _ ((L j).out_injective.ne he)
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hw⟩

theorem Accurate.sign_blocks (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (i : Axis) :
    Near a (2^31) (Y.block (Tsite L j) i)
      (script L Y.var (Tsite L j) i * Reader.flip ((L j).minus (L j).start)
        (Y.block (Tsite L j) ((L j).out (L j).start))) := by
  change Near a _ _ ((L j).signs m i * _)
  by_cases he : i ∈ (L j).ends
  · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he
    rw [(L j).signs_at,parity_mul,Matrix.one_mul]
    exact h.sign_at hp hc hs b
  · rw [(L j).signs_off i he,Matrix.zero_mul]
    exact (h.excluded hp hc (active_t L j) he).weak (by decide)

theorem Accurate.sign_distance (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y) :
    Near a (2^40) (plane ((L j).signCol Y.axes)) (P (Tnode L j)) := by
  have hb : ‖Reader.flip ((L j).minus (L j).start)
      (Y.block (Tsite L j) ((L j).out (L j).start))‖ ≤ 1 := by
    unfold Reader.flip
    split
    · rw [norm_neg]; exact Y.bounded _ _
    · exact Y.bounded _ _
  have ht := Y.trial_plane (Tsite L j) hb (h.sign_blocks hp hc hs)
  exact (ht.rev.trans (h.trial _ (active_t L j))).weak (by decide)

end BoundaryDomains.Compiler
