import Theoretical.Inverse.References.CopyBlock
import Theoretical.Inverse.TestGraphs.ReferenceSigns

/-! # The actual variable map and its adjoint control each directed step -/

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

theorem Accurate.copy_step (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Use (L j)) :
    Near a (2^39) (Y.block (Wsite L j) ((L j).copy x).dst)
      ((Y.var ((L j).var x)).val * Y.block (Wsite L j) ((L j).copy x).src) := by
  have hr : (Sum.inr (Sum.inr ⟨j,x⟩),true) ∈ contactsAt L (Wsite L j) := by
    apply Finset.mem_biUnion.mpr
    refine ⟨x.val,Finset.mem_univ _,?_⟩
    rw [stepPorts,dite_eq_left x.property]
    exact Finset.mem_singleton_self _
  have hv := h.forward hp hc (active_w L j) (active_copy_map L j x) hr
  simp only [readerPair] at hv
  exact (hv.trans ((h.copy_map hp hc hs x).right (Y.bounded _ _))).weak (by decide)

theorem Row.orient (p : Row V) (B : Axis → Square m) (U : V → Frame m) (x : Use p)
    (he : Near a k (B (p.copy x).dst) ((U (p.var x)).val * B (p.copy x).src)) :
    Near a k (B (p.axis x.1)) (bare (tuple U) (p.letter x.1) * B (p.before x.1)) := by
  rw [bare,p.source_var x]
  rw [copy,directed] at he
  split at he
  · rename_i hr
    simp only [hr,ite_true,tuple]
    have ht := he.rev.left (adj_bound (frame_cancel (U (p.var x))))
    rw [← Matrix.mul_assoc,frame_cancel,Matrix.one_mul] at ht
    exact ht
  · rename_i hr
    simp only [hr]
    exact he

theorem Accurate.step (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Step (L j)) :
    Near a (2^39) (Y.block (Wsite L j) ((L j).axis x))
      (bare (tuple Y.var) ((L j).letter x) * Y.block (Wsite L j) ((L j).before x)) := by
  by_cases hx : (source ((L j).letter x)).isSome
  · exact (L j).orient (Y.block (Wsite L j)) Y.var ⟨x,hx⟩ (h.copy_step hp hc hs _)
  · have hn : source ((L j).letter x) = none := by simpa using hx
    have he : cross L ((L j).before x) ((L j).axis x) true ⊆ contactsAt L (Wsite L j) := by
      intro v hv
      apply Finset.mem_biUnion.mpr
      exact ⟨x,Finset.mem_univ _,by rwa [stepPorts,dite_eq_right hx]⟩
    simp only [bare,hn,Matrix.one_mul]
    exact (h.cross_forward hp hc hs (active_w L j) _ _ he).weak (by decide)

end BoundaryDomains.Compiler
