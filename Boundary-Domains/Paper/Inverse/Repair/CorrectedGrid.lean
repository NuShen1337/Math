import Paper.Inverse.Repair.PartitionChoice
import Statement.Inverse.Repair.QuestionData
import Theoretical.Inverse.LocalEstimates.ErrorProducts
import Theoretical.Foundations.Reader.ReaderBlock

/-! # Comparing the corrected answers through their original edges -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {Q : Choices R K d} {r : R}

theorem Repairs.panel_full (h : Repairs D P z Q) (r : R) (s : Prompt) :
    Clique (Q.panel D r s) ∧ (∑ i, Q.panel D r s i) = 1 := by
  rw [Choices.panel]
  split
  · have hb := h.base (D.host r)
    exact ⟨⟨fun i => hb.clique.proj _,fun _ _ hn => hb.clique.orth _ _
      ((place_injective (D.pair r)).ne hn)⟩,
      ((Equiv.ofBijective _ (place_bijective (D.pair r))).sum_comp _).trans hb.full⟩
  · exact ⟨(h.extra _ _).clique,(h.extra _ _).full⟩

theorem Repairs.panel_near (h : Repairs D P z Q) (hc : ReaderCost D P z a r)
    (s : Prompt) (i : Slot) :
    Near a 21 (Q.panel D r s i) (P (D.atReader r (Reader.block s i))) := by
  rw [Choices.panel]
  split
  · rename_i hs
    subst s
    have he : D.atReader r (Reader.block .r₁ i) = rail (D.host r) ((D.pair r).place i) :=
      congrFun (first_block (D.pair r) (rail (D.host r)) (arm r)) i
    rw [he]
    exact h.frame_near _ hc.base _
  · rename_i hs
    exact (h.extra r ⟨s,hs⟩).close a (hc.extra _) i

theorem Repairs.related (h : Repairs D P z Q) (hp : Fits F D.edge z P)
    (hc : ReaderCost D P z a r) : Related a (Q.panel D r) := by
  have ht := Layout.reader_fits hp r
  have hs := h.panel_near hc
  have hf := h.panel_full r
  constructor
  · intro s
    exact active_full _ (hf s).1 ((hf s).1.full_iff.mpr (hf s).2)
  · intro s t i
    exact (hs s (.inr i)).trans (hs t (.inr i)).rev
  · intro c he s t u
    let i := position c.left s t
    let j := position c.right (!s) u
    have hn := (hs c.row (.inl i)).mul (hs c.column (.inl j))
      ((hf c.column).1.proj _).norm_le_one (hp.proj _).norm_le_one
    have ho := ht.edge _ _ (Or.inr ⟨c,he,s,t,u,rfl,rfl⟩)
    exact hn.trans (Covers.edge hc.base ho)

end BoundaryDomains.Compiler
