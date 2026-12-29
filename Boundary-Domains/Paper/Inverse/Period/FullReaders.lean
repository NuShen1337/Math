import Paper.Inverse.Readers.ReaderBlocks
import Theoretical.Inverse.CostGraph.Restriction
import Theoretical.Foundations.Similarity.PortMap

/-! # Recovering isometries before any field amplification -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type} {D : Layout R K} {T : Table (Site R K) d}

theorem Layout.complete_frame (h : Fits F D.edge 0 T)
    (hf : ∀ b, totalRank (T ∘ D.label b) = d) (k : K) :
    Clique (T ∘ rail k) ∧ ∑ i, T (rail k i) = 1 := by
  have ht := Layout.frame_fits h k
  have hc : Clique (T ∘ rail k) :=
    ⟨ht.proj,fun i j e => norm_le_zero_iff.mp (ht.edge i j e)⟩
  exact ⟨hc,hc.full_iff.mp ((D.base_score T k).symm.trans (hf _))⟩

theorem Layout.read_field (h : Fits F D.edge 0 T)
    (hf : ∀ b, totalRank (T ∘ D.label b) = d) (r : R) :
    let k := D.host r
    let i := (D.pair r).src
    let j := (D.pair r).dst
    ∃ U, AxisMap (T (rail k i)) (T (rail k j)) U ∧ Entries F U ∧
      ∀ s, T (port r s) = graph (T (rail k i)) (T (rail k j)) U s := by
  obtain ⟨_,U,hu,he⟩ := Layout.read_full h hf r
  have ho := (Layout.complete_frame h hf (D.host r)).1.orth _ _ (D.pair r).distinct
  refine ⟨U,hu,hu.port_field ho (h.coeff _) ?_,he⟩
  rw [← he]
  exact h.coeff _

variable {L : J → Row V} {P : Table (Node L) d}

theorem main_maps (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) (i : Axis) :
    ∃ U : Square d, AxisMap (P (mainAxis 0)) (P (mainAxis i)) U ∧ Entries F U := by
  by_cases hi : i = 0
  · subst i
    exact ⟨_,AxisMap.identity (h.proj _),h.coeff _⟩
  let r : Ref := ⟨(0,i),Fin.pos_of_ne_zero hi⟩
  obtain ⟨U,hu,he,_⟩ := Layout.read_field (layout_fits h) hf (.inl (.inl r))
  exact ⟨U,hu,he⟩

theorem private_maps (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d)
    (u : Trial L) (i : Axis) :
    ∃ U : Square d, AxisMap (P (testSite u)) (P (rail (some u) i)) U ∧ Entries F U := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨_,AxisMap.identity (h.proj _),h.coeff _⟩
  · obtain ⟨U,hu,he,_⟩ := Layout.read_field (layout_fits h) hf (.inr (u,j))
    exact ⟨U,hu,he⟩

end BoundaryDomains.Compiler
