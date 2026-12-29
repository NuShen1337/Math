import Paper.Inverse.Period.TriangleValue
import Theoretical.Foundations.Similarity.SumSimilarity
import Paper.Foundations.Scales.ScaleOrder

/-! # Full control forces divisibility by eleven times the field multiplicity -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Factor

theorem full_eleven (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) : 11 ∣ d := by
  have hr (i : Axis) : (P (mainAxis i)).rank = (P (mainAxis 0)).rank := by
    obtain ⟨_,hu,_⟩ := main_maps h hf i
    exact hu.ranks.symm
  have hv := ((setup L).layout.base_score P none).symm.trans (hf _)
  refine ⟨(P (mainAxis 0)).rank,?_⟩
  change (∑ i : Axis, (P (mainAxis i)).rank) = d at hv
  simpa only [hr,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,smul_eq_mul] using hv.symm

theorem full_similarity (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) :
    ∃ T : Square d, Entries F T ∧ Tᴴ*T=(3:ℂ) • (1 : Square d) := by
  let u : Triangle := ⟨⟨(1,2),by decide⟩,by decide⟩
  let v : Trial L := .inl u
  have ht := triangle_third h hf u
  obtain ⟨M,hm,he,hg⟩ := triple_map (h.proj (mainAxis 0)) (h.proj (testSite v)) ht
    (F := F) (h.coeff _) (h.coeff _)
  choose X hx hX using main_maps h hf
  choose Y hy hY using private_maps h hf v
  have hs := (Layout.complete_frame (layout_fits h) hf none).1
  have hw := (Layout.complete_frame (layout_fits h) hf (some v)).2
  exact sum_similarity (T := P ∘ rail (some v)) hs hw hx hy hX hY hm he hg

theorem full_order (hF : F = .rational ∨ F = .gaussian)
    (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) :
    11*copies F ∣ d := by
  obtain ⟨T,ht,he⟩ := full_similarity h hf
  have hc : Nat.Coprime 11 (copies F) := by rcases hF with rfl|rfl <;> decide
  exact hc.mul_dvd_of_dvd_of_dvd (full_eleven h hf) (scale_order hF ht he)

end BoundaryDomains.Compiler
