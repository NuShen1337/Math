import Paper.Bounds.Weights.RowCopies
import Theoretical.Bounds.WorstCase.Isolates

/-! # A matching of copies with a bounded-degree graph inside each row -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {S : Finset (CopyIndex k × CopyIndex k)} {a b : CopyIndex k} {x y : Label k}

theorem linked_iff : b ∈ linked S a ↔ (a,b) ∈ S ∨ (b,a) ∈ S := by
  simp [linked]

theorem linked_degree {U : Finset (CopyIndex k)} (h : Expansion U S (1/10) 20) (a : CopyIndex k) :
    (linked S a).card ≤ 20 := by
  by_cases ha : a ∈ U
  · have hm : (linked S a).card ≤ (S.filter (fun e => e.1 = a)).card +
        (S.filter (fun e => e.2 = a)).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hd := h.degree a ha
    simp only [mark,mem_singleton,sum_add_distrib,eq_comm (a := a),sum_boole] at hd
    exact hm.trans (by exact_mod_cast hd)
  · have he : linked S a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      rcases linked_iff.mp hb with h₁|h₁
      · exact ha (h.endpoints _ h₁).1
      · exact ha (h.endpoints _ h₁).2
    simp [he]

theorem adjacent_iff : y ∈ adjacent T x ↔ y ≠ x ∧
    (y = mate x ∨ (y.1 = x.1 ∧ y.2 ∈ linked (T x.1) x.2)) := by
  rw [adjacent,mem_erase,mem_insert,mem_image]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨rfl,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨_,ha,Sigma.ext h.symm HEq.rfl⟩

theorem adjacent_symm (h : y ∈ adjacent T x) : x ∈ adjacent T y := by
  obtain ⟨hn,he|⟨hf,ha⟩⟩ := adjacent_iff.mp h
  · exact adjacent_iff.mpr ⟨hn.symm,.inl (by rw [he]; rfl)⟩
  · exact adjacent_iff.mpr ⟨hn.symm,.inr ⟨hf.symm,by
      rw [hf]
      exact linked_iff.mpr (linked_iff.mp ha).symm⟩⟩

theorem same_mate (x : Label k) : matched x = matched (mate x) := by
  change ({x,mate x} : Finset (Label k)) = {mate x,x}
  exact Finset.pair_comm _ _

theorem test_graph (w : Fin k → Fin k → ℕ)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20) :
    ∃ G : Test (↥(labels w)) 2 21,
      (∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) := by
  apply active_test _ _ _
  · exact fun _ _ => notMem_erase _ _
  · exact fun _ _ _ _ h => adjacent_symm h
  · intro x _
    have hc := linked_degree (hx x.1) x.2
    unfold adjacent
    exact (card_le_card (erase_subset _ _)).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hc) 1))
  · exact fun _ _ => mem_insert_self _ _
  · exact fun _ _ => (card_insert_le _ _).trans (by rw [card_singleton])

end BoundaryDomains.Bounds.Weighted
