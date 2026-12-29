import Theoretical.Foundations.Chains.Realization
import Theoretical.Foundations.Chains.Changes

/-! # Pairing alternating changes into an ordered family of legal blocks -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Signs ι} {g : Word ι → Bool}

theorem pair_changes (hr : Acyclic R) {l : List (Word ι)}
    (hc : l.Pairwise (Compatible R))
    (ha : Alternates g (g (fun _ => true)) (g (fun _ => false)) l) :
    ∃ L : List (Flip R g), L.Pairwise Before ∧
      (∀ B ∈ L, B.val.1 ∈ l ∧ B.val.2 ∈ l) ∧ l.length = 2*L.length + delta g := by
  induction l using List.twoStepInduction with
  | nil =>
    change g (fun _ => false) = g (fun _ => true) at ha
    exact ⟨[],by simp,by simp,by simp [delta,ha]⟩
  | singleton x =>
    change g x ≠ g (fun _ => false) ∧ g x = g (fun _ => true) at ha
    have he : g (fun _ => false) ≠ g (fun _ => true) := fun h => ha.1 (ha.2.trans h.symm)
    exact ⟨[],by simp,by simp,by simp [delta,he]⟩
  | cons_cons x y l ih _ =>
    obtain ⟨hx,hy,hal⟩ := two_changes ha
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hc
    obtain ⟨hu,hv⟩ := List.pairwise_cons.mp hb
    have hxy := ha y (by simp)
    have hne : x ≠ y := fun h => hx ((congrArg g h).trans hy)
    let A : Flip R g := ⟨(x,y),forward hr hxy hne,hxy,hx,hy⟩
    obtain ⟨L,hL,hm,he⟩ := ih hv hal
    refine ⟨A::L,List.pairwise_cons.mpr ⟨?_,hL⟩,?_,?_⟩
    · intro B hB
      obtain ⟨ho,hz⟩ := hm B hB
      have hn : y ≠ B.val.1 := fun h => B.property.2.2.1 ((congrArg g h.symm).trans hy)
      exact ⟨forward hr (hu _ ho) hn,ha _ (List.mem_cons_of_mem _ ho),
        ha _ (List.mem_cons_of_mem _ hz),hu _ ho,hu _ hz⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl|h
      · simp [A]
      obtain ⟨ho,hz⟩ := hm B h
      simp [ho,hz]
    · simp only [List.length_cons]
      omega

omit [Fintype ι] in
theorem before_order {A B : Flip R g} (h : Before A B) :
    toLex A.val.1 < toLex B.val.1 :=
  lt_trans A.property.1 h.1

theorem count_bound {L : List (Flip R g)} (hl : L.Pairwise Before) :
    L.length ≤ (conflict R g).indepNum := by
  have hn : L.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hl.imp ?_
    intro a b h he
    exact (before_order h).ne (congrArg (fun A : Flip R g => toLex A.val.1) he)
  have hs : (conflict R g).IsIndepSet L.toFinset := by
    have : Std.Symm (fun a b => ¬ (conflict R g).Adj a b) :=
      ⟨fun _ _ h e => h e.symm⟩
    have ht : L.Pairwise (fun a b => ¬ (conflict R g).Adj a b) :=
      hl.imp fun h e => e.2.1 h
    intro a ha b hb he
    exact ht.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) he
  simpa only [List.toFinset_card_of_nodup hn] using hs.card_le_indepNum

end BoundaryDomains.Flips
