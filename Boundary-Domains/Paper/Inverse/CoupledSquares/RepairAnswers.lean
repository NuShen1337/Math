import Paper.Inverse.Repair.CliqueRepair
import Theoretical.Inverse.CoupledSquares.LinksAsEdges
import Theoretical.Foundations.Reader.ReaderBlock

/-! # Orthogonalizing four answers within each test -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {R : Question d}

theorem pad_answers (h : Fits F (fun a b => a ≠ b) z R) (hz : 0 ≤ z) :
    Fits F (fun i j => i ≠ j) z (padded R) := by
  constructor
  · rintro (a|i)
    · exact h.proj a
    · exact projection_zero _
  · rintro (a|i)
    · exact h.coeff a
    · exact fun _ _ => F.zero
  · rintro (a|i) (b|j) he
    · exact h.edge _ _ (fun hab => he (congrArg Sum.inl hab))
    all_goals simpa [padded] using hz

theorem four_answers (h : Fits F (fun a b => a ≠ b) z R) (hz : 0 ≤ z) (ht : 10*z < 1) :
    ∃ S : Question d, Clique S ∧ totalRank S = totalRank R ∧ ∀ a, ‖R a-S a‖ ≤ 20*z := by
  let e : Slot ≃ BoundaryDomains.Compiler.Axis := Fintype.equivOfCardEq (by
    simp [Slot,Answer,BoundaryDomains.Compiler.Axis])
  have hp := pad_answers h hz
  have hm : Fits F (fun i j => i ≠ j) z (padded R ∘ e.symm) :=
    ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun _ _ he => hp.edge _ _ (e.symm.injective.ne he)⟩
  obtain ⟨Q,hq,hr,he⟩ := BoundaryDomains.Compiler.repair_clique hm ht
  refine ⟨fun a => Q (e (.inl a)),⟨fun _ => hq.proj _,fun _ _ hn => hq.orth _ _
    (e.injective.ne (Sum.inl_injective.ne hn))⟩,?_,?_⟩
  · unfold totalRank
    apply Finset.sum_congr rfl
    intro a _
    simpa [padded] using hr (e (.inl a))
  · intro a
    simpa [padded] using he (e (.inl a))

theorem answer_cap (h : Fits F (fun a b => a ≠ b) z R) (hz : 0 ≤ z) (ht : 10*z < 1) :
    totalRank R ≤ d := by
  obtain ⟨S,hs,he,_⟩ := four_answers h hz ht
  rw [← he,← hs.rank_total]
  exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)

theorem answer_resolution (h : Fits F (fun a b => a ≠ b) z R) (hz : 0 ≤ z)
    (ht : 10*z < 1) (hfull : totalRank R = d) :
    ∃ S : Question d, Resolution 1 S ∧ ∀ a, ‖R a-S a‖ ≤ 20*z := by
  obtain ⟨S,hs,he,hn⟩ := four_answers h hz ht
  exact ⟨S,⟨hs.proj,hs.orth,(sum_answers S).symm.trans (hs.full_iff.mp (he.trans hfull))⟩,hn⟩

end BoundaryDomains.Coupled
