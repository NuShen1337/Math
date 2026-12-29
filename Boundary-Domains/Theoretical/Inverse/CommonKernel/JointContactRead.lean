import Theoretical.Inverse.CommonKernel.SignKernel
import Theoretical.Inverse.CommonKernel.PrefixKernel
import Statement.Inverse.CommonKernel.JointContacts

/-! # Equivalence between all exposed contacts and one system of homogeneous equations -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.contacts (S : Wiring L) {X : Table V d} (hx : Feasible .complex X)
    {Z : Labeling L → Square D}
    (hz : Free.axis (main Z) = C.axis)
    (hs : socket (main Z) = S.design.frame.outputAt C.axis (C.reader X))
    (ht : ∀ a, S.design.test Z a = (S.design.tree a).projection C.axis (C.reader X))
    (T : Square D) :
    (terminal L).contactsOK S.design Z (fun _ => T) ↔
      ∃ K : Block ℂ d D, T = C.lift X * K ∧ ∀ j, eval X (L j) * K = 0 := by
  have i₀ (i : Fin 3) : Z (S.design.exposed (idle L i)) = C.axis (.inl i) :=
    congrFun hz (.inl i)
  have i₁ (t : Step L) : Z (S.design.exposed (edge t)) * T = 0 ↔
      C.atPlace T (some t) = action X t * C.atPlace T (parent t) := by
    change socket (main Z) (path t) true * T = 0 ↔ _
    rw [hs,Frame.outputAt,S.source,S.target,C.path_zero hx]
  have i₂ (j : J) (K : Block ℂ d D) :
      Z (S.design.exposed (equation L j)) * (C.lift X * K) = 0 ↔ eval X (L j) * K = 0 := by
    change S.design.test Z (.inr (.inr j)) * (C.lift X*K) = 0 ↔ _
    rw [ht,C.sign_zero]
  constructor
  · intro h
    have hi (i : Fin 3) : C.axis (.inl i) * T = 0 := by
      rw [← i₀]
      exact h () _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hp (t : Step L) :
        C.atPlace T (some t) = action X t * C.atPlace T (parent t) :=
      (i₁ t).mp (h () _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))))
    have he := C.prefix_read X T hi hp
    refine ⟨_,he,fun j => (i₂ j _).mp ?_⟩
    rw [← he]
    exact h () _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · rintro ⟨K,hK,h⟩ _ u hu
    change u ∈ neighbors L at hu
    simp only [neighbors,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hu
    rcases hu with (⟨i,rfl⟩|⟨t,rfl⟩)|⟨j,rfl⟩
    · rw [i₀,hK]
      exact (C.prefix_write X K).1 i
    · apply (i₁ t).mpr
      rw [hK]
      exact (C.prefix_write X K).2 t
    · rw [hK]
      exact (i₂ j K).mpr (h j)

end BoundaryDomains.Common
