import Theoretical.Inverse.Dimension.MissingPieces

/-! # A single balanced partition shared by all readers -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable [Fintype I] {F : I → R}

theorem Scale.equalize (D : Scale R) (h : Family F) (hp : IsStarProjection P)
    (hu : Fintype.card I * D.tr P = 1) :
    ∃ L : I → R, Family L ∧ ∑ i, L i = 1 ∧ (∀ i, D.tr (L i)=D.tr P) ∧
      ∀ i, D.Close |D.tr (F i)-D.tr P| (F i) (L i) := by
  choose A B ha hb he ht hd using fun i => D.trim (h.proj i) hp
  have hf := h.sub ha he
  obtain ⟨L,hl,hf',hm,hg⟩ := D.restore hf hb (by
    simp_rw [hd,show ∀ a b : ℝ, a+(b-a)=b by intros; abel]
    rwa [sum_const,card_univ,nsmul_eq_mul])
  have hv : ∀ i, D.tr (L i) = D.tr P := fun i => by rw [hm,hd]; abel
  refine ⟨L,hl,hg,hv,fun i => ?_⟩
  refine (D.overlap (h.proj i) (hl.proj i) (ha i) (he i) (hf' i)).weak ?_
  rw [hv,ht]
  rcases le_total (D.tr (F i)) (D.tr P) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

theorem Scale.private_frame (D : Scale R) (i : I) (hp : IsStarProjection P)
    (hu : Fintype.card I * D.tr P = 1) :
    ∃ L : I → R, Family L ∧ ∑ j, L j = 1 ∧ (∀ j, D.tr (L j)=D.tr P) ∧ L i=P := by
  let F : I → R := fun j => if j=i then P else 0
  have hf : Family F := by
    refine ⟨?_,?_⟩
    · intro j
      unfold F
      split
      · exact hp
      · exact .zero _
    · intro j k hjk
      by_cases h : j=i
      · have hk : k ≠ i := fun e => hjk (h.trans e.symm)
        simp [F,hk]
      · simp [F,h]
  obtain ⟨L,hl,hs,ht,he⟩ := D.equalize hf hp hu
  have h := he i
  simp only [F,↓reduceIte,sub_self,abs_zero] at h
  exact ⟨L,hl,hs,ht,h.equal.symm⟩

end BoundaryDomains.Free
