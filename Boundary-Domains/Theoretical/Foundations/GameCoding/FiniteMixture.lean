import Statement.Foundations.GameCoding.LiteratureGames

/-! # A finite tracial mixture has a component at least as good as its mean -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

open Finset

theorem plays_of_mixture {I : Type} [Fintype I] [Nonempty I] {t : ℝ}
    (D : I → ℕ) (M : ∀ i, Strategy m n (D i)) (w : I → ℝ)
    (hd : ∀ i, 0 < D i) (hm : ∀ i, Measurement (M i))
    (hc : ∀ i, G.compatible (M i)) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hl : ∑ i, w i * G.loss (M i) ≤ t) :
    plays G t := by
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun i => G.loss (M i)) univ_nonempty
  refine ⟨_,hd i,_,hm i,hc i,le_trans ?_ hl⟩
  have h := sum_le_sum (s:=univ) fun j hj =>
    mul_le_mul_of_nonneg_left (hmin j hj) (hw j)
  rwa [← sum_mul,hs,one_mul] at h

end BoundaryDomains.Effective
