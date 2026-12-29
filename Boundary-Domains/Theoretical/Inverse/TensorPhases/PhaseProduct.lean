import Theoretical.Inverse.TensorPhases.TensorWord
import Theoretical.Inverse.TensorPhases.PhaseSplit

/-! # Coprime periods multiply while the scalar phase remains arbitrary -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem available_mul {d e : ℕ} (hc : Nat.Coprime m n)
    (h₁ : available p m d) (h₂ : available p n e) : available p (m*n) (d*e) := by
  intro ξ hξ
  obtain ⟨x,y,hx,hy,rfl⟩ := split_phase hc ξ hξ
  exact (h₁ x hx).tensor (h₂ y hy)

theorem available_prod {I : Type} (s : Finset I) (m d : I → ℕ)
    (hc : Set.Pairwise (s : Set I) (fun i j => Nat.Coprime (m i) (m j)))
    (h : ∀ i ∈ s, available p (m i) (d i)) :
    available p (∏ i ∈ s, m i) (∏ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    intro ξ hξ
    rw [pow_one] at hξ
    rw [hξ]
    exact neutral p one_pos
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    refine available_mul ?_ (h i (mem_insert_self ..)) (ih ?_ ?_)
    · exact Nat.Coprime.prod_right fun j hj =>
        hc (mem_insert_self ..) (mem_insert_of_mem hj) (fun he => hi (he.symm ▸ hj))
    · exact fun a ha b hb he => hc (mem_insert_of_mem ha) (mem_insert_of_mem hb) he
    · exact fun j hj => h j (mem_insert_of_mem hj)

end BoundaryDomains.Phase
