import Theoretical.Foundations.GameRepair.RecoveryStep

/-! # Adjoining the unchanged first answer -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable {s : Finset I} {i : I} {M N L : Table I d}

theorem Recovery.prepend (hr : Recovery s N L ε) (hM : Controlled (insert i s) M z)
    (hx : ∀ j ∈ s, ImageOf (M i) (M j) (N j) z) (hi : i ∉ s) (he : 0 ≤ ε) :
    ∃ R : Table I d, Recovery (insert i s) M R (z^2+ε) := by
  let R : Table I d := fun j => if j = i then M i else L j
  have h₀ : R i = M i := by simp only [R,↓reduceIte]
  have h₁ (j) (hj : j ∈ s) : R j = L j := by
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp only [R,hn,↓reduceIte]
  have hp := hM.proj i (mem_insert_self _ _)
  refine ⟨R,⟨?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rwa [h₀]
    · rw [h₁ j hj]
      exact hr.proj _ hj
  · intro j hj k hk hjk
    rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hk with rfl|hks
    · exact (hjk rfl).elim
    · rw [h₀,h₁ k hks,hr.disjoint hx k hks]
    · rw [h₁ j hjs,h₀]
      have ht := congrArg Matrix.conjTranspose (hr.disjoint hx j hjs)
      rwa [conjTranspose_mul,(hr.proj j hjs).hermitian,hp.hermitian,conjTranspose_zero] at ht
    · rw [h₁ j hjs,h₁ k hks,hr.orth _ hjs _ hks hjk]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [h₀]
    · rw [h₁ j hj,hr.ranks _ hj,(hx j hj).ranks]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [h₀,Matrix.sub_mul,Matrix.one_mul,hp.idem,sub_self,norm_zero]
      nlinarith [sq_nonneg z]
    · rw [h₁ j hj]
      exact hr.extend_cost hM hx j hj
  · intro A hA j hj
    have ha := hA i (mem_insert_self _ _)
    rcases mem_insert.mp hj with rfl|hj
    · rwa [h₀]
    · rw [h₁ j hj]
      exact hr.span A (fun k hk => (hx k hk).killed ha (hA k (mem_insert_of_mem hk))) j hj

end BoundaryDomains.Saturation
