import Theoretical.Foundations.Coefficients.FieldSupport
import Theoretical.Foundations.Costs.OptimalCut
import Theoretical.Foundations.Costs.Penalty

/-! # Simultaneous zero-window repair with coefficients in the original field -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {F : Coeff} {d : ℕ}

theorem trim_many {P : Square d} (hp : IsProjection P) (hc : ∀ i j, F.admits (P i j))
    (B : V → Square d) (hf : ∀ v i j, F.admits (B v i j)) (s : Finset V) :
    ∃ Q : Square d, IsProjection Q ∧ (∀ i j, F.admits (Q i j)) ∧ P*Q = Q ∧
      (∀ v ∈ s, B v * Q = 0) ∧ P.rank ≤ Q.rank + ∑ v ∈ s, (B v).rank := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hp,hc,hp.idem,by simp,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨Q,hq,hc',hs,hz,hr⟩ := ih
    obtain ⟨R,hR,hf',hQR,hvR,hr'⟩ := field_trim hq hc' (hf v)
    refine ⟨R,hR,hf',?_,?_,?_⟩
    · calc
        P*R = P*(Q*R) := by rw [hQR]
        _ = R := by rw [← Matrix.mul_assoc,hs,hQR]
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact hvR
      calc
        B u * R = B u * (Q*R) := by rw [hQR]
        _ = 0 := by rw [← Matrix.mul_assoc,hz u hu,zero_mul]
    · rw [Finset.sum_insert hv]
      omega

variable [Fintype V]

theorem field_repair (E : V → V → Prop) (P : Table V d) (hp : ∀ v, IsProjection (P v))
    (hc : ∀ v i j, F.admits (P v i j)) :
    ∃ Q : Table V d, Fits F E 0 Q ∧ (∀ v, P v * Q v = Q v) ∧
      totalRank P ≤ totalRank Q + violations E P 0 := by
  let B := fun u v => if E u v then P u * P v else 0
  have hf : ∀ u v i j, F.admits (B u v i j) := by
    intro u v i j
    unfold B
    split
    · exact Coeff.product (hc u) (hc v) i j
    · exact F.zero
  choose Q hq hf' hsub hzero hcost using fun v =>
    trim_many (hp v) (hc v) (fun u => B u v) (fun u => hf u v) Finset.univ
  refine ⟨Q,⟨hq,hf',?_⟩,hsub,?_⟩
  · intro u v he
    have h := hzero v u (Finset.mem_univ u)
    simp only [B,he,↓reduceIte,Matrix.mul_assoc,hsub] at h
    rw [← (hp u).reverse (hq u) (hsub u),Matrix.mul_assoc,h,mul_zero,norm_zero]
  · unfold totalRank violations
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => (hcost v).trans ?_
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro u _
    by_cases he : E u v
    · simp [B,he,badCount_at_zero]
    · simp [B,he]

theorem strict_rank_penalty (F : Coeff) (E : V → V → Prop) (d : ℕ) :
    IsGreatest {s : ℝ | ∃ P : Table V d, (∀ v, IsProjection (P v)) ∧
       (∀ v i j, F.admits (P v i j)) ∧
       score P - (violations E P 0 : ℝ)/d = s} (optimum F E d 0) := by
  constructor
  · obtain ⟨P,hp,he⟩ := optimum_attained F E d (le_refl 0)
    exact ⟨P,hp.proj,hp.coeff,by simp [violations_zero hp,he]⟩
  · rintro _ ⟨P,hp,hc,rfl⟩
    obtain ⟨Q,hq,_,hr⟩ := field_repair E P hp hc
    refine le_trans ?_ hq.le_optimum
    rw [score,score,sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)

end BoundaryDomains
