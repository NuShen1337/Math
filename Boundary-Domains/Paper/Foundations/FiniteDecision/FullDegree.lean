import Statement.Foundations.FiniteDecision.ElevenData
import Paper.Inverse.Period.AxisSimilarity
import Paper.Inverse.Period.Saturation
import Paper.Inverse.SharedScore.GlobalCap

/-! # Full control at the exact score -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}

theorem zero_control {P : Table (Node L) d} {X : Table J d}
    (hp : Fits F (sharpEdge L) 0 (Sum.elim P X)) (hd : 0 < d) (hdiv : 11 ∣ d)
    (hs : globalQuota L ≤ score (Sum.elim P X ∘ globalName L)) : globalLoss L P = 0 := by
  obtain ⟨k,rfl⟩ := hdiv
  rw [score,le_div_iff₀ (by exact_mod_cast hd)] at hs
  have ha : globalQuota L * (11*k) ≤ totalRank (Sum.elim P X ∘ globalName L) := by
    exact_mod_cast hs
  have ht := global_account hp le_rfl (by norm_num)
  omega

theorem eleven_dvd (hd : 0 < d)
    (h : globalQuota L ≤ optimum F (globalEdge L) d 0) : 11 ∣ d := by
  obtain ⟨P,X,hp,he⟩ := global_optimum F L d (le_refl 0)
  let Q i := amplify 11 (P i)
  let Y j := amplify 11 (X j)
  have eq : Sum.elim Q Y = fun i => amplify 11 (Sum.elim P X i) := by
    funext i
    cases i <;> rfl
  have ht : Fits F (sharpEdge L) 0 (Sum.elim Q Y) := by rw [eq]; exact hp.amplified _
  have hv : score (Sum.elim Q Y ∘ globalName L) = score (Sum.elim P X ∘ globalName L) := by
    rw [eq]
    exact amplify_score (copy_fits hp (globalName L)) (by decide : 0 < 11)
  have hz := zero_control ht (by positivity) (dvd_mul_left _ _) (h.trans_eq (hv.trans he).symm)
  rw [scaled_global_loss (P := P) (k := 11) rfl (fun i => amplify_rank _ (hp.proj (.inl i)))] at hz
  exact full_eleven (sharp_control hp) (marks_full (sharp_control hp) (by omega))

end BoundaryDomains.FiniteTest
