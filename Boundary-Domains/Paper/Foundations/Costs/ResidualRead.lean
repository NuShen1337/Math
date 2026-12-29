import Theoretical.Foundations.Corners.ResidualVertex
import Paper.Foundations.Costs.ResidualInverse
import Paper.Foundations.Costs.FieldRepair

/-! # Reading a projection table without a change of order or edge tolerance -/

noncomputable section
namespace BoundaryDomains.Residual

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {F : Coeff} {d : ℕ} {z : ℝ}

theorem read_vertex (whole : Bool) (hd : 0 < d) (hz : 0 ≤ z)
    (hw : if whole then z ≤ 1 else z ≤ 1/2) (hf : F = .complex ∨ z = 0)
    {U : Square d} (hu : U ∈ unitary (Square d)) (hc : ∀ i j, F.admits (U i j)) :
    ∃ P L R : Square d, IsProjection P ∧ (∀ i j, F.admits (P i j)) ∧
      ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧ L*corrected U = P ∧ corrected U*R = P ∧
      P.rank + badCount (vertex whole U) z = d := by
  rcases hf with rfl | rfl
  · let : NeZero d := ⟨hd.ne'⟩
    cases whole with
    | true =>
      simp only [↓reduceIte] at hw
      obtain ⟨P,L,R,hp,hL,hR,h₁,h₂,hr⟩ :=
        inverse_cut hu (t:=z/2) (by linarith) (by linarith)
      exact ⟨P,L,R,hp,fun _ _ => trivial,hL,hR,h₁,h₂,by rw [vertex_count _ hz,hr]⟩
    | false =>
      obtain ⟨P,L,R,hp,hL,hR,h₁,h₂,hr⟩ := inverse_cut hu (by simpa using hw) hz
      exact ⟨P,L,R,hp,fun _ _ => trivial,hL,hR,h₁,h₂,hr⟩
  · obtain ⟨P,hp,hf,h₁,h₂,hr⟩ := field_kernel whole hu hc
    exact ⟨P,P,P,hp,hf,hp.norm_le_one,hp.norm_le_one,h₁,h₂,hr⟩

variable [Fintype V]

theorem reflected_loss (E : V → V → Prop) (whole : Bool)
    (hz : 0 ≤ z) (hu : z < 1) {P : Table V d} (hp : Fits F E z P) :
    totalRank P + loss E whole z (fun v => reflect (P v)) = Fintype.card V * d := by
  unfold totalRank loss
  have he : (∑ v, ∑ u, if E u v then
      badCount (corrected (reflect (P u)) * corrected (reflect (P v))) z else 0) = 0 := by
    simp only [fun v => corrected_reflect (hp.proj v)]
    exact violations_zero hp
  rw [he,add_zero,← Finset.sum_add_distrib]
  simp only [fun v => reflected_count whole (hp.proj v) hz hu, Finset.sum_const,
    Finset.card_univ,smul_eq_mul]

theorem read (E : V → V → Prop) (whole : Bool) (hd : 0 < d) (hz : 0 ≤ z)
    (hw : if whole then z ≤ 1 else z ≤ 1/2) (hf : F = .complex ∨ z = 0)
    {U : Table V d} (hu : ∀ v, U v ∈ unitary (Square d)) (hc : ∀ v i j, F.admits (U v i j)) :
    ∃ Q : Table V d, Fits F E z Q ∧
      Fintype.card V * d ≤ totalRank Q + loss E whole z U := by
  choose P L R hp hf' hL hR h₁ h₂ hr using fun v =>
    read_vertex whole hd hz hw hf (hu v) (hc v)
  have hs : totalRank P + ∑ v, badCount (vertex whole (U v)) z = Fintype.card V*d := by
    rw [totalRank,← Finset.sum_add_distrib]
    simp only [hr, Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hcost : violations E P z ≤
      ∑ v, ∑ u, if E u v then badCount (corrected (U u)*corrected (U v)) z else 0 := by
    unfold violations
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
    by_cases he : E u v
    · simp only [he,↓reduceIte]
      have h := badCount_contract (corrected (U u)*corrected (U v)) (hL u) (hR v) hz
      rwa [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂] at h
    · simp [he]
  have hrep : ∃ Q : Table V d, Fits F E z Q ∧ totalRank P ≤ totalRank Q + violations E P z := by
    rcases hf with h|h
    · subst F
      obtain ⟨Q,hq,_,hl⟩ := spectral_repair E P hp hz
      exact ⟨Q,hq,hl⟩
    · subst z
      obtain ⟨Q,hq,_,hl⟩ := field_repair E P hp hf'
      exact ⟨Q,hq,hl⟩
  obtain ⟨Q,hq,hc'⟩ := hrep
  refine ⟨Q,hq,?_⟩
  unfold loss
  omega

end BoundaryDomains.Residual
