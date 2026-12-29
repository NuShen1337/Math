import Theoretical.Inverse.CornerPayment.MatrixCells
import Theoretical.Inverse.CornerPayment.ChargeBound
import Theoretical.Inverse.RewardModel.EntryClosure

/-! # The coefficient-field value bounds every matrix corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

theorem corner_total {g : Fin n → Square d} (hp : Entries F P)
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) (hf : ∀ i, Entries F (g i)) :
    ∑ i, ((g i).rank:ℝ) ≤ strict F G.Adj * P.rank := by
  by_cases h : P.rank=0
  · have hv (i) : (g i).rank = 0 := by
      have he := rank_mul_le_left P (g i)
      rw [hi,h] at he
      omega
    simp [hv,h]
  have h₀ : 0 < P.rank := Nat.pos_of_ne_zero h
  obtain ⟨k,hk,f,hf',hr⟩ := corner_table hp hg hi hf
  have hd : 0 < P.rank*k := by positivity
  have hv : score f ≤ strict F G.Adj := hf'.le_envelope hd
  rw [score,div_le_iff₀ (by positivity),Nat.cast_mul,← mul_assoc] at hv
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ))
  refine le_trans ?_ hv
  rw [Finset.sum_mul,totalRank,Nat.cast_sum]
  exact sum_le_sum fun i _ => by exact_mod_cast hr i

theorem matrix_corner (ht : D.tr = matrixTr d) (hP : IsStarProjection P)
    {g : Fin n → Square d} (hp : Entries F P)
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) (hf : ∀ i, Entries F (g i)) :
    ∑ i, D.tr (g i) ≤ strict F G.Adj * D.tr P := by
  simp only [ht,matrix_tr hP,matrix_tr (hg.proj _),← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (corner_total hp hg hi hf) (by positivity)

end BoundaryDomains.Payment
