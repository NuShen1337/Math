import Statement.Inverse.Construction.TraceSupportData
import Paper.Inverse.Limits.SupportEstimate
import Theoretical.Inverse.Orders.ThresholdSequence

/-! # A trace estimate for every test of an optimizing tuple -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V J : Type*} {d : ℕ} {z t : ℝ} {A P Q R : Square d}

variable [Fintype J] {L : J → Expr V} {X : Table V d} {Y : J → Square d}

theorem threshold_range (A : Square d) (ht : 0 ≤ t) :
    ∃ P : Square d, IsProjection P ∧ P.rank = badCount A t ∧ ‖A*(1-P)‖ ≤ t := by
  obtain ⟨B,hb,he⟩ := (best_correction A ht).1
  obtain ⟨P,_,hp,_,_,h₁,_,hr⟩ := Factor.range_matrix (F:=.complex)
    (A:=Bᴴ) (fun _ _ => trivial)
  rw [rank_conjTranspose,he] at hr
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [conjTranspose_mul,hp.hermitian,conjTranspose_conjTranspose] at h₂
  have h₃ : A*(1-P) = (A-B)*(1-P) := by
    rw [Matrix.sub_mul,Matrix.mul_sub B,Matrix.mul_one,h₂,sub_self,sub_zero]
  refine ⟨P,hp,hr,?_⟩
  rw [h₃]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Residual.complement hp).norm_le_one).trans hb)

theorem threshold_mass (L : J → Expr V) (X : Table V d) (ht : 0 ≤ t) :
    ∃ P : J → Square d, (∀ i, IsProjection (P i)) ∧
      (∀ i, ‖eval X (L i)*(1-P i)‖ ≤ t) ∧
      supportMass P = (numerator L t X:ℝ)/d := by
  choose P hp hr he using fun i => threshold_range (eval X (L i)) ht
  exact ⟨P,hp,he,by simp only [supportMass,hr,← Finset.sum_div,numerator,Nat.cast_sum]⟩

theorem total_charge (L : J → Expr V) (hx : Feasible .complex X)
    (Y : J → Square d) (t : ℝ) (hd : 0 < d) :
    (∑ i, (t^2*((Y i).rank:ℝ)/d + hsSquare (eval X (L i)*(1-Y i)) -
      t^2*((badCount (eval X (L i)) t):ℝ)/d)) ≤
      t^2 * supportMass Y + ∑ i, hsSquare (eval X (L i)*(1-Y i)) -
        t^2 * best .complex L t := by
  have hb := mul_le_mul_of_nonneg_left
    ((best_le .complex L t hd).trans (price_le L t hx)) (sq_nonneg t)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_div_assoc,
    ← Finset.mul_sum,supportMass]
  rw [numerator,Nat.cast_sum,Finset.sum_div] at hb
  exact sub_le_sub_left hb _

theorem mass_bound (L : J → Expr V) (hx : Feasible .complex X)
    (hp : ∀ i, IsProjection (Y i)) (ht : 0 < t) (hd : 0 < d) :
    t^2 * best .complex L t ≤
      t^2 * supportMass Y + ∑ i, hsSquare (eval X (L i)*(1-Y i)) := by
  apply sub_nonneg.mp
  apply le_trans _ (total_charge L hx Y t hd)
  refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr ?_
  rw [mul_div_assoc,mul_div_assoc]
  exact subspace_cost _ (hp _) ht

theorem annihilator_bound (L : J → Expr V) (hx : Feasible .complex X)
    (hp : ∀ i, IsProjection (Y i)) (ht : 0 < t) (hd : 0 < d)
    (j : J) {B : Square d} {c : ℝ} (hc : ‖B‖ ≤ c) :
    t^2 * hsSquare (Y j * B) ≤
      2*c^2 * (t^2 * supportMass Y + ∑ i, hsSquare (eval X (L i)*(1-Y i)) -
        t^2 * best .complex L t) + 2*hsSquare (eval X (L j)*B) := by
  apply (product_charge _ _ (hp j) ht hc).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (total_charge L hx Y t hd)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply Finset.single_le_sum (f:=fun i => (t^2*((Y i).rank:ℝ)/d +
    hsSquare (eval X (L i)*(1-Y i)) - t^2*((badCount (eval X (L i)) t):ℝ)/d)) _ (Finset.mem_univ j)
  intro i _
  rw [mul_div_assoc,mul_div_assoc]
  exact sub_nonneg.mpr (subspace_cost _ (hp _) ht)

end BoundaryDomains.Program
