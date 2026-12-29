import Statement.Bounds.EdgeValue.TailData
import Theoretical.Bounds.Heights.LogPolynomial

/-! # Identifying the signed coefficient with the product of positive eigenvalues -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem support_size (h : P.IsHermitian) :
    P.rank = (univ.filter fun i => h.eigenvalues i ≠ 0).card := by
  rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]

theorem principal_product (h : P.IsHermitian) :
    tailValue P = ((∏ i ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), h.eigenvalues i : ℝ) : ℂ) := by
  let e := h.eigenvalues
  let u := univ.filter fun i => e i = 0
  let v := univ.filter fun i => e i ≠ 0
  have hr : P.rank = v.card := support_size h
  have hc : u.card + v.card = d := by
    simpa only [card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (p := fun i => e i = 0)
  have hd := LogPotential.coeff_at_nullity h
  change P.charpoly.coeff u.card = (-1 : ℂ)^v.card * ∏ i ∈ v, (e i:ℂ) at hd
  rw [tailValue,hr,show d-v.card=u.card by omega,hd,← mul_assoc,← mul_pow,
    neg_one_mul,neg_neg,one_pow,one_mul,Complex.ofReal_prod]

end BoundaryDomains.Bounds.Capacity
