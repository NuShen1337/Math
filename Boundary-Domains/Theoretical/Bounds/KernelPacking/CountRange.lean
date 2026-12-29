import Theoretical.Bounds.KernelPacking.ColumnSum

/-! # Dimension counting for the map to b copies of each retained range -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem count_range [Fintype V] {Z : Cells V b k s} {R : Table V s}
    (hL : IsProjection L) (ht : 0 ≤ η) (h : ‖defect G Z * L‖ ≤ η)
    (hr : 0 ≤ r) (he : (Fintype.card V : ℝ)*b*r < 1-k*Real.sqrt η)
    (hR : ∀ i, IsProjection (R i))
    (hc : ∀ i, ‖(1-R i)*spread (part Z L i)*(1-R i)‖ ≤ r) :
    k * L.rank ≤ b * totalRank R := by
  let T : (Fin k → LinearMap.range (toEuclideanLin L)) →ₗ[ℂ]
      (∀ i, Fin b → LinearMap.range (toEuclideanLin (R i))) :=
    { toFun := fun x i j => (toEuclideanLin (R i)).rangeRestrict
        (row Z (fun h => (x h).val) i j)
      map_add' := by
        intro x y
        funext i j
        apply Subtype.ext
        simp [row,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext i j
        apply Subtype.ext
        simp [row,map_smul,Finset.smul_sum] }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hy (i : V) (j : Fin b) := congrArg Subtype.val (congrFun (congrFun hx i) j)
    funext l
    exact Subtype.ext (rows_injective hL ht h hr he hR hc (fun i => fixed_range hL (x i)) hy l)
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [finrank_pi_fintype,rank_image,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,totalRank,← Finset.mul_sum] using hl

theorem score_from_count [Fintype V] {R : Table V s} (hb : 0 < b) (hs : 0 < s)
    (h : k * L.rank ≤ b * totalRank R) :
    (k : ℝ) / b * (L.rank / (s : ℝ)) ≤ score R := by
  have h' : (k : ℝ) * L.rank ≤ (b : ℝ) * totalRank R := by exact_mod_cast h
  rw [score,div_mul_eq_mul_div,← mul_div_assoc]
  field_simp
  simpa only [mul_comm] using h'

end BoundaryDomains.Bounds.Capacity
