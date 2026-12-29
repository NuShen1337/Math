import Theoretical.Bounds.KernelCut.MatrixCut

/-! # The small spectral space gives a packing with a uniform edge bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem soft_subspace [Fintype V] [Nonempty V] {Z : Cells V b k s}
    (hb : 0 < b) (hs : 0 < s) (ht : 0 ≤ η) (hk : (k : ℝ)*Real.sqrt η < 1/2)
    (hL : IsProjection L) (h : ‖defect G Z * L‖ ≤ η) :
    ∃ R : Table V s, Fits .complex G (4*(Fintype.card V : ℝ)*b^2*k*Real.sqrt η) R ∧
      (k : ℝ)/b * (L.rank / (s : ℝ)) ≤ score R := by
  let r := 1/(4*(Fintype.card V : ℝ)*b)
  have hr : 0 < r := by unfold r;positivity
  choose R X hR hc he hx using fun i => cut_range (part Z L i) hr
  have ha : (Fintype.card V : ℝ)*b*r < 1-k*Real.sqrt η := by
    have hh : (Fintype.card V : ℝ)*b*r = 1/4 := by unfold r;field_simp
    linarith
  refine ⟨R,⟨hR,fun _ _ _ => trivial,?_⟩,
    score_from_count hb hs (count_range hL ht h hr.le ha hR hc)⟩
  intro i j hij
  refine (retained_norm (hR i) (hR j) (he i) (he j) (hx i) (hx j)
    (Real.sqrt_nonneg _) (part_cross hL ht h hij)).trans (le_of_eq ?_)
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,r,one_div,inv_inv]
  ring

end BoundaryDomains.Bounds.Capacity
