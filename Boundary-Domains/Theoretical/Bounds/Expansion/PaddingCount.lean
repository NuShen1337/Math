import Statement.Bounds.Letters.OutputTiles

/-! # Padding by opposite pairs to reach an even square -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem padding (N k : ℕ) (h : 2 ∣ N) :
    ∃ n r : ℕ, 16*k+5 < r ∧ N + (n+1)*2 = r^2 := by
  obtain ⟨a,rfl⟩ := h
  let u := a+16*k+6
  have ha : a < 2*u^2 := by
    have h : a < u := by unfold u;omega
    have h' : u ≤ u^2 := by nlinarith [Nat.mul_le_mul_left u (show 1 ≤ u by omega)]
    omega
  refine ⟨2*u^2-a-1,2*u,by unfold u;omega,?_⟩
  rw [mul_pow]
  omega

theorem padded_size [Fintype V] (G : V → V → Prop) (b k : ℕ) :
    ∃ n r : ℕ, 16*k+5 < r ∧ Fintype.card (Output G b k n) = r^2 := by
  have he : 2 ∣ Fintype.card (Raw G b k) := by
    simp only [Raw,Tag,Fintype.card_prod,Fintype.card_bool]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    exact dvd_mul_left _ _
  obtain ⟨n,r,hr,hn⟩ := padding _ k he
  refine ⟨n,r,hr,?_⟩
  simpa only [Output,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using hn

end BoundaryDomains.Bounds.Capacity
