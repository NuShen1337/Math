import Paper.Inverse.FiberSum.SumScore
import Theoretical.Inverse.FiberSum.SwapRead

/-! # A fiber table yields one projection per original vertex -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem collapse_table [Fintype V] [Fintype W] (hd : 0 < d) (hz : 0 ≤ z)
    {P : Table (V × W) d} (hp : Fits .complex (fiber G W) z P) :
    ∃ Q : Table V d, Fits .complex G (distortion W*z) Q ∧
      score P ≤ score Q + leakage V W*z := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let A (v : V) : Table W d := fun i => P (v,i)
  have ha (v : V) (i : W) : IsProjection (A v i) := hp.proj _
  have he (v : V) (i j : W) (h : i ≠ j) : ‖A v i*A v j‖ ≤ z :=
    hp.edge _ _ (Or.inr ⟨rfl,h⟩)
  choose Q hq ht using fun v => sum_round hz (A v) (ha v) (he v)
  refine ⟨Q,⟨hq,fun _ _ _ => trivial,fun u v huv => ?_⟩,sum_mass (fun v =>
    row_mass (ha v) (hq v) (ht v))⟩
  exact sum_products (ha u) (fun i j => hp.edge _ _ (Or.inl huv)) (hq v) (ht u) (ht v)

theorem collapse_optimum [Fintype V] (G : V → V → Prop) (W : Type) [Fintype W]
    (hd : 0 < d) (hz : 0 ≤ z) :
    optimum .complex (fiber G W) d z ≤ optimum .complex G d (distortion W*z) + leakage V W*z := by
  obtain ⟨P,hp,he⟩ := optimum_attained .complex (fiber G W) d hz
  obtain ⟨Q,hq,hm⟩ := collapse_table hd hz hp
  rw [← he]
  exact hm.trans (add_le_add hq.le_optimum le_rfl)

end BoundaryDomains.Minimum
