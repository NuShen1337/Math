import Theoretical.Bounds.Rotation.NoPeriod
import Theoretical.Bounds.Density.Powers
import Statement.Bounds.Congruence.CircleData

/-! # Products of two integral-normal reflections -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem local_mirror (h : ∀ i, localAt p (x i)) (hd : localAt p (2/(x ⬝ᵥ x))) :
    rationalAt p (mirror x) := by
  intro i j
  exact (integral_identity p s i j).sub (hd.mul ((h i).mul (h j)))

theorem local_turn (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (hu : ∀ i, localAt p (e i)) (hv : ∀ i, localAt p (w i))
    (hs : suitable p (w ⬝ᵥ w)) : rationalAt p (turn e w) := by
  refine (local_mirror (x:=e+w) (fun j => (hu j).add (hv j)) ?_).mul (local_mirror hu ?_)
  · simp only [add_dotProduct,dotProduct_add,dotProduct_comm w e,he,hw,
      add_zero,zero_add]
    exact hs.2.1
  rw [he,div_one]
  exact ⟨0,2,by norm_num⟩

theorem maximal_angle (hp : p.Prime) (hs : suitable p (w ⬝ᵥ w)) (hy : maximizes p m e y)
    (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) (hk : 0 < k) (hr : turn e w ^ k ∈ level p m s) :
    (1+pulse (turn e w) e k)*(w ⬝ᵥ y)^2 ≤
      (1-pulse (turn e w) e k)*(w ⬝ᵥ w)*(e ⬝ᵥ y)^2 := by
  obtain ⟨z,hz,ht⟩ := hs.2.2
  have hn := no_return hp hz he hw ht hk
  obtain ⟨a,b,h⟩ := plane_power he hw k
  have heq := coordinate_pair he hw h
  have hv : pulse (turn e w) e k = a := plane_value he hw h
  rw [hv] at hn ⊢
  have hl := hy _ hr
  have hu := hy _ (level_transpose hr)
  rw [transpose_pair,heq,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hl
  rw [transpose_pair,transpose_transpose,h,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at hu
  exact large_projection hs.1 hn (plane_size he hw hr.1.1 h) hu hl

end BoundaryDomains.Bounds.Congruence
