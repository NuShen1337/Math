import Theoretical.Bounds.Rotation.AngleLimit
import Theoretical.Bounds.Density.DirectionsSpan

/-! # Testing each transverse coordinate by a sign change -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem off_direction (hp : p.Prime) (hs : 5 ≤ s) {i j : Fin s} (hij : j ≠ i) :
    ∃ w : Fin s → ℝ, w i = 0 ∧ w j ≠ 0 ∧ (∀ r, localAt p (w r)) ∧ suitable p (w ⬝ᵥ w) := by
  obtain ⟨n,hn⟩ := integer_length hp
  obtain ⟨w,hi,hv,hl⟩ := integer_vector hs i n p
  have hn' : suitable p (w ⬝ᵥ w) := hv.symm ▸ hn
  have hx : ∃ r, w r ≠ 0 := by
    by_contra! h
    have hw : w = 0 := funext h
    have := hn'.1
    simp [hw] at this
  obtain ⟨u,hu⟩ := hx
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  let σ := Equiv.swap j u
  refine ⟨fun k => w (σ k),?_,?_,fun _ => hl _,?_⟩
  · simp [σ,Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hui),hi]
  · simpa [σ] using hu
  have he := Equiv.sum_comp σ (fun k => w k*w k)
  unfold dotProduct
  rw [he]
  exact hn'

theorem maximal_support (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s)
    {i : Fin s} (hy : maximizes p m (basis i) y) : y = (y i) • basis i := by
  funext j
  by_cases h : j = i
  · simp [h,basis]
  obtain ⟨w,hi,hj,hl,hs'⟩ := off_direction hp hs h
  have hw := vanish_transverse hp hm (basis_unit i) ((basis_dot i w).trans hi)
    (basis_local p i) hl hs' hy
  let v := w-(2*w j) • basis j
  have hz : v ⬝ᵥ v = w ⬝ᵥ w := by
    unfold v
    simp only [dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_smul,
      show basis j j = 1 by simp [basis],dotProduct_comm w (basis j),basis_dot,smul_eq_mul]
    ring
  have hv (k) : localAt p (v k) := by
    have h2 : localAt p 2 := ⟨0,2,by norm_num⟩
    exact (hl k).sub ((h2.mul (hl j)).mul (basis_local p j k))
  have ho : basis i ⬝ᵥ v = 0 := by
    rw [basis_dot]
    simp [v,hi,basis,Pi.single_eq_of_ne (Ne.symm h)]
  have he := vanish_transverse hp hm (basis_unit i) ho (basis_local p i) hv
    (by rw [hz]; exact hs') hy
  unfold v at he
  rw [sub_dotProduct,hw,smul_dotProduct,basis_dot,smul_eq_mul,zero_sub,neg_eq_zero] at he
  have := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hj)
  simp [basis,Pi.single_eq_of_ne h,this]

end BoundaryDomains.Bounds.Congruence
