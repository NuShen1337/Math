import Theoretical.Bounds.LocalRing.RingClosure

/-! # A positive power returns to the prescribed congruence class -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem cross_integer (hp : 0 < p) {i j : ℕ} {x y : ℤ}
    (ha : a*(p:ℝ)^i = x) (hb : b*(p:ℝ)^j = y)
    (hd : (m:ℤ) ∣ x*(p:ℤ)^j-y*(p:ℤ)^i) : multiple p m (a-b) := by
  obtain ⟨z,hz⟩ := hd
  have ht : (a-b)*(p:ℝ)^(i+j) = (m:ℝ)*z := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) hz
    push_cast at h
    rw [← h,← ha,← hb,pow_add]
    ring
  refine ⟨(z:ℝ)/(p:ℝ)^(i+j),⟨i+j,z,div_mul_cancel₀ _ (by positivity)⟩,?_⟩
  rw [← mul_div_assoc,eq_div_iff (by positivity),ht]

theorem two_powers (hp : 0 < p) (hm : 0 < m) (ha : rationalAt p A) :
    ∃ i j : ℕ, i < j ∧ vanishes p m (A^j-A^i) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hk (n : ℕ) (i j : Fin s) : localAt p ((A^n) i j) := ha.power n i j
  unfold localAt at hk
  choose k z ht using hk
  let f (n : ℕ) (i j : Fin s) : ZMod m × ZMod m :=
    (z n i j, ((p:ℤ)^(k n i j):ℤ))
  have existsPair : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨x,y,hne,h⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨x,y,hlt,h⟩
    exact ⟨y,x,hlt,h.symm⟩
  obtain ⟨i,j,he,hf⟩ := existsPair
  refine ⟨i,j,he,?_⟩
  intro u v
  refine cross_integer hp (ht j u v) (ht i u v) ?_
  have h := congrFun (congrFun hf u) v
  simp only [f,Prod.mk.injEq] at h
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [Int.cast_mul,Int.cast_mul,h.1,h.2]

theorem return_power (hp : 0 < p) (hm : 0 < m) (ha : rationalAt p A) (ho : Aᵀ*A = 1) :
    ∃ n : ℕ, 0 < n ∧ A^n ∈ level p m s := by
  have hrot (n : ℕ) : ((A^2)^n)ᵀ*(A^2)^n = 1 ∧ ((A^2)^n).det = 1 := by
    have hd := congrArg Matrix.det ho
    rw [det_mul,det_transpose,det_one] at hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (((A^2)^n)ᵀ),
        ih.1,one_mul,det_mul,ih.2,one_mul,sq A,transpose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Aᵀ A A,ho,one_mul,ho,det_mul,hd]
      exact ⟨rfl,rfl⟩
  obtain ⟨i,j,hij,hv⟩ := two_powers hp hm (ha.power 2)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have h : 0 < d := by omega
  refine ⟨2*d,by omega,?_⟩
  rw [pow_mul]
  refine ⟨hrot d,(ha.power 2).power d,?_⟩
  have hq : rationalAt p ((A^2)^i)ᵀ := fun u v => (ha.power 2).power i v u
  have hh := hv.mul hq
  rw [add_comm i d,pow_add,sub_mul,Matrix.mul_assoc,
    mul_eq_one_comm.mp (hrot i).1,mul_one] at hh
  exact hh

end BoundaryDomains.Bounds.Congruence
