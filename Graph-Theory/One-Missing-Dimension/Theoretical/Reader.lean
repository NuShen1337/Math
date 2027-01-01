import Theoretical.Panel

/-! Nine changes of context and a simultaneous domain for both output signs. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace Reader
variable {δ : ℕ} (M : Reader E δ)

/-- The two products use different copies of the middle observable.
The last replacement is necessary even after the other eight. -/
theorem anti : Close (M.C 1 1 * M.R 0 0) (-(M.R 0 0 * M.C 1 1)) (18*δ) := by
  let Y := (M.R 0 1 * M.R 2 1) * (M.R 2 0 * M.R 1 0)
  have h₁ : Close Y (M.C 1 1 * M.R 0 0) (10*δ) := by
    have h := ((M.swap 0 1).mul (M.swap 2 1)).mul ((M.swap 2 0).mul (M.swap 1 0))
    rw [M.cmul 1 0 2 1 (by decide), M.cmul 0 2 1 0 (by decide)] at h
    exact (h.trans ((Close.refl _).mul (M.swap 0 0).symm)).weaken (by omega)
  have h₂ : Close Y (-(M.R 0 0 * M.R 1 1)) (6*δ) := by
    have k := M.swap 2 2
    have hf := ((M.swap 0 2).symm.mul (M.swap 1 2).symm).neg
    rw [M.cmul_last, neg_neg] at hf
    have g := ((Close.refl (M.R 0 1)).mul (k.trans hf)).mul (Close.refl (M.R 1 0))
    rw [mul_neg, neg_mul, ← mul_assoc, M.rmul 0 1 2 0 (by decide), mul_assoc (M.R 0 0),
      M.rmul 1 2 0 1 (by decide)] at g
    dsimp [Y]
    rw [← mul_assoc, mul_assoc (M.R 0 1), M.rmul 2 1 0 2 (by decide)]
    exact g.weaken (by omega)
  exact (h₁.symm.trans (h₂.trans ((Close.refl _).mul (M.swap 1 1)).neg)).weaken (by omega)

theorem comm : Close (M.C 1 1 * M.R 0 1) (M.R 0 1 * M.C 1 1) (4*δ) := by
  have ht := (Close.refl (M.C 1 1)).mul (M.swap 0 1)
  rw [show M.C 1 1 * M.C 0 1 = M.C 0 1 * M.C 1 1 from
    (M.panel (col 1)).commute _ _ _] at ht
  exact (ht.trans ((M.swap 0 1).symm.mul (Close.refl _))).weaken (by omega)

def axis (t : Bool) := (M.panel (row 0)).W (.inl (t,false))
def out (b : Bool) := (M.panel (col 1)).W (.inl (false,b))

theorem into_axis (t : Bool) (x : E) (hx : x ∈ M.axis t)
    (ha : (M.C 1 1 * M.R 0 0) x = -(M.R 0 0 * M.C 1 1) x)
    (hb : (M.C 1 1 * M.R 0 1) x = (M.R 0 1 * M.C 1 1) x) :
    M.C 1 1 x ∈ M.axis (!t) := by
  have hA : M.R 0 0 x = pm t • x := (M.panel (row 0)).sign_on _ 0 hx
  have hB : M.R 0 1 x = pm false • x := (M.panel (row 0)).sign_on _ 1 hx
  rw [Module.End.mul_apply, Module.End.mul_apply, hA, map_smul] at ha
  rw [Module.End.mul_apply, Module.End.mul_apply, hB, map_smul] at hb
  apply (M.panel (row 0)).joint (row 0)
  · rw [pm_not, neg_smul, ha, neg_neg]
    rfl
  · exact hb.symm

theorem into_outputs (x : E) (h : M.C 0 1 x = x) (b : Bool) :
    x + pm b • M.C 1 1 x ∈ M.out b := by
  have hB : M.C 0 1 (M.C 1 1 x) = M.C 1 1 x := by
    have he : M.C 0 1 * M.C 1 1 = M.C 1 1 * M.C 0 1 := (M.panel (col 1)).commute _ _ _
    rw [← Module.End.mul_apply, he, Module.End.mul_apply, h]
  have hE : M.C 1 1 (M.C 1 1 x) = x := by
    have he : M.C 1 1 * M.C 1 1 = M.C 0 1 * M.C 0 1 := (M.panel (col 1)).sq_eq _ _ _
    rw [← Module.End.mul_apply, he, Module.End.mul_apply, h, h]
  apply (M.panel (col 1)).joint (col 1)
  · change M.C 0 1 _ = _
    rw [map_add, map_smul, h, hB, pm_pos, one_smul]
  · change M.C 1 1 _ = _
    rw [map_add, map_smul, hE, smul_add, smul_smul, pm_sq, one_smul, add_comm]

theorem norm_middle (x : E) (h : M.C 0 1 x = x) : ‖M.C 1 1 x‖ = ‖x‖ := by
  have h₁ := M.into_outputs x h false
  have h₂ := M.into_outputs x h true
  have hp : M.out false ⟂ M.out true := (M.panel (col 1)).pair (by decide)
  have ht := congrArg (RCLike.re : ℂ → ℝ) (hp.inner_eq h₁ h₂)
  simp only [pm_pos, pm_neg, one_smul, neg_smul, ← sub_eq_add_neg, inner_add_left,
    inner_sub_right, map_add, map_sub, map_zero, inner_self_eq_norm_sq] at ht
  rw [inner_re_symm (𝕜 := ℂ) _ x] at ht
  nlinarith [norm_nonneg x, norm_nonneg (M.C 1 1 x)]

end Reader

theorem Close.agree {A B : Op E} {a} (h : Close A B a) (X : Submodule ℂ E) :
    ∃ T : Submodule ℂ E, T ≤ X ∧ (∀ x ∈ T, A x = B x) ∧
      finrank ℂ X ≤ finrank ℂ T + a := by
  obtain ⟨T,ht,hk,hd⟩ := (rk_cut (X := X) (A - B) h).witness
  exact ⟨T,ht,fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hk hx)),hd⟩

namespace Reader
variable {δ : ℕ} (M : Reader E δ)

/-- A single subspace works for the two original outputs. -/
theorem good (t : Bool) :
    ∃ T : Submodule ℂ E, T ≤ M.axis t ∧ finrank ℂ (M.axis t) ≤ finrank ℂ T + 24*δ ∧
      ∀ x ∈ T, M.C 1 1 x ∈ M.axis (!t) ∧ ‖M.C 1 1 x‖ = ‖x‖ ∧
        ∀ b, x + pm b • M.C 1 1 x ∈ M.out b := by
  obtain ⟨S,hs,ha,ds⟩ := M.anti.agree (M.axis t)
  obtain ⟨U,hu,hb,du⟩ := M.comm.agree S
  obtain ⟨T,ht,hc,dt⟩ := (M.swap 0 1).agree U
  have he := ht.trans (hu.trans hs)
  refine ⟨T,he,by omega,fun x hx => ?_⟩
  have hy : M.C 0 1 x = x := by
    rw [← hc x hx]
    have hj : M.R 0 1 x = pm false • x :=
      (M.panel (row 0)).sign_on _ 1 (u := (t,false)) (he hx)
    simpa using hj
  exact ⟨M.into_axis t x (he hx) (ha x (hu (ht hx))) (hb x (ht hx)),
    M.norm_middle x hy, M.into_outputs x hy⟩

theorem axis_bound (t : Bool) :
    finrank ℂ (M.axis t) ≤ finrank ℂ (M.axis (!t)) + 46*δ := by
  obtain ⟨T,_,hd,h⟩ := M.good t
  have hi : T.map (M.C 1 1) ≤ M.axis (!t) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).1
  have he := finrank_mono hi
  rw [dim_map (g := M.C 1 1) (fun x hx hzero => norm_eq_zero.mp
    (by rw [← (h x hx).2.1, hzero, norm_zero]))] at he
  omega

end Reader

end Fifteen
end
