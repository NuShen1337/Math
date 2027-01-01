import Theoretical.Vectors

/-! Comparison with the original error constants, and the exact reader at zero deficit. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {A B C X Y Z T J : Op E} {a b : ℕ}

theorem Close.add (h : Close A B a) (k : Close X Y b) : Close (A+X) (B+Y) (a+b) := by
  unfold Close at *
  rw [show A+X-(B+Y) = (A-B)+(X-Y) by abel]
  exact (rk_sum _ _).trans (Nat.add_le_add h k)

omit [FiniteDimensional ℂ E] in
theorem close_smul (c : ℂ) (hc : c ≠ 0) : Close (c • A) (c • B) a ↔ Close A B a := by
  unfold Close rk
  rw [← smul_sub, LinearMap.range_smul _ _ hc]

theorem Close.pass (h : Close (T*A) (B*T) a) (k : Close (T*X) (Y*T) b) :
    Close (T*(A*X)) ((B*Y)*T) (a+b) := by
  have hp := h.mul (Close.refl X)
  have hq := (Close.refl B).mul k
  rw [mul_assoc,mul_assoc] at hp
  rw [mul_assoc B Y T]
  exact (hp.trans hq).weaken (by omega)

namespace Panel
variable (P : Panel E)
theorem plus (f g : Seat → ℂ) : P.op f + P.op g = P.op (fun u => f u + g u) := by
  simp only [op,add_smul,Finset.sum_add_distrib]

theorem scale (a : ℂ) (f : Seat → ℂ) : a • P.op f = P.op (fun u => a * f u) := by
  simp only [op,Finset.smul_sum,smul_smul]

theorem single (w : Seat) (a : ℂ) :
    P.op (fun u => if u = w then a else 0) = a • P.proj w := by simp [op]

/-- The factor `B²+B` vanishes both off the four active answers and on the
two negative answers. This is the correct formula for partial signs. -/
theorem projection_formula (p : Prompt) (t : Bool) :
    (1 + pm t • P.sign p 0) * (P.sign p 1 * P.sign p 1 + P.sign p 1) =
      (4 : ℂ) • P.proj (.inl (t,false)) := by
  rw [add_mul, one_mul, smul_mul_assoc,sign,sign,P.mul,P.plus,P.mul,P.scale,P.plus,← P.single]
  congr 1
  funext u
  rcases u with ⟨x,y⟩|u
  · cases t <;> cases x <;> cases y <;> norm_num [valAt,bit,pm]
  · simp [valAt]

end Panel

namespace Reader
variable {δ : ℕ} (M : Reader E δ)

theorem projector (t : Bool) :
    Close (M.C 1 1 * (M.panel (row 0)).proj (.inl (t,false)))
      ((M.panel (row 0)).proj (.inl (!t,false)) * M.C 1 1) (30*δ) := by
  have ha : Close (M.C 1 1 * (1 + pm t • M.R 0 0))
      ((1 + pm (!t) • M.R 0 0) * M.C 1 1) (18*δ) := by
    rw [mul_add,add_mul,mul_one,one_mul, mul_smul_comm, smul_mul_assoc, pm_not,
      neg_smul, ← smul_neg]
    have hm := (close_smul (pm t) (by cases t <;> simp)).mpr M.anti
    exact ((Close.refl _).add hm).weaken (by omega)
  have hb := (M.comm.pass M.comm).add M.comm
  rw [← mul_add, ← add_mul] at hb
  have h := ha.pass hb
  unfold R at h
  rw [Panel.projection_formula, Panel.projection_formula, mul_smul_comm, smul_mul_assoc] at h
  exact ((close_smul (4 : ℂ) (by norm_num)).mp h).weaken (by omega)

theorem original_bounds (t : Bool) :
    (∀ i j, Close (M.R i j) (M.C i j) (4*δ)) ∧
    rk (M.C 1 1 * M.R 0 0 + M.R 0 0 * M.C 1 1) ≤ 36*δ ∧
    rk (M.C 1 1 * M.R 0 1 - M.R 0 1 * M.C 1 1) ≤ 8*δ ∧
    rk (M.C 1 1 * (M.panel (row 0)).proj (.inl (t,false)) -
      (M.panel (row 0)).proj (.inl (!t,false)) * M.C 1 1) ≤ 44*δ := by
  have ha := M.anti.weaken (show 18*δ ≤ 36*δ by omega)
  unfold Close at ha
  rw [sub_neg_eq_add] at ha
  exact ⟨fun i j => (M.swap i j).weaken (by omega), ha,
    M.comm.weaken (by omega), (M.projector t).weaken (by omega)⟩

end Reader

theorem Close.eq (h : Close A B 0) : A = B := by
  obtain ⟨W,_,hw,hd⟩ := h.agree ⊤
  rw [finrank_top,add_zero] at hd
  have ht := Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le hd)
  exact LinearMap.ext (fun x => hw x (ht.symm ▸ mem_top))

theorem Panel.split_axis (P : Panel E) (p : Prompt) {x}
    (h : P.sign p 1 x = x) :
    P.proj (.inl (false,false)) x + P.proj (.inl (true,false)) x = x := by
  have he : (2 : ℂ) • (P.proj (.inl (false,false)) + P.proj (.inl (true,false))) =
      P.sign p 1 * P.sign p 1 + P.sign p 1 := by
    rw [smul_add, ← P.single, ← P.single, P.plus, sign, P.mul, P.plus]
    congr 1
    funext u
    rcases u with ⟨a,b⟩|u
    · cases a <;> cases b <;> norm_num [valAt,bit,pm]
    · simp [valAt]
  have ht := LinearMap.congr_fun he x
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
    Module.End.mul_apply,h,h,← two_smul ℂ x] at ht
  exact smul_right_injective E (by norm_num : (2 : ℂ) ≠ 0) ht

namespace Reader
variable (M : Reader E 0)

theorem at_zero (t : Bool) {x} (hx : x ∈ M.axis t) :
    M.C 1 1 x ∈ M.axis (!t) ∧ ‖M.C 1 1 x‖ = ‖x‖ ∧
      ∀ b, x + pm b • M.C 1 1 x ∈ M.out b := by
  obtain ⟨S,hs,hd,h⟩ := M.good t
  rw [mul_zero,add_zero] at hd
  have he := Submodule.eq_of_le_of_finrank_eq hs (le_antisymm (finrank_mono hs) hd)
  rw [he] at h
  exact h x hx

theorem dimensions : finrank ℂ (M.axis false) = finrank ℂ (M.axis true) := by
  exact le_antisymm (M.axis_bound false) (M.axis_bound true)

theorem output_iff (b : Bool) (x : E) : x ∈ M.out b ↔
    ∃ y ∈ M.axis false, y + pm b • M.C 1 1 y = x := by
  constructor
  · intro hx
    have he : M.C 1 1 x = pm b • x := (M.panel (col 1)).sign_on _ 1 hx
    have hb : M.C 0 1 x = pm false • x := (M.panel (col 1)).sign_on _ 0 hx
    have h₁ : M.R 0 1 x = x := by rw [(M.swap 0 1).eq,hb,pm_pos,one_smul]
    have hp := LinearMap.congr_fun (M.projector false).eq x
    rw [Module.End.mul_apply, Module.End.mul_apply, he, map_smul] at hp
    refine ⟨_,(M.panel (row 0)).proj_mem (.inl (false,false)) x, ?_⟩
    rw [hp,smul_smul,pm_sq,one_smul]
    exact (M.panel (row 0)).split_axis (row 0) h₁
  · rintro ⟨y,hy,rfl⟩
    exact (M.at_zero false hy).2.2 b

theorem exact_reader :
    ∃ U : M.axis false ≃ₗᵢ[ℂ] M.axis true,
      ∀ b x, x ∈ M.out b ↔ ∃ y : M.axis false, (y : E) + pm b • (U y : E) = x := by
  let f := ((M.C 1 1).domRestrict (M.axis false)).codRestrict (M.axis true)
    (fun x => (M.at_zero false x.property).1)
  let g : M.axis false →ₗᵢ[ℂ] M.axis true := ⟨f,fun x => (M.at_zero false x.property).2.1⟩
  have onto : Function.Surjective g := by
    change Function.Surjective g.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact (finrank_range_of_inj g.injective).trans M.dimensions
  refine ⟨LinearIsometryEquiv.ofSurjective g onto,fun b x => ?_⟩
  rw [M.output_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y,hy⟩,he⟩
  · rintro ⟨y,he⟩
    exact ⟨y,y.property,he⟩

end Reader

end Fifteen
end
