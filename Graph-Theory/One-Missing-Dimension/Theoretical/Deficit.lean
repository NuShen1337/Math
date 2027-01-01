import Theoretical.Packing
import Statement.Costs

/-! Directed codimension and rank errors in one finite complex space. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {X Y Z : Submodule ℂ E} {a b : ℕ}

/-- At most `a` dimensions are lost on intersecting the first space with the second. -/
def Loss (X Y : Submodule ℂ E) (a : ℕ) : Prop :=
  finrank ℂ X ≤ finrank ℂ ↥(X ⊓ Y) + a

omit [FiniteDimensional ℂ E] in
theorem Loss.weaken (h : Loss X Y a) (ha : a ≤ b) : Loss X Y b :=
  h.trans (Nat.add_le_add_left ha _)

omit [FiniteDimensional ℂ E] in
theorem loss_of_le (h : X ≤ Y) (a : ℕ) : Loss X Y a := by
  unfold Loss
  rw [inf_eq_left.mpr h]
  exact Nat.le_add_right _ _

theorem Loss.restrict (h : Loss Y Z a) (hxy : X ≤ Y) : Loss X Z a := by
  have ht := finrank_sup_add_finrank_inf_eq X (Y ⊓ Z)
  rw [← inf_assoc, inf_eq_left.mpr hxy] at ht
  have hm := finrank_mono (sup_le hxy (inf_le_left : Y ⊓ Z ≤ Y))
  unfold Loss at *
  omega

theorem Loss.trans (h : Loss X Y a) (k : Loss Y Z b) : Loss X Z (a+b) := by
  have ht := k.restrict (inf_le_right : X ⊓ Y ≤ Y)
  have hm := finrank_mono (inf_le_inf_right Z (inf_le_left : X ⊓ Y ≤ X))
  unfold Loss at *
  omega

theorem Loss.dual (h : Loss X Y a) : Loss Yᗮ Xᗮ a := by
  unfold Loss at *
  rw [inf_comm, inf_orthogonal]
  have := finrank_sup_add_finrank_inf_eq X Y
  have := (X ⊔ Y : Submodule ℂ E).finrank_add_finrank_orthogonal
  have := Y.finrank_add_finrank_orthogonal
  omega

theorem Loss.trim (h : Loss Y Z a) (hx : X ⟂ Z) : Loss X Yᗮ a :=
  h.dual.restrict hx.le

theorem Loss.top (h : finrank ℂ E ≤ finrank ℂ Y + a) : Loss X Y a := by
  have ht := finrank_sup_add_finrank_inf_eq X Y
  have hu := (X ⊔ Y : Submodule ℂ E).finrank_le
  unfold Loss
  omega

omit [FiniteDimensional ℂ E] in
theorem Loss.witness (h : Loss X Y a) :
    ∃ W : Submodule ℂ E, W ≤ X ∧ W ≤ Y ∧ finrank ℂ X ≤ finrank ℂ W + a :=
  ⟨X ⊓ Y, inf_le_left, inf_le_right, h⟩

theorem loss_of_common (h : Z ≤ X) (k : Z ≤ Y) (e : finrank ℂ X ≤ finrank ℂ Z + a) :
    Loss X Y a := e.trans (Nat.add_le_add_right (finrank_mono (le_inf h k)) a)

/-- The cuts need not be transverse. Each is charged only once. -/
theorem trim_family {I : Type} (s : Finset I) (W : I → Submodule ℂ E)
    (h : ∀ i ∈ s, Loss X (W i) a) :
    ∃ T : Submodule ℂ E, T ≤ X ∧ (∀ i ∈ s, T ≤ W i) ∧
      finrank ℂ X ≤ finrank ℂ T + s.card * a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X, le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Y, hy, hys, hd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨T, ht, hw, he⟩ :=
      ((h i (Finset.mem_insert_self _ _)).restrict hy).witness
    refine ⟨T, ht.trans hy, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw
      · exact ht.trans (hys _ hj)
    · rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem dim_map {g : E →ₗ[ℂ] D}
    (h : ∀ x ∈ X, g x = 0 → x = 0) :
    finrank ℂ (X.map g) = finrank ℂ X := by
  rw [← range_domRestrict]
  apply finrank_range_of_inj
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (X.sub_mem x.2 y.2)
  rw [map_sub]
  exact sub_eq_zero.mpr he

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem dim_map_of_injective {g : E →ₗ[ℂ] D} (h : Function.Injective g) (X : Submodule ℂ E) :
    finrank ℂ (X.map g) = finrank ℂ X :=
  dim_map (fun _ _ he => h (he.trans (map_zero g).symm))

omit [FiniteDimensional ℂ E] in
/-- Pull a loss back through an injection restricted to the space in question. -/
theorem Loss.pull {U V : Submodule ℂ D} (h : Loss U V a) (g : E →ₗ[ℂ] D)
    (hi : ∀ x ∈ X, g x = 0 → x = 0) (hx : X.map g ≤ U) :
    Loss X (V.comap g) a := by
  have ht := h.restrict hx
  have he : (X ⊓ V.comap g).map g = X.map g ⊓ V := by
    ext y
    constructor
    · rintro ⟨x,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨x,hy,rfl⟩,hz⟩
    · rintro ⟨⟨x,hy,rfl⟩,hz⟩
      exact ⟨x,⟨hy,hz⟩,rfl⟩
  unfold Loss at *
  rw [dim_map hi, ← he, dim_map (g := g) (X := X ⊓ V.comap g) (fun x hx => hi x hx.1)] at ht
  exact ht

theorem rk_sum (T S : Op E) : rk (T+S) ≤ rk T + rk S := by
  have := finrank_mono (range_add_le T S)
  have := finrank_sup_add_finrank_inf_eq (LinearMap.range T) (LinearMap.range S)
  unfold rk
  omega

omit [FiniteDimensional ℂ E] in
theorem rk_neg (T : Op E) : rk (-T) = rk T := by unfold rk; rw [range_neg]

theorem rk_left (T S : Op E) : rk (T*S) ≤ rk T :=
  finrank_mono (range_comp_le_range S T)

theorem rk_right (T S : Op E) : rk (T*S) ≤ rk S := by
  change finrank ℂ (LinearMap.range (T.comp S)) ≤ _
  rw [range_comp]
  exact finrank_map_le _ _

theorem rk_cut (T : Op E) (h : rk T ≤ a) : Loss X (LinearMap.ker T) a := by
  apply Loss.top
  unfold rk at h
  have := T.finrank_range_add_finrank_ker
  omega

theorem rk_of_kernel {T : Op E} (h : X ≤ LinearMap.ker T)
    (he : finrank ℂ E ≤ finrank ℂ X + a) : rk T ≤ a := by
  have := finrank_mono h
  have := T.finrank_range_add_finrank_ker
  unfold rk
  omega

def Close (T S : Op E) (a : ℕ) := rk (T - S) ≤ a

variable {A B C D' : Op E}

theorem Close.refl (T : Op E) : Close T T 0 := by simp [Close, rk]

omit [FiniteDimensional ℂ E] in
theorem Close.symm (h : Close A B a) : Close B A a := by
  unfold Close at *
  rwa [← neg_sub, rk_neg]

theorem Close.trans (h : Close A B a) (g : Close B C b) : Close A C (a+b) := by
  unfold Close at *
  rw [← sub_add_sub_cancel A B C]
  exact (rk_sum _ _).trans (Nat.add_le_add h g)

omit [FiniteDimensional ℂ E] in
theorem Close.neg (h : Close A B a) : Close (-A) (-B) a := by
  unfold Close at *
  rwa [show -A - -B = -(A-B) by abel, rk_neg]

theorem Close.mul (h : Close A B a) (g : Close C D' b) : Close (A*C) (B*D') (a+b) := by
  unfold Close at *
  rw [show A*C-B*D' = (A-B)*C+B*(C-D') by rw [sub_mul,mul_sub]; abel]
  exact (rk_sum _ _).trans (Nat.add_le_add ((rk_left _ _).trans h) ((rk_right _ _).trans g))

omit [FiniteDimensional ℂ E] in
theorem Close.weaken (h : Close A B a) (ha : a ≤ b) : Close A B b := Nat.le_trans h ha

end Fifteen
end
