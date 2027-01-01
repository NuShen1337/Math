import Theoretical.Reader

/-! Orthogonal coordinates, a common repair of all axes, and changes of basis. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- All axes have the same coordinate space `D`. -/
structure Frame (D E : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : Axis → D →ₗᵢ[ℂ] E
  pair : Pairwise (fun i j => LinearMap.range (J i).toLinearMap ⟂ LinearMap.range (J j).toLinearMap)
  full : (⨆ i, LinearMap.range (J i).toLinearMap) = ⊤

namespace Frame
variable (L : Frame D E)

def block (i : Axis) := LinearMap.range (L.J i).toLinearMap
def coord (i : Axis) := (L.J i).toLinearMap.adjoint

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem orth {i j} (h : i ≠ j) : L.block i ⟂ L.block j := L.pair h

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem mem (i : Axis) (x) : L.J i x ∈ L.block i := ⟨x,rfl⟩

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem dim (i : Axis) : finrank ℂ (L.block i) = finrank ℂ D :=
  finrank_range_of_inj (L.J i).injective

theorem inner (i : Axis) (x : D) (z : E) :
    ⟪L.J i x,z⟫_ℂ = ⟪x,L.coord i z⟫_ℂ :=
  (adjoint_inner_right _ _ _).symm

@[simp] theorem coord_J (i : Axis) (x) : L.coord i (L.J i x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [← L.inner, (L.J i).inner_map_map]

theorem reassemble {i : Axis} {z : E} (h : z ∈ L.block i) : L.J i (L.coord i z) = z := by
  obtain ⟨x,rfl⟩ := h
  exact congrArg (L.J i) (L.coord_J i x)

theorem orth_iff (i) (z) : z ∈ (L.block i)ᗮ ↔ L.coord i z = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right, ← L.inner, h _ (L.mem i y)]
  · rintro h _ ⟨x,rfl⟩
    change ⟪L.J i x,z⟫_ℂ = 0
    rw [L.inner, h, inner_zero_right]

theorem coord_ne {i j : Axis} (h : i ≠ j) (x) : L.coord i (L.J j x) = 0 :=
  (L.orth_iff _ _).mp ((L.orth h).ge (L.mem j x))

theorem coord_eq (i j : Axis) (x) : L.coord i (L.J j x) = if i = j then x else 0 := by
  split
  · subst j; exact L.coord_J i x
  · exact L.coord_ne (by assumption) x

theorem ext {x y : E} (h : ∀ i, L.coord i x = L.coord i y) : x = y := by
  have h0 (i) : x - y ∈ (L.block i)ᗮ :=
    (L.orth_iff _ _).mpr (by rw [map_sub, h i, sub_self])
  have ht : x - y ∈ ⨆ i, L.block i := by unfold block; rw [L.full]; exact mem_top
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  exact Submodule.iSup_induction L.block (motive := fun z => ⟪z, x-y⟫_ℂ = 0) ht
    (fun i z hz => (Submodule.mem_orthogonal _ _).mp (h0 i) z hz)
    (inner_zero_left _) (fun z w hz hw => by rw [inner_add_left,hz,hw,add_zero])

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem image_range (V : Axis → Iso D) (i) :
    LinearMap.range ((L.J i).comp (V i).toLinearIsometry).toLinearMap = L.block i := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact L.mem i (V i x)
  · rintro ⟨x,rfl⟩
    exact ⟨(V i).symm x, congrArg (L.J i) ((V i).apply_symm_apply x)⟩

def gauge (V : Axis → Iso D) : Frame D E where
  J i := (L.J i).comp (V i).toLinearIsometry
  pair := by
    intro i j hij
    rw [L.image_range, L.image_range]
    exact L.orth hij
  full := by simp_rw [L.image_range]; exact L.full

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
@[simp] theorem gauge_block (V : Axis → Iso D) (i) :
    (L.gauge V).block i = L.block i := L.image_range V i

end Frame

open PackingToRank (dim_iSup_ortho dim_blocks dim_sup_ortho exists_piece)

/-- Enlarge prescribed mutually orthogonal pieces without moving any of them. -/
theorem enlarge {d : ℕ} (he : finrank ℂ E = 15*d) (K : Axis → Submodule ℂ E)
    (hp : Pairwise (fun i j => K i ⟂ K j)) (hk : ∀ i, finrank ℂ (K i) ≤ d) (s : Finset Axis) :
    ∃ W : Axis → Submodule ℂ E, Pairwise (fun i j => W i ⟂ W j) ∧
      (∀ i, K i ≤ W i) ∧ (∀ i, finrank ℂ (W i) ≤ d) ∧ ∀ i ∈ s, finrank ℂ (W i) = d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K,hp,fun _ => le_rfl,hk,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W,hw,hle,hb,hf⟩ := ih
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hb j)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hsum
    have hrem := (⨆ j, W j).finrank_add_finrank_orthogonal
    rw [dim_iSup_ortho hw, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hrem
    obtain ⟨T,ht,dt⟩ := exists_piece (⨆ j, W j)ᗮ (r := d - finrank ℂ (W i)) (by omega)
    have ho (j) : T ⟂ W j := (isOrtho_iff_le.mpr ht).mono_right (le_iSup W j)
    have hd : finrank ℂ ↥(T ⊔ W i) = d := by rw [dim_sup_ortho (ho i),dt,Nat.sub_add_cancel (hb i)]
    refine ⟨Function.update W i (T ⊔ W i), ?_, ?_, ?_, ?_⟩
    · intro j k hjk
      by_cases hji : j = i
      · subst j
        rw [Function.update_self, Function.update_of_ne hjk.symm, isOrtho_sup_left]
        exact ⟨ho _, hw hjk⟩
      rw [Function.update_of_ne hji]
      by_cases hki : k = i
      · subst k
        rw [Function.update_self, isOrtho_sup_right]
        exact ⟨(ho _).symm, hw hjk⟩
      rw [Function.update_of_ne hki]
      exact hw hjk
    · intro j
      by_cases hji : j = i
      · subst j; rw [Function.update_self]; exact (hle _).trans le_sup_right
      rw [Function.update_of_ne hji]
      exact hle _
    · intro j
      by_cases hji : j = i
      · subst j; rw [Function.update_self,hd]
      rw [Function.update_of_ne hji]
      exact hb _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self,hd]
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hf _ hj

theorem complete_frame (he : finrank ℂ E = 15*finrank ℂ D) (K : Axis → Submodule ℂ E)
    (hp : Pairwise (fun i j => K i ⟂ K j)) (hk : ∀ i, finrank ℂ (K i) ≤ finrank ℂ D) :
    ∃ L : Frame D E, ∀ i, K i ≤ L.block i := by
  obtain ⟨W,hw,hle,_,hd⟩ := enlarge he K hp hk Finset.univ
  have hr i := hd i (Finset.mem_univ _)
  let V (i) := (stdOrthonormalBasis ℂ D).equiv (stdOrthonormalBasis ℂ (W i)) (finCongr (hr i).symm)
  let J i := (W i).subtypeₗᵢ.comp (V i).toLinearIsometry
  have hj i : LinearMap.range (J i).toLinearMap = W i := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (V i y).property
    · intro hx
      exact ⟨(V i).symm ⟨x,hx⟩, congrArg Subtype.val ((V i).apply_symm_apply ⟨x,hx⟩)⟩
  have ht : (⨆ i, W i) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [dim_blocks hw hr, Fintype.card_fin, he]
  refine ⟨⟨J,by simp_rw [hj]; exact hw,by simp_rw [hj]; exact ht⟩,fun i => ?_⟩
  change K i ≤ LinearMap.range (J i).toLinearMap
  rw [hj]
  exact hle _

theorem fresh_frame (he : finrank ℂ E = 15*finrank ℂ D) : Nonempty (Frame D E) := by
  obtain ⟨L,_⟩ := complete_frame he (fun _ => ⊥) (by intro i j _; simp) (by simp)
  exact ⟨L⟩

theorem private_frame (he : finrank ℂ E = 15*finrank ℂ D)
    (T : Submodule ℂ E) (ht : finrank ℂ T = finrank ℂ D) : ∃ L : Frame D E, L.block 0 = T := by
  let K (i : Axis) := if i = 0 then T else ⊥
  have hp : Pairwise (fun i j => K i ⟂ K j) := by
    intro i j hij
    by_cases hi : i = 0
    · subst i; simp [K,Ne.symm hij]
    · simp [K,hi]
  obtain ⟨L,h⟩ := complete_frame he K hp
    (fun i => (finrank_mono (show K i ≤ T by unfold K; split <;> simp)).trans_eq ht)
  exact ⟨L,(Submodule.eq_of_le_of_finrank_eq (show T ≤ L.block 0 from h 0)
    (ht.trans (L.dim _).symm)).symm⟩

theorem repair (he : finrank ℂ E = 15*finrank ℂ D) (W : Axis → Submodule ℂ E)
    (hp : Pairwise (fun i j => W i ⟂ W j)) {a : ℕ} (h : ∀ i,
      finrank ℂ D ≤ finrank ℂ (W i) + a ∧ finrank ℂ (W i) ≤ finrank ℂ D + a) :
    ∃ L : Frame D E, ∀ i, Loss (L.block i) (W i) a ∧ Loss (W i) (L.block i) a := by
  choose K hle hk using fun i => exists_piece (W i) (min_le_right (finrank ℂ D) _)
  obtain ⟨L,hL⟩ := complete_frame he K
    (fun {i j} hij => (hp hij).mono (hle i) (hle j)) (fun i => (hk i).trans_le (min_le_left _ _))
  refine ⟨L,fun i => ⟨loss_of_common (hL i) (hle i) ?_,loss_of_common (hle i) (hL i) ?_⟩⟩
  · rw [L.dim,hk]; have := h i; omega
  · rw [hk]; have := h i; omega

end Fifteen
end
