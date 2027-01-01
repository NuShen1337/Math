import Theoretical.Coordinates

/-! Graphs of isometries in orthogonal coordinates. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace Frame
variable (L : Frame D E) (s : Site) (U : Iso D) (b : Bool)

def line : D →ₗ[ℂ] E :=
  (L.J s.i).toLinearMap + pm b • ((L.J s.j).toLinearMap.comp U.toLinearEquiv.toLinearMap)

def graph := LinearMap.range (L.line s U b)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem line_apply (x : D) :
    L.line s U b x = L.J s.i x + pm b • L.J s.j (U x) := rfl

@[simp] theorem line_start (x : D) : L.coord s.i (L.line s U b x) = x := by
  rw [L.line_apply, map_add, map_smul, L.coord_J, L.coord_ne s.ne, smul_zero, add_zero]

theorem line_inj : Function.Injective (L.line s U b) :=
  Function.LeftInverse.injective (L.line_start s U b)

@[simp] theorem graph_dim : finrank ℂ (L.graph s U b) = finrank ℂ D :=
  finrank_range_of_inj (L.line_inj s U b)

theorem graph_loss {a} (Y : Submodule ℂ E) (T : Submodule ℂ D)
    (ht : finrank ℂ D ≤ finrank ℂ T + a) (hy : ∀ x ∈ T, L.line s U b x ∈ Y) :
    Loss (L.graph s U b) Y a := by
  apply loss_of_common (Z := T.map (L.line s U b))
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hy _ hx
  · rw [L.graph_dim, dim_map_of_injective (L.line_inj _ _ _)]
    exact ht

theorem change_graph (V : Iso D) {a} (T : Submodule ℂ D)
    (ht : finrank ℂ D ≤ finrank ℂ T + a) (h : ∀ x ∈ T, U x = V x) :
    Loss (L.graph s U b) (L.graph s V b) a := by
  apply L.graph_loss _ _ _ _ T ht
  intro x hx
  exact ⟨x,by rw [L.line_apply,L.line_apply,h x hx]⟩

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem reverse :
    L.graph s.flip U.symm b = L.graph s U b := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨pm b • U.symm x, ?_⟩
    rw [L.line_apply, L.line_apply, map_smul, map_smul, U.apply_symm_apply, map_smul,
      smul_smul, pm_sq, one_smul, add_comm]
    rfl
  · rintro ⟨x,rfl⟩
    refine ⟨pm b • U x, ?_⟩
    rw [L.line_apply, L.line_apply, map_smul, map_smul, U.symm_apply_apply, map_smul,
      smul_smul, pm_sq, one_smul, add_comm]
    rfl

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem gauge_graph (V : Axis → Iso D) :
    (L.gauge V).graph s (((V s.i).trans U).trans (V s.j).symm) b = L.graph s U b := by
  have h (x) : (L.gauge V).line s (((V s.i).trans U).trans (V s.j).symm) b x =
      L.line s U b (V s.i x) := by
    change L.J s.i (V s.i x) + pm b • L.J s.j (V s.j ((V s.j).symm (U (V s.i x)))) = _
    rw [(V s.j).apply_symm_apply, L.line_apply]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(V s.i).symm x,by rw [h,(V s.i).apply_symm_apply]⟩

theorem inner_coord (i) (z : E) (x : D) :
    ⟪z,L.J i x⟫_ℂ = ⟪L.coord i z,x⟫_ℂ := (adjoint_inner_left _ _ _).symm

theorem graph_iff (z : E) :
    z ∈ (L.graph s U b)ᗮ ↔ L.coord s.j z = pm (!b) • U (L.coord s.i z) := by
  have test (x : D) : ⟪z,L.line s U b x⟫_ℂ =
      ⟪U (L.coord s.i z) + pm b • L.coord s.j z,U x⟫_ℂ := by
    rw [L.line_apply, inner_add_right, inner_smul_right, L.inner_coord, L.inner_coord,
      inner_add_left, inner_smul_left, U.inner_map_map]
    cases b <;> simp
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h
    have hz : U (L.coord s.i z) + pm b • L.coord s.j z = 0 := by
      apply ext_inner_right ℂ
      intro y
      obtain ⟨x,rfl⟩ := U.surjective y
      rw [inner_zero_left, ← test]
      exact h _ ⟨x,rfl⟩
    have hm := congrArg (fun v => pm b • v) hz
    simp only [smul_add, smul_smul, pm_sq, one_smul, smul_zero] at hm
    rw [pm_not, neg_smul]
    exact eq_neg_of_add_eq_zero_right hm
  · rintro h _ ⟨x,rfl⟩
    rw [test, h, pm_not, neg_smul, smul_neg, smul_smul, pm_sq, one_smul,
      add_neg_cancel, inner_zero_left]

@[simp] theorem negative (z : E) :
    z ∈ (L.graph s U true)ᗮ ↔ L.coord s.j z = U (L.coord s.i z) := by
  simp [L.graph_iff]

end Frame

/-- Extend an isometry on the surviving subspace to the entire coordinate space.
The extension is chosen before either output sign is specified. -/
theorem Frame.extend (L : Frame D E) (s : Site) (T : Submodule ℂ E) (A : Op E)
    (hi : T ≤ L.block s.i) (hj : ∀ z ∈ T, A z ∈ L.block s.j)
    (hn : ∀ z ∈ T, ‖A z‖ = ‖z‖) :
    ∃ U : Iso D, ∀ z ∈ T, L.J s.j (U (L.coord s.i z)) = A z := by
  let S := T.map (L.coord s.i)
  have hS (x : S) : L.J s.i x ∈ T := by
    obtain ⟨z,hz,he⟩ := x.property
    rw [← he, L.reassemble (hi hz)]
    exact hz
  let f := (L.coord s.j).comp (A.comp ((L.J s.i).toLinearMap.comp S.subtype))
  have hf : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    change ‖L.coord s.j (A (L.J s.i x))‖ = ‖x‖
    rw [← (L.J s.j).norm_map, L.reassemble (hj _ (hS x)), hn _ (hS x), (L.J s.i).norm_map]
    rfl
  let g : S →ₗᵢ[ℂ] D := ⟨f,hf⟩
  have onto : Function.Surjective g.extend := LinearMap.surjective_of_injective
    (f := g.extend.toLinearMap) g.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective g.extend onto,fun z hz => ?_⟩
  let x : S := ⟨L.coord s.i z,z,hz,rfl⟩
  change L.J s.j (g.extend x) = _
  rw [g.extend_apply]
  change L.J s.j (L.coord s.j (A (L.J s.i (L.coord s.i z)))) = _
  rw [L.reassemble (hi hz), L.reassemble (hj _ hz)]

theorem Reader.read {δ : ℕ} (M : Reader E δ) (L : Frame D E) (s : Site)
    (h₀ : Loss (L.block s.i) (M.axis false) (93*δ))
    (h₁ : Loss (M.axis true) (L.block s.j) (93*δ)) :
    ∃ U : Iso D, ∀ b, Loss (L.graph s U b) (M.out b) (235*δ) := by
  obtain ⟨T,ht,hd,h⟩ := M.good false
  have hh : Loss (M.axis false) T (24*δ) := loss_of_common ht le_rfl hd
  obtain ⟨S,hs,hsT,ds⟩ := (h₀.trans hh).witness
  have hmap : S.map (M.C 1 1) ≤ M.axis true := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x (hsT hx)).1
  have hinj : ∀ x ∈ S, M.C 1 1 x = 0 → x = 0 := by
    intro x hx he
    exact norm_eq_zero.mp (by rw [← (h x (hsT hx)).2.1,he,norm_zero])
  obtain ⟨V,hv,hvj,dv⟩ := (h₁.pull (M.C 1 1) hinj hmap).witness
  have hvi := hv.trans hs
  obtain ⟨U,hu⟩ := L.extend s V (M.C 1 1) hvi (fun _ hx => hvj hx)
    (fun x hx => (h x (hsT (hv hx))).2.1)
  refine ⟨U,fun b => L.graph_loss s U b _ (V.map (L.coord s.i)) ?_ ?_⟩
  · rw [dim_map (g := L.coord s.i) (fun x hx he => by
        rw [← L.reassemble (hvi hx),he,map_zero])]
    rw [L.dim] at ds
    omega
  · rintro _ ⟨x,hx,rfl⟩
    rw [L.line_apply, L.reassemble (hvi hx), hu x hx]
    exact (h x (hsT (hv hx))).2.2 b

end Fifteen
end
