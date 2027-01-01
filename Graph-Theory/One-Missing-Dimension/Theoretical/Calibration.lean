import Theoretical.Clones
import Theoretical.ReaderBounds

/-! Fix coordinates once along the zero-axis references and trim tests in these coordinates. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {X I : Type} {P : I → Formula X} {Y : Assignment P E}

theorem sorted_forward (s : Site) (h : s.i < s.j) : refSite (sorted s) = s := by
  simp [sorted,h,refSite]

theorem sorted_reverse (s : Site) (h : ¬ s.i < s.j) : refSite (sorted s) = s.flip := by
  simp [sorted,h,refSite,Site.flip]

theorem main_star (P : I → Formula X) : Starred (wiring P) := by
  intro i hi
  have h : 0 < i := Fin.pos_of_ne_zero hi
  exact ⟨.inl ⟨(0,i),h⟩,rfl,rfl⟩

theorem private_star : Starred starSite := by
  intro i hi
  exact ⟨i.pred hi,rfl,Fin.succ_pred i hi⟩

theorem Frame.support_cut (L : Frame D E) (S : Finset Axis) {T : Submodule ℂ E}
    {A : Axis → Submodule ℂ E} {a : ℕ}
    (h : ∀ i, Loss (L.block i) (A i) a)
    (ht : ∀ i, i ∉ S → T ⟂ A i) :
    ∃ Z : Submodule ℂ E, Z ≤ T ∧ (∀ z ∈ Z, ∀ i, i ∉ S → L.coord i z = 0) ∧
      finrank ℂ T ≤ finrank ℂ Z + 15*a := by
  let F := Finset.univ \ S
  obtain ⟨Z,hz,ho,hd⟩ := trim_family (X := T) F (fun i => (L.block i)ᗮ)
    (fun i hi => (h i).trim (ht i (Finset.mem_sdiff.mp hi).2))
  have hc : F.card ≤ 15 := by simpa [Axis] using Finset.card_le_univ F
  refine ⟨Z,hz,fun z hzz i hi => (L.orth_iff _ _).mp ?_,
    hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right a hc) _)⟩
  exact ho i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩) hzz

theorem Frame.cut {L : Frame D E} {s : Site} {U : Iso D} {a : ℕ}
    {O T Z : Submodule ℂ E} (h : Loss (L.graph s U true) O a)
    (ht : T ⟂ O) (hz : Z ≤ T) :
    ∃ Z' : Submodule ℂ E, Z' ≤ Z ∧ (∀ z ∈ Z', L.coord s.j z = U (L.coord s.i z)) ∧
      finrank ℂ Z ≤ finrank ℂ Z' + a := by
  obtain ⟨Z',h₁,h₂,h₃⟩ := ((h.trim ht).restrict hz).witness
  exact ⟨Z',h₁,fun z hh => (L.negative _ _ _).mp (h₂ hh),h₃⟩

variable [Fintype I] [Fintype X]

/-- Gauged main readings. The only exact identities required at this stage
are on the star, where the choice of coordinates makes them automatic. -/
structure Readings (Y : Assignment P E) (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] where
  L : Frame D E
  U : Main P → Iso D
  axis : ∀ i, Loss (L.block i) (Y.main (.inl i)) (93*Y.gap)
  read : ∀ r b, Loss (L.graph (wiring P r) (U r) b) (Y.main (output r b)) (235*Y.gap)
  star : ∀ i h, U (.inl (sorted (zeroSite i h))) = ident D

theorem Assignment.Valid.readings (h : Y.Valid) (he : finrank ℂ E = 15 * finrank ℂ D) :
    Nonempty (Readings Y D) := by
  obtain ⟨L,U,ha,hr⟩ := h.main.decode Y.gap_main (main_star P) he
  let V (i : Axis) := if hi : 0 < i then U (.inl (sorted (zeroSite i hi))) else ident D
  let W (r : Main P) :=
    ((V (wiring P r).i).trans (U r)).trans (V (wiring P r).j).symm
  refine ⟨⟨L.gauge V, W, ?_, ?_, ?_⟩⟩
  · intro i
    rw [L.gauge_block]
    exact ha i
  · intro r b
    unfold W
    rw [L.gauge_graph]
    exact hr r b
  · intro i hi
    have hw : wiring P (.inl (sorted (zeroSite i hi))) = zeroSite i hi :=
      sorted_forward _ hi
    have h0 : V 0 = ident D := dite_eq_right (lt_irrefl _)
    have h₁ : V i = U (.inl (sorted (zeroSite i hi))) := dite_eq_left hi
    unfold W
    rw [hw]
    change ((V 0).trans _).trans (V i).symm = _
    rw [h0,h₁]
    ext x
    exact LinearIsometryEquiv.symm_apply_apply _ x

namespace Readings
variable (R : Readings Y D)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem raw_ref (p : Ref) (b) :
    Loss (R.L.graph (refSite p) (R.U (.inl p)) b) (Y.main (output (.inl p) b)) (235*Y.gap) :=
  R.read (.inl p) b

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem zero_ref (i hi b) :
    Loss (R.L.graph (zeroSite i hi) (ident D) b) (Y.main (refOut P (zeroSite i hi) b)) (235*Y.gap) := by
  have h := R.raw_ref (sorted (zeroSite i hi)) b
  rw [sorted_forward (zeroSite i hi) hi,R.star] at h
  exact h

theorem start (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (t : Test P) :
    ∃ Z : Submodule ℂ E, Z ≤ Y.test t ∧ (∀ z ∈ Z, ∀ i, i ∉ support P t → R.L.coord i z = 0) ∧
      finrank ℂ D ≤ finrank ℂ Z + 1488*Y.gap := by
  have ht : finrank ℂ D ≤ finrank ℂ (Y.test t) + 93*Y.gap :=
    ((h.aux t).balanced (Y.gap_aux t) private_star he 0).1
  obtain ⟨Z,hz,ho,hd⟩ := R.L.support_cut (support P t) R.axis
    (T := Y.test t) (fun i hi => h.link (.off t i hi))
  exact ⟨Z,hz,ho,by omega⟩

end Readings

namespace Readings
variable (R : Readings Y D)

theorem triangle (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (t : Triangle) :
    ∃ T : Submodule ℂ D, finrank ℂ D ≤ finrank ℂ T + 2193*Y.gap ∧
      ∀ x ∈ T, R.U (.inl (sorted (triSite t))) x = x := by
  obtain ⟨Z,hz,ho,dz⟩ := R.start h he (.inl t)
  obtain ⟨A,ha,h₁,da⟩ := Frame.cut (R.zero_ref t.1.1 t.2.1 true) (h.link (.left t)) hz
  obtain ⟨B,hb,h₂,db⟩ := Frame.cut (R.zero_ref t.1.2 (t.2.1.trans t.2.2) true)
    (h.link (.right t)) (ha.trans hz)
  have h₃ := R.raw_ref (sorted (triSite t)) true
  rw [sorted_forward (triSite t) t.2.2] at h₃
  obtain ⟨C,hc,h₄,dc⟩ := Frame.cut h₃ (h.link (.base t)) (hb.trans (ha.trans hz))
  have i₁ (x) (hx : x ∈ C) : R.L.coord t.1.1 x = R.L.coord 0 x := h₁ x (hb (hc hx))
  have i₂ (x) (hx : x ∈ C) : R.L.coord t.1.2 x = R.L.coord 0 x := h₂ x (hc hx)
  have inj (x) (hx : x ∈ C) (hx0 : R.L.coord 0 x = 0) : x = 0 := by
    apply R.L.ext
    intro i
    rw [map_zero]
    by_cases hi : i ∈ support P (.inl t)
    · simp only [support,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact hx0
      · exact (i₁ x hx).trans hx0
      · exact (i₂ x hx).trans hx0
    · exact ho _ (ha (hb (hc hx))) _ hi
  refine ⟨C.map (R.L.coord 0), ?_, ?_⟩
  · rw [dim_map inj]; omega
  · rintro _ ⟨x,hx,rfl⟩
    have heq : R.L.coord t.1.2 x =
        R.U (.inl (sorted (triSite t))) (R.L.coord t.1.1 x) := h₄ _ hx
    rw [i₁ x hx,i₂ x hx] at heq
    exact heq.symm

theorem ref_forward (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (p : Ref) (b) :
    Loss (R.L.graph (refSite p) (ident D) b) (Y.main (output (.inl p) b)) (2428*Y.gap) := by
  obtain ⟨⟨i,j⟩,hij⟩ := p
  change i < j at hij
  by_cases hi : i = 0
  · subst i
    have hz := R.zero_ref j hij b
    have hs : sorted (zeroSite j hij) = ⟨(0,j),hij⟩ := dite_eq_left hij
    unfold refOut at hz
    rw [hs] at hz
    exact hz.weaken (by omega)
  · let t : Triangle := ⟨(i,j),Fin.pos_of_ne_zero hi,hij⟩
    obtain ⟨T,ht,hu⟩ := R.triangle h he t
    have hs : sorted (triSite t) = ⟨(i,j),hij⟩ := dite_eq_left hij
    rw [hs] at hu
    have hc := R.L.change_graph (refSite ⟨(i,j),hij⟩) (ident D) b (R.U (.inl ⟨(i,j),hij⟩))
      T ht (fun x hx => (hu x hx).symm)
    exact (hc.trans (R.raw_ref _ _)).weaken (by omega)

theorem reference (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (s : Site) (b) :
    Loss (R.L.graph s (ident D) b) (Y.main (refOut P s b)) (2428*Y.gap) := by
  have hu := R.ref_forward h he (sorted s) b
  by_cases hs : s.i < s.j
  · rw [sorted_forward s hs] at hu
    exact hu
  · rw [sorted_reverse s hs] at hu
    rw [← R.L.reverse s (ident D) b]
    exact hu

end Readings

namespace Readings
variable (R : Readings Y D)

def vars (x : X) : Iso D := R.U (.inr (.inl x))

theorem copy (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (c : Copy P) :
    ∃ T : Submodule ℂ D, finrank ℂ D ≤ finrank ℂ T + 6814*Y.gap ∧
      ∀ x ∈ T, R.U (.inr (.inr c)) x = R.vars (letter P c).1 x := by
  obtain ⟨Z,hz,ho,dz⟩ := R.start h he (.inr (.inl c))
  obtain ⟨A,ha,h₁,da⟩ := Frame.cut (R.read (.inr (.inl (letter P c).1)) true)
    (h.link (.orig c)) hz
  obtain ⟨B,hb,h₂,db⟩ := Frame.cut (R.read (.inr (.inr c)) true)
    (h.link (.replica c)) (ha.trans hz)
  obtain ⟨C,hc,h₃,dc⟩ := Frame.cut (R.reference h he (side₁ (copyAxes P c)) true)
    (h.link (.side₁ c)) (hb.trans (ha.trans hz))
  obtain ⟨F,hf,h₄,df⟩ := Frame.cut (R.reference h he (side₂ (copyAxes P c)) true)
    (h.link (.side₂ c)) (hc.trans (hb.trans (ha.trans hz)))
  have i₁ (x) (hx : x ∈ F) : R.L.coord 2 x = R.vars (letter P c).1 (R.L.coord 1 x) :=
    h₁ x (hb (hc (hf hx)))
  have i₂ (x) (hx : x ∈ F) : R.L.coord (copySite P c).j x =
      R.U (.inr (.inr c)) (R.L.coord (copySite P c).i x) := h₂ x (hc (hf hx))
  have i₃ (x) (hx : x ∈ F) : R.L.coord (copySite P c).i x = R.L.coord 1 x := h₃ x (hf hx)
  have i₄ (x) (hx : x ∈ F) : R.L.coord (copySite P c).j x = R.L.coord 2 x := h₄ x hx
  have inj (x) (hx : x ∈ F) (hx0 : R.L.coord 1 x = 0) : x = 0 := by
    apply R.L.ext
    intro i
    rw [map_zero]
    by_cases hi : i ∈ support P (.inr (.inl c))
    · simp only [support,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact hx0
      · rw [i₁ x hx,hx0,map_zero]
      · rw [i₃ x hx,hx0]
      · rw [i₄ x hx,i₁ x hx,hx0,map_zero]
    · exact ho _ (ha (hb (hc (hf hx)))) _ hi
  refine ⟨F.map (R.L.coord 1), ?_, ?_⟩
  · rw [dim_map inj]; omega
  · rintro _ ⟨x,hx,rfl⟩
    have h₅ := i₂ x hx
    rw [i₃ x hx,i₄ x hx,i₁ x hx] at h₅
    exact h₅.symm

theorem replica (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (c : Copy P) :
    Loss (R.L.graph (copySite P c) (R.vars (letter P c).1) true)
      (Y.main (copyOut P c)) (7049*Y.gap) := by
  obtain ⟨T,ht,hu⟩ := R.copy h he c
  have hc := R.L.change_graph (copySite P c) (R.vars (letter P c).1) true (R.U (.inr (.inr c)))
    T ht (fun x hx => (hu x hx).symm)
  exact (hc.trans (R.read (.inr (.inr c)) true)).weaken (by omega)

end Readings

end Fifteen
end
