import Theoretical.Charges

/-! Exact test spaces and their external neighbors for an arbitrary tuple of isometries. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {X I : Type} (P : I → Formula X) (U : X → Iso D)

def ideal : Main P → Iso D
  | .inl _ => ident D
  | .inr (.inl x) => U x
  | .inr (.inr c) => U (letter P c).1

namespace Frame
variable (L : Frame D E)

def factory := L.install (wiring P) (ideal P U)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem factory_ref (s : Site) (b) :
    L.factory P U (refOut P s b) = L.graph s (ident D) b := by
  rw [factory,refOut,L.install_output]
  change L.graph (refSite (sorted s)) (ident D) b = _
  by_cases hs : s.i < s.j
  · rw [sorted_forward s hs]
  · rw [sorted_reverse s hs]
    exact L.reverse s (ident D) b

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem factory_var (x) :
    L.factory P U (varOut P x) = L.graph original (U x) true := L.install_output _ _ _ _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem factory_copy (c) :
    L.factory P U (copyOut P c) = L.graph (copySite P c) (U (letter P c).1) true :=
  L.install_output _ _ _ _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem factory_step (i k) :
    L.factory P U (stepOut P i k) = L.graph ((P i).path k) ((P i).move U k) true := by
  unfold stepOut
  split
  · next hk => rw [L.factory_copy,copy_step]
  · next hk => rw [L.factory_ref,empty_step U i k hk]

def triple (t : Triangle) : D →ₗ[ℂ] E :=
  (L.J 0).toLinearMap + (L.J t.1.1).toLinearMap + (L.J t.1.2).toLinearMap

def quartet (a : CopyAxes) (A : Iso D) : D →ₗ[ℂ] E :=
  (L.J 1).toLinearMap + (L.J 2).toLinearMap.comp A.toLinearEquiv.toLinearMap +
  (L.J a.s.i).toLinearMap + (L.J a.s.j).toLinearMap.comp A.toLinearEquiv.toLinearMap

theorem triple_coord (t) (x) (i) :
    L.coord i (L.triple t x) = if i ∈ ({0,t.1.1,t.1.2} : Finset Axis) then x else 0 := by
  change L.coord i (L.J 0 x + L.J t.1.1 x + L.J t.1.2 x) = _
  rw [map_add,map_add,L.coord_eq,L.coord_eq,L.coord_eq]
  have h₁ := t.2.1.ne
  have h₂ := t.2.2.ne
  have h₃ := (t.2.1.trans t.2.2).ne
  by_cases hi : i = 0
  · subst i; simp [h₁,h₃]
  by_cases hj : i = t.1.1
  · subst i; simp [hi,h₂]
  by_cases hk : i = t.1.2
  · subst i; simp [hi,hj]
  simp [hi,hj,hk]

theorem quartet_coord (a : CopyAxes) (A : Iso D) (x) (i) :
    L.coord i (L.quartet a A x) =
      if i = 1 ∨ i = a.s.i then x else if i = 2 ∨ i = a.s.j then A x else 0 := by
  change L.coord i (L.J 1 x + L.J 2 (A x) + L.J a.s.i x + L.J a.s.j (A x)) = _
  rw [map_add,map_add,map_add,L.coord_eq,L.coord_eq,L.coord_eq,L.coord_eq]
  by_cases hi : i = 1
  · subst i; simp [a.i1.symm,a.j1.symm]
  by_cases hj : i = 2
  · subst i; simp [a.i2.symm,a.j2.symm]
  by_cases hk : i = a.s.i
  · subst i; simp [hi,hj,a.s.ne]
  by_cases hl : i = a.s.j
  · subst i; simp [hi,hj,hk]
  simp [hi,hj,hk,hl]

def testMap : Test P → D →ₗ[ℂ] E
  | .inl t => L.triple t
  | .inr (.inl c) => L.quartet (copyAxes P c) (U (letter P c).1)
  | .inr (.inr i) => (P i).signMap L

def testSpace (t : Test P) := LinearMap.range (L.testMap P U t)

theorem test_dim (t) : finrank ℂ (L.testSpace P U t) = finrank ℂ D := by
  rcases t with t | (c|i)
  · apply finrank_range_of_inj
    have hi : Function.LeftInverse (L.coord 0) (L.triple t) := by
      intro x
      rw [L.triple_coord]
      simp
    exact hi.injective
  · apply finrank_range_of_inj
    have hi : Function.LeftInverse (L.coord 1) (L.quartet (copyAxes P c) (U (letter P c).1)) := by
      intro x
      rw [L.quartet_coord]
      simp
    exact hi.injective
  · exact (P i).signs_dim L

theorem test_off (t) (x) (i) (h : i ∉ support P t) : L.coord i (L.testMap P U t x) = 0 := by
  rcases t with t | (c|j)
  · rw [testMap,L.triple_coord]
    exact ite_eq_right h
  · rw [testMap,L.quartet_coord]
    simp only [support,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact (ite_eq_right (not_or.mpr ⟨h.1,h.2.2.1⟩)).trans (ite_eq_right (not_or.mpr ⟨h.2.1,h.2.2.2⟩))
  · exact (P j).sign_off L x h

end Frame

namespace Frame
variable (L : Frame D E)

theorem quartet_values (a : CopyAxes) (A : Iso D) (x) :
    L.coord 1 (L.quartet a A x) = x ∧ L.coord 2 (L.quartet a A x) = A x ∧
    L.coord a.s.i (L.quartet a A x) = x ∧ L.coord a.s.j (L.quartet a A x) = A x := by
  simp [L.quartet_coord,a.i2.symm,a.j1,a.s.ne.symm]

theorem test_link {t u} (h : Link P t u) : L.testSpace P U t ⟂ L.factory P U u := by
  apply isOrtho_iff_le.mpr
  rintro _ ⟨x,rfl⟩
  cases h with
  | off t i hh => exact (L.orth_iff _ _).mpr (L.test_off P U t x i hh)
  | left t | right t | base t =>
    rw [L.factory_ref,L.negative,testMap,L.triple_coord,L.triple_coord]
    simp [zeroSite,triSite,ident]
  | orig c =>
    rw [L.factory_var,L.negative,testMap]
    obtain ⟨h₁,h₂,_⟩ := L.quartet_values (copyAxes P c) (U (letter P c).1) x
    exact h₂.trans (congrArg _ h₁.symm)
  | replica c =>
    rw [L.factory_copy,L.negative,testMap]
    obtain ⟨_,_,h₁,h₂⟩ := L.quartet_values (copyAxes P c) (U (letter P c).1) x
    exact h₂.trans (congrArg _ h₁.symm)
  | side₁ c =>
    rw [L.factory_ref,L.negative,testMap]
    obtain ⟨h₁,_,h₂,_⟩ := L.quartet_values (copyAxes P c) (U (letter P c).1) x
    exact h₂.trans h₁.symm
  | side₂ c =>
    rw [L.factory_ref,L.negative,testMap]
    obtain ⟨_,h₁,_,h₂⟩ := L.quartet_values (copyAxes P c) (U (letter P c).1) x
    exact h₂.trans h₁.symm
  | sign i k hk =>
    rw [L.factory_ref,L.graph_iff,testMap]
    change L.coord ((P i).dst k) ((P i).signMap L x) =
      pm (!((P i).signBit k)) • L.coord ((P i).dst (P i).first) ((P i).signMap L x)
    rw [(P i).sign_coord L x (Finset.mem_erase.mp hk).2,(P i).sign_coord L x (P i).mem,
      smul_smul,Formula.polarity]

theorem realize (he : finrank ℂ E = 15*finrank ℂ D) (L : Frame D E) :
    ∃ Y : Assignment P E, Y.Valid ∧
      (∀ s, finrank ℂ (Y.entry (stubLabel P s)) = finrank ℂ D) ∧
      ∀ i, finrank ℂ (Y.data i) + rk ((P i).residual U) = finrank ℂ D := by
  choose A ha using fun t => private_frame he (L.testSpace P U t) (L.test_dim P U t)
  let Y : Assignment P E :=
    ⟨L.factory P U, fun t => (A t).install starSite (fun _ => ident D), fun i => (P i).records U L⟩
  have ht (t) : Y.test t = L.testSpace P U t := ha t
  refine ⟨Y, ⟨L.compatible _ _, fun t => (A t).compatible _ _, ?_, ?_, ?_, ?_⟩, ?_,
    fun i => (P i).records_dim U L⟩
  · intro t u h
    rw [ht]
    exact L.test_link P U h
  · intro i a h
    apply isOrtho_iff_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact (L.orth_iff _ _).mpr ((P i).record_off U L x h)
  · intro i k
    change (P i).records U L ⟂ L.factory P U (stepOut P i k)
    rw [L.factory_step]
    apply isOrtho_iff_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact (L.negative _ _ _).mpr ((P i).step_record U L x k)
  · intro i
    rw [ht]
    apply isOrtho_iff_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ((P i).kernel_iff U L x).mpr hx
  · rintro (s|⟨t,s⟩)
    · exact L.install_dim (wiring P) (ideal P U) (owner (wiring P) s)
    · exact (A t).install_dim starSite (fun _ => ident D) (owner starSite s)

end Frame

end Fifteen
end
