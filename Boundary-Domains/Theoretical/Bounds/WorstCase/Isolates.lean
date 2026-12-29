import Theoretical.Bounds.WorstCase.TestCost

/-! # Inducing tests on the active labels and adjoining isolated vertices -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem active_test (L : Finset V) (N G : V → Finset V)
    (h₁ : ∀ x ∈ L, x ∉ N x) (h₂ : ∀ x ∈ L, ∀ y ∈ L, y ∈ N x → x ∈ N y)
    (h₃ : ∀ x ∈ L, (N x).card ≤ Δ) (h₄ : ∀ x ∈ L, x ∈ G x)
    (h₅ : ∀ x ∈ L, (G x).card ≤ s) :
    ∃ A : Test (↥L) s Δ,
      (∀ x y, y ∈ A.adj x ↔ y.val ∈ N x.val) ∧
      (∀ x y, A.fixed x y = true ↔ G x.val = G y.val) := by
  let cut := fun S : Finset V => S.subtype (fun x => x ∈ L)
  have hm (x : ↥L) (S : Finset V) : x ∈ cut S ↔ x.val ∈ S := mem_subtype
  have hs (S : Finset V) : (cut S).card ≤ S.card := by
    rw [show cut S = S.subtype (fun x => x ∈ L) from rfl,card_subtype]
    exact card_filter_le _ _
  refine ⟨⟨fun x => cut (N x.val),fun x => cut (G x.val),
    fun x y => decide (G x.val = G y.val),?_,?_,?_,?_,?_,?_,?_⟩,
    fun _ _ => hm _ _,fun _ _ => decide_eq_true_iff⟩
  · exact fun x h => h₁ _ x.property ((hm _ _).mp h)
  · exact fun x y h => (hm _ _).mpr (h₂ _ x.property _ y.property ((hm _ _).mp h))
  · exact fun x y => by simp [eq_comm]
  · exact fun x => (hs _).trans (h₃ _ x.property)
  · exact fun x => (hm _ _).mpr (h₄ _ x.property)
  · exact fun x => (hs _).trans (h₅ _ x.property)
  · exact fun _ _ _ h => congrArg cut (of_decide_eq_true h)

theorem add_isolates (A : Test V s Δ) (W : Type) (hs : 1 ≤ s) :
    ∃ B : Test (V ⊕ W) s Δ,
      (∀ u v, Sum.inl v ∈ B.adj (.inl u) ↔ v ∈ A.adj u) ∧
      (∀ u v, B.fixed (.inl u) (.inl v) = A.fixed u v) ∧
      (∀ w, B.adj (.inr w) = ∅) := by
  let f : V ↪ V ⊕ W := ⟨.inl,fun _ _ h => Sum.inl.inj h⟩
  have hf (x : V) : f x = .inl x := rfl
  let adj : V ⊕ W → Finset (V ⊕ W) := Sum.elim (fun x => (A.adj x).map f) (fun _ => ∅)
  let group : V ⊕ W → Finset (V ⊕ W) :=
    Sum.elim (fun x => (A.group x).map f) (fun w => {.inr w})
  let fixed : V ⊕ W → V ⊕ W → Bool :=
    Sum.elim (fun u => Sum.elim (A.fixed u) (fun _ => false)) (fun _ _ => false)
  have ha (u v : V) : Sum.inl v ∈ adj (.inl u) ↔ v ∈ A.adj u := by simp [adj,hf]
  refine ⟨⟨adj,group,fixed,?_,?_,?_,?_,?_,?_,?_⟩,ha,fun _ _ => rfl,fun _ => rfl⟩
  · rintro (u|w)
    · exact fun h => A.loopless u ((ha _ _).mp h)
    · simp [adj]
  · rintro (u|w) (v|t) <;> simp [adj,hf]
    exact A.symmetric u v
  · rintro (u|w) (v|t) <;> simp [fixed,A.fixed_symm]
  · rintro (u|w) <;> simp [adj,A.degree]
  · rintro (u|w) <;> simp [group,hf,A.member]
  · rintro (u|w) <;> simp [group,A.size,hs]
  · rintro (u|w) (v|t) <;> simp [adj,hf,fixed]
    exact fun h e => congrArg (fun S => Finset.map f S) (A.hard u v h e)

end BoundaryDomains.Bounds.Worst
