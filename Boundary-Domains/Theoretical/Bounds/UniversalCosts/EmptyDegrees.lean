import Theoretical.Bounds.WorstCase.FreshPoints

/-! # When the two input classes are nonempty -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem empty_edges (h : n = 0 ∨ 1 ≤ s) (Δ : ℕ) :
    ∃ A : Test (Fin n) s Δ, ∀ v, A.adj v = ∅ := by
  have hs (v : Fin n) : 1 ≤ s := h.resolve_left (by have := v.isLt; omega)
  refine ⟨{
    adj := fun _ => ∅
    group := fun v => {v}
    fixed := fun _ _ => false
    loopless := by simp
    symmetric := by simp
    fixed_symm := by simp
    degree := by simp
    member := by simp
    size := by simpa using hs
    hard := by simp },fun _ => rfl⟩

theorem gram_nonempty (K : Type) [RCLike K] (s Δ n R : ℕ) (ε : ℝ) :
    (gramValues K s Δ n R ε).Nonempty ↔ n = 0 ∨ 1 ≤ s ∧ 1 ≤ R := by
  constructor
  · rintro ⟨_,V,hV,A,d,r,X,rfl,hr,_,_⟩
    cases isEmpty_or_nonempty V with
    | inl h => exact Or.inl (Fintype.card_eq_zero_iff.mpr h)
    | inr h =>
      obtain ⟨v⟩ := h
      exact Or.inr ⟨(card_pos.mpr ⟨v,A.member v⟩).trans_le (A.size v),(hr v).1.trans (hr v).2⟩
  · intro h
    obtain ⟨A,_⟩ := empty_edges (h.imp_right And.left) Δ
    let X : Frames K 1 (fun _ : Fin n => 1) := fun _ => 1
    refine ⟨_,Fin n,inferInstance,A,1,fun _ => 1,X,Fintype.card_fin _,fun v => ?_,?_,rfl⟩
    · exact ⟨le_rfl,(h.resolve_left (by have := v.isLt; omega)).2⟩
    · intro v
      simp [X]

theorem metric_nonempty (s Δ n : ℕ) (ε : ℝ) (hp : 1 < Φ) :
    (metricValues s Δ n Φ ε).Nonempty ↔ n = 0 ∨ 1 ≤ s := by
  constructor
  · rintro ⟨_,V,hV,A,d,X,rfl,_,_⟩
    cases isEmpty_or_nonempty V with
    | inl h => exact Or.inl (Fintype.card_eq_zero_iff.mpr h)
    | inr h =>
      obtain ⟨v⟩ := h
      exact Or.inr ((card_pos.mpr ⟨v,A.member v⟩).trans_le (A.size v))
  · intro h
    obtain ⟨A,_⟩ := empty_edges h Δ
    obtain ⟨m,Y,hy,_⟩ := fresh_table n (fun _ : Empty => (0 : Block ℝ 0 1))
      (fun v => v.elim) (fun v => v.elim) hp
    refine ⟨_,Fin n,inferInstance,A,m,fun i => Y (.inr i),Fintype.card_fin _,?_,rfl⟩
    exact fun u v huv => hy _ _ (fun e => huv (Sum.inr.inj e))

end BoundaryDomains.Bounds.Worst
