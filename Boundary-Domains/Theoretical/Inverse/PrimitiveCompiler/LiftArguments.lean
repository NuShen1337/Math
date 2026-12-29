import Theoretical.Inverse.PrimitiveCompiler.CalculateIndex

/-! # Evaluation of an arbitrary finite vector of arguments -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}

theorem calculate_list {g : Fin m → Args n → ℕ} (hg : ∀ i, Implements (g i)) (ha : Below σ r)
    (k : ℕ) (hk : k ≤ m) :
    ∃ p, ∀ s x, Loaded σ s x → ∃ t, Does p s t ∧ Keeps r s t ∧
      ∀ i : Fin m, i.val < k → t (inputs r i)=g i x := by
  induction k with
  | zero =>
    refine ⟨clear r,fun s _ _ => ⟨_,reset s r,(Keeps.refl _ _).written le_rfl _,?_⟩⟩
    exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let i : Fin m := ⟨k,hk⟩
    have hri : r ≤ inputs r i := by unfold inputs; omega
    obtain ⟨q,hq⟩ := hg i (inputs r i) σ (ha.weaken hri)
    refine ⟨.seq p q,fun s x hx => ?_⟩
    obtain ⟨t,ht,hk,hu⟩ := hp s x hx
    obtain ⟨u,hv,hh,he⟩ := hq t x (hx.keep ha hk)
    refine ⟨u,ht.seq hv,hk.trans (hh.weaken hri),?_⟩
    intro j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with h|h
    · rw [show j=i from Fin.ext h]
      exact he
    exact (hh _ (by unfold inputs i; simp only; omega)).trans (hu j h)

end BoundaryDomains.Counter
