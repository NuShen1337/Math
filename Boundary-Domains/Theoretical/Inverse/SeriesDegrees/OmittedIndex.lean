import Theoretical.Inverse.SeriesDegrees.EnumerateSums
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Omitting one summand while keeping a uniform lower cut -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem omitted_list {w : ℕ → ℝ}
    (h : Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < w p.1))
    (hp : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < ∑' j, if j = p.1 then 0 else w j) := by
  let v := fun i j => if j = i then 0 else w j
  have hlo : ∀ i j, 0 ≤ v i j := by
    intro i j
    unfold v
    split
    · exact le_rfl
    · exact hp _
  have hsum : ∀ i, Summable (v i) := by
    intro i
    refine Summable.of_nonneg_of_le (hlo i) (fun j => ?_) hs
    unfold v
    split
    · exact hp _
    · exact le_rfl
  apply list_tsum (v:=v) _ hlo hsum
  have he : Computes X (fun p : (ℕ × ℕ) × ℚ => p.1.2 = p.1.1) :=
    Run.fst.right.neqNat Run.fst.left
  have hz : Computes X (fun p : (ℕ × ℕ) × ℚ => p.2 < 0) := Run.snd.qlt (.const 0)
  apply (((he.and hz).lists).or
    (he.not.lists.and (h.comp (Run.fst.right.pair Run.snd)))).ext
  intro p
  by_cases hh : p.1.2 = p.1.1 <;> simp [hh,v]

end BoundaryDomains.Effective
