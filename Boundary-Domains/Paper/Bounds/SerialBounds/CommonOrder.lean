import Paper.Bounds.Profiles.InverseCost
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Joint orders under independence and allowed repetition -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Finset

variable {I : Type} {X : I → Type*}

theorem independent_orders (A : ∀ i, Experiment (X i)) (z t : I → ℝ) :
    {m : ℕ | ∃ x : ∀ i, X i, ∀ i, (A i).cost (x i) = m ∧ (A i).error (x i) ≤ z i ∧
      t i ≤ (A i).score (x i)} =
    ⋂ i, {m : ℕ | ∃ y, (A i).cost y = m ∧ (A i).error y ≤ z i ∧ t i ≤ (A i).score y} := by
  ext m
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨x,h⟩ i
    exact ⟨x i,h i⟩
  · intro h
    choose f hf using h
    exact ⟨f,hf⟩

theorem repetition_bound [Fintype I] (D : I → Set ℕ) (d : I → ℕ)
    (hd : ∀ i, d i ∈ D i) (hp : ∀ i, 0 < d i)
    (hr : ∀ i n, n ∈ D i → ∀ k : ℕ, 0 < k → n*k ∈ D i) :
    (univ.lcm d) ∈ ⋂ i, D i ∧
      IsLeast (⋂ i, D i) (sInf (⋂ i, D i)) ∧
      univ.sup (fun i => sInf (D i)) ≤ sInf (⋂ i, D i) ∧
      sInf (⋂ i, D i) ≤ univ.lcm d := by
  have h : univ.lcm d ∈ ⋂ i, D i := by
    apply Set.mem_iInter.mpr
    intro i
    obtain ⟨k,hk⟩ := dvd_lcm (f := d) (mem_univ i)
    have he : univ.lcm d ≠ 0 := lcm_ne_zero_iff.mpr (fun j _ => (hp j).ne')
    rw [hk] at he ⊢
    exact hr i (d i) (hd i) k (Nat.pos_of_ne_zero (right_ne_zero_of_mul he))
  have hs := Nat.sInf_mem (show (⋂ i, D i).Nonempty from ⟨_,h⟩)
  exact ⟨h,⟨hs,fun _ ha => Nat.sInf_le ha⟩,
    Finset.sup_le fun i _ => Nat.sInf_le (Set.mem_iInter.mp hs i),Nat.sInf_le h⟩

end BoundaryDomains.Bounds.Experiment
