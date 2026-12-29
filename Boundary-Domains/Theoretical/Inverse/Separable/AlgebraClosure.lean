import Theoretical.Inverse.Separable.WitnessClosure

/-! # Passing to the union closes the countable core under every test -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

theorem trace_core (τ : R → ℂ) (hs : S.Countable) :
    ∃ A : Set R, S ⊆ A ∧ TraceCore τ A := by
  obtain ⟨W,hw⟩ := select_probes τ
  refine ⟨generated W S,Set.subset_iUnion (levels W S) 0,
    Set.countable_iUnion (levels_countable W hs),?_,?_,?_,?_⟩
  · intro X hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inl (Or.inr ⟨X,hn,rfl⟩)))⟩
  · intro X hx Y hy
    obtain ⟨n,hx',hy'⟩ := same_level hx hy
    exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inr ⟨X,hx',Y,hy',rfl⟩))⟩
  · intro X hx Y hy
    obtain ⟨n,hx',hy'⟩ := same_level hx hy
    exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨X,hx',Y,hy',rfl⟩)⟩
  · intro X hx b q he
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    refine ⟨W X b q,Set.mem_iUnion.mpr ⟨n+1,Or.inr ?_⟩,hw X b q he⟩
    exact Set.mem_iUnion.mpr ⟨X,Set.mem_iUnion.mpr ⟨hn,Set.mem_iUnion.mpr ⟨b,q,rfl⟩⟩⟩

end BoundaryDomains.Tracial
