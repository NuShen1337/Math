import Statement.Bounds.TreeOrder.PartialEntries
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # What a global test witness prescribes on each bag -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix SimpleGraph
open scoped Matrix
variable {α ι : Type} [Fintype α] {T : SimpleGraph α} {F : Coeff} {s : α → Finset ι}
  {A : Matrix ι ι ℂ} {E : ι → ι → Prop} {d h : ℕ}

theorem induced_completion (T : SimpleGraph α) (s : α → Finset ι)
    (hd : d ∈ testedRows F E A) :
    ∃ h ∈ completionHeights F T s E A, h ≤ d := by
  obtain ⟨Z,hZ,he⟩ := hd
  let N := Zᴴ * Z
  have hs (v : α) : principal (s v) N =
      (Z.submatrix id (Subtype.val : s v → ι))ᴴ * Z.submatrix id (Subtype.val : s v → ι) := by
    ext i j
    rfl
  refine ⟨univ.sup fun v => (principal (s v) N).rank,⟨fun _ => N,?_,?_,?_,?_,rfl⟩,?_⟩
  · exact fun _ i j => (hZ.star.mul hZ) i j
  · intro v
    rw [hs]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact fun _ _ _ _ _ _ _ _ _ => rfl
  · exact fun _ _ _ _ _ => he _ _
  · apply Finset.sup_le
    intro v _
    rw [hs,Matrix.rank_conjTranspose_mul_self]
    simpa only [Fintype.card_fin] using
      (Z.submatrix id (Subtype.val : s v → ι)).rank_le_card_height

omit [Fintype α] in
theorem restrict_completion {M : α → Matrix ι ι ℂ}
    (hc : ∀ i j, E i j → ∃ v, i ∈ s v ∧ j ∈ s v)
    (he : ∀ v, ∀ i ∈ s v, ∀ j ∈ s v, E i j → M v i j = A i j)
    (hd : ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧
      ∀ v, ∀ i ∈ s v, ∀ j ∈ s v, (Zᴴ * Z) i j = M v i j) :
    d ∈ testedRows F E A := by
  obtain ⟨Z,hZ,h⟩ := hd
  refine ⟨Z,hZ,fun i j hij => ?_⟩
  obtain ⟨v,hi,hj⟩ := hc i j hij
  exact (h v i hi j hj).trans (he v i hi j hj hij)

theorem zero_height (hE : ∀ i j, E i j → ∃ v, i ∈ s v ∧ j ∈ s v)
    (hh : 0 ∈ completionHeights F T s E A) :
    IsLeast (testedRows F E A) 0 := by
  obtain ⟨M,_,_,_,he,h⟩ := hh
  refine ⟨⟨0,Entries.zero _,fun i j hij => ?_⟩,fun _ _ => Nat.zero_le _⟩
  obtain ⟨v,hi,hj⟩ := hE i j hij
  have hz : (principal (s v) (M v)).rank = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.le_sup
      (f := fun w => (principal (s w) (M w)).rank) (mem_univ v)).trans_eq h.symm)
  rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at hz
  have hh : principal (s v) (M v) = 0 := Matrix.toLin'.injective (hz.trans (map_zero _).symm)
  rw [← he v i hi j hj hij,Matrix.mul_zero]
  exact (congrArg (fun N : Matrix (s v) (s v) ℂ => N ⟨i,hi⟩ ⟨j,hj⟩) hh).symm

end BoundaryDomains.Bounds.Bag
