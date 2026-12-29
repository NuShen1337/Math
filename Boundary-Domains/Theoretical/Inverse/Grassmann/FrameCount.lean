import Statement.Inverse.Grassmann.PlaneData

/-! # Counting frames over each subspace -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open Module

variable {E : Type} [AddCommGroup E] [Module K E]

theorem frame_fiber [FiniteDimensional K E] (L : Plane K E k) :
    Nat.card {v : Frames K E k // frameSpan v = L} = Nat.card (Frames K L.val k) := by
  let f : Frames K L.val k → Frames K E k := fun v =>
    ⟨L.val.subtype ∘ v.val,v.property.map' _ (Submodule.ker_subtype _)⟩
  have he (v : Frames K L.val k) : frameSpan (f v) = L := by
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((frameSpan (f v)).property.trans L.property.symm)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (v.val i).property
  let F : Frames K L.val k → {v : Frames K E k // frameSpan v = L} := fun v => ⟨f v,he v⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro v u h
    exact Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun b => b.val.val i) h))
  · rintro ⟨v,hv⟩
    have hp (i) : v.val i ∈ L.val := by
      rw [← hv]
      exact Submodule.subset_span (Set.mem_range_self i)
    let u : Fin k → L.val := fun i => ⟨v.val i,hp i⟩
    have hu : LinearIndependent K u := LinearIndependent.of_comp L.val.subtype v.property
    exact ⟨⟨u,hu⟩,rfl⟩

variable [Fintype K] [Finite E]

theorem frames_count (hk : k ≤ finrank K E) :
    Nat.card (Frames K E k) = columns (Nat.card K) (finrank K E) k := by
  rw [columns,Nat.card_eq_fintype_card (α := K),← Fin.prod_univ_eq_prod_range]
  exact card_linearIndependent hk

theorem columns_count [FiniteDimensional K E] (hk : k ≤ finrank K E) :
    columns (Nat.card K) (finrank K E) k =
      Nat.card (Plane K E k) * columns (Nat.card K) k k := by
  have : Finite (Submodule K E) := Finite.of_injective (fun S : Submodule K E =>
    (S : Set E)) SetLike.coe_injective
  let : Fintype (Plane K E k) := Fintype.ofFinite _
  rw [← frames_count hk,← Nat.card_congr (Equiv.sigmaFiberEquiv (frameSpan (K := K)
    (E := E) (k := k))),Nat.card_sigma]
  have he (L : Plane K E k) :
      Nat.card {v : Frames K E k // frameSpan v = L} = columns (Nat.card K) k k := by
    rw [frame_fiber,frames_count L.property.ge,L.property]
  simp only [he,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end BoundaryDomains.Phase
