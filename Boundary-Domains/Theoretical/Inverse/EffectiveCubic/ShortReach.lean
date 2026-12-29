import Theoretical.Inverse.EffectiveCubic.RingNeighbors
import Theoretical.Inverse.Girth.ReachCard

/-! # Iterated neighbor unions compute the short-walk test -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph SimpleGraph.Walk Cubic Finset

variable {n r : ℕ} {M : Pairs n} {x y : Site n}

theorem mem_shortWalks : y ∈ shortWalks M x r ↔ y ∈ near (withPairs M) x r := by
  induction r generalizing y with
  | zero =>
    rw [shortWalks,mem_singleton,mem_near]
    constructor
    · rintro rfl
      exact ⟨.nil,le_rfl⟩
    rintro ⟨p,h⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at h
  | succ r ih =>
    rw [shortWalks,mem_insert,mem_biUnion,mem_near]
    constructor
    · rintro (rfl|⟨z,hz,h⟩)
      · exact ⟨.nil,Nat.zero_le _⟩
      obtain ⟨p,hp⟩ := mem_near.mp (ih.mp hz)
      exact ⟨p.concat (mem_contacts.mp h),by simpa using hp⟩
    rintro ⟨p,hp⟩
    have hm : ∃ q : (withPairs M).Walk y x, q.length ≤ r+1 :=
      ⟨p.reverse,by simpa using hp⟩
    obtain ⟨q,hq⟩ := hm
    cases q with
    | nil => exact Or.inl rfl
    | @cons y z x e q =>
      exact Or.inr ⟨z,ih.mpr (mem_near.mpr ⟨q.reverse,by simpa using hq⟩),
        mem_contacts.mpr e.symm⟩

end BoundaryDomains.CodeGraph
