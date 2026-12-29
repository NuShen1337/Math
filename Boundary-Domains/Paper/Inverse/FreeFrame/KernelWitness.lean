import Theoretical.Inverse.FreeFrame.WordTransfer

/-! # Volume II, Proposition 21.3. A finite witness for a common nonzero kernel -/

noncomputable section
namespace BoundaryDomains.Orbit

open Module Short
open scoped InnerProductSpace Classical

variable {V I : Type} {l : ℕ}
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

theorem finite_witness [Fintype V] (p : I → Poly V)
    (hp : ∀ i, ∀ t ∈ p i, t.2.length ≤ l) (U : Operators V E) {x : E} (hx : x ≠ 0)
    (hk : ∀ i, evaluate U x (p i) = 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ ∑ a ∈ Finset.range (l+1), (2*Fintype.card V)^a ∧
      ∃ (A : Operators V (EuclideanSpace ℂ (Fin d))) (v : EuclideanSpace ℂ (Fin d)),
        v ≠ 0 ∧ ∀ i, evaluate A v (p i) = 0 := by
  let K := space U x l
  have : FiniteDimensional ℂ K := space_finite U x l
  let y : K := ⟨x,base_mem U x l⟩
  have hy : y ≠ 0 := fun he => hx (congrArg Subtype.val he)
  have : Nontrivial K := ⟨y,0,hy⟩
  obtain ⟨A,hA⟩ := compressed_words U x l
  have hz (i : I) : evaluate A y (p i) = 0 := by
    apply Subtype.ext
    exact (transfer_poly (A := A) (y := y) K.subtype hA (p i) (hp i)).trans (hk i)
  let T := (stdOrthonormalBasis ℂ K).repr
  obtain ⟨B,hB⟩ := carry_words A y T
  refine ⟨finrank ℂ K,finrank_pos,space_bound U x l,B,T y,?_,?_⟩
  · exact fun he => hy (T.injective (he.trans (map_zero T).symm))
  · intro i
    have hh := transfer_poly (A := A) (U := B) (y := y) (x := T y) (l := l)
      T.toLinearEquiv.toLinearMap (fun w _ => hB w) (p i) (hp i)
    rw [← hh,hz,map_zero]

end BoundaryDomains.Orbit
