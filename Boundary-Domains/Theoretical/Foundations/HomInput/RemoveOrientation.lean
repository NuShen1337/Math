import Theoretical.Foundations.HomInput.RuleOutLoops

/-! # Symmetrizing the input inserts only adjoint equations -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem forget_direction (Y : Graph) (h : ¬diagonal k) :
    assignment (relation k) Y.G.Adj ↔ Attained.maps Y (symmetricPart k) := by
  rw [← projection_rows]
  constructor
  · rintro ⟨d,hd,P,hp,hs,he⟩
    refine ⟨d,hd,P,hp,hs,?_⟩
    rintro x y ⟨_,hxy|hyx⟩ a b hn
    · exact he x y hxy a b hn
    have hm := congrArg Matrix.conjTranspose
      (he y x hyx b a (fun hba => hn hba.symm))
    rwa [conjTranspose_mul,(hp x a).hermitian,(hp y b).hermitian,conjTranspose_zero] at hm
  · rintro ⟨d,hd,P,hp,hs,he⟩
    refine ⟨d,hd,P,hp,hs,?_⟩
    intro x y hr
    apply he x y
    have hne : x ≠ y := by
      rintro rfl
      exact h ⟨x.val,x.isLt,hr⟩
    exact ⟨hne,.inl hr⟩

theorem assignment_iff (Y : Graph) (k : ℕ) :
    assignment (relation k) Y.G.Adj ↔ Attained.maps Y (decode Y.n k) := by
  unfold decode
  split
  · exact iff_of_false (diagonal_obstruction Y ‹_›) (clique_obstruction Y)
  · exact forget_direction Y ‹_›

end BoundaryDomains.HomInput
