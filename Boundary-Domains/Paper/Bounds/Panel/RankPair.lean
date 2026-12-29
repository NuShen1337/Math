import Paper.Bounds.Panel.AttachPair

/-! # Enforcing equal rank with one common spare axis -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem rank_pair (hp : IsProjection P) (hq : IsProjection Q) (ho : P*Q=0)
    (fp : Entries F P) (fq : Entries F Q) (hr : P.rank=Q.rank) (hl : 4*P.rank ≤ d) :
    ∃ W : Table Vertex (d*Factor.copies F),
      Linked F (amplify (Factor.copies F) P) (amplify (Factor.copies F) Q) W := by
  obtain ⟨n,D,hd,fd,hx,hy,hn⟩ := lift_residue hp hq ho fp fq rfl hr.symm hl
  obtain ⟨A,fa,ha,he⟩ := Compiler.basis_at_rank hp fp rfl
  obtain ⟨B,fb,hb,hb'⟩ := Compiler.basis_at_rank hq fq hr.symm
  have hO := congrArg (amplify (Factor.copies F)) ho
  rw [amplify_mul,map_zero] at hO
  have hU := plane_map ha hb
  change plane A = _ at he
  change plane B = _ at hb'
  rw [he,hb'] at hU
  obtain ⟨W,hw,_⟩ := attach_basis hO hU ha hb he hb' fa fb hd fd hx hy hn
    (by rw [Matrix.mul_assoc,ha,Matrix.mul_one])
  exact ⟨W,hw⟩

end BoundaryDomains.Bounds.Panels
