import Theoretical.Foundations.SingleProjection.SpectralHalf

/-! # Removing the corner does not alter the overlap with a supported projection -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Forms Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {P E T : Square d}

theorem supported_trace (he : IsProjection E) (ht : IsProjection T)
    (het : E*T = T) : (E*P*E*T).trace = (P*T).trace := by
  have hte : T*E = T := by
    have h := congrArg Matrix.conjTranspose het
    rwa [conjTranspose_mul,he.hermitian,ht.hermitian] at h
  rw [Matrix.mul_assoc _ E,het,Matrix.mul_assoc,trace_mul_comm E,Matrix.mul_assoc,hte]

theorem supported_rounding [NeZero d] (hp : IsProjection P) (he : IsProjection E) :
    let C := E*P*E
    let H : C.IsHermitian := (compression_positive hp he).1.isHermitian
    let T := resolve H.eigenvectorUnitary (fun i => if H.eigenvalues i < 1/2 then 0 else 1)
    IsProjection T ∧ E*T = T ∧ trSquare (P-T) ≤ 3*(P*(1-E)).trace.re := by
  intro C H T
  obtain ⟨hc,hn⟩ := compression_positive hp he
  obtain ⟨ht,⟨M,hm⟩,hb⟩ := half_projection hc hn
  have hM : C*M = T := hm
  have hs : E*T = T := by
    rw [← hM,← Matrix.mul_assoc]
    unfold C
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he.idem]
  obtain ⟨hr,hu⟩ := compression_trace hp he
  have hh : C.trace.re+T.trace.re-2*(C*T).trace.re ≤ 2*(C.trace.re-trSquare C) := hb
  have hx : (P*(1-E)).trace.re = P.trace.re - C.trace.re := by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re]
    exact congrArg (P.trace.re - ·) hr.symm
  have hct : (C*T).trace = (P*T).trace := supported_trace he ht hs
  rw [hct] at hh
  change C.trace.re - trSquare C ≤ (P*(1-E)).trace.re at hu
  refine ⟨ht,hs,?_⟩
  rw [trSquare_sub,Forms.tprod,show trSquare P = P.trace.re by rw [trSquare,hp.idem],
    show trSquare T = T.trace.re by rw [trSquare,ht.idem]]
  linarith

end BoundaryDomains.OrderAudit
