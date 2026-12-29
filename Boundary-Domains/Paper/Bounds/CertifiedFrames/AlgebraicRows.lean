import Paper.Bounds.CertifiedFrames.FullSearch

/-! # The first successful trace yields an orthonormal algebraic frame -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem ready (hc : Input C P) (hp : IsProjection P) (hf : ∀ u v, RealAlg (P u v)) :
    Ready P.rank (oracle C) := by
  obtain ⟨t,B,ht⟩ := full_path (oracle_records hc) hp.positive hf rfl
  exact ⟨Encodable.encode t,by simp [trial,ht]⟩

theorem from_trial {n : ℕ} (h : trial r A n = some B) :
    ∃ t, sweep r A t = some B := by
  unfold trial at h
  cases he : Encodable.decode (α := Trail d r) n with
  | none => rw [he] at h; contradiction
  | some t => exact ⟨t,by rw [he] at h; exact h⟩

theorem from_input (hc : Input C P) (hp : IsProjection P) (hf : ∀ u v, RealAlg (P u v))
    (h : Ready P.rank (oracle C)) :
    ∃ X : Block ℂ d P.rank, Records (frame (oracle C) h) X ∧
      (∀ u v, RealAlg (X u v)) ∧ Xᴴ*X = 1 ∧ X*Xᴴ = P := by
  have h₁ : trial P.rank (oracle C) (Nat.find h) = some (frame (oracle C) h) :=
    (Option.some_get (Nat.find_spec h)).symm
  obtain ⟨t,ht⟩ := from_trial h₁
  obtain ⟨X,hx,hf',hg⟩ := sweep_sound (oracle_records hc) hp.positive hf rfl ht
  have hr : Xᴴ.rank = P.rank := by
    rw [← rank_conjTranspose_mul_self,conjTranspose_conjTranspose,hg]
  refine ⟨X,hx,hf',?_,hg⟩
  have h' : IsProjection ((Xᴴ)ᴴ*Xᴴ) := by rwa [conjTranspose_conjTranspose,hg]
  simpa only [conjTranspose_conjTranspose] using coisometry hr h'

end BoundaryDomains.Bounds.FrameCode
