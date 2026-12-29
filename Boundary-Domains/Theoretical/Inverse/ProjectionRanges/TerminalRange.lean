import Theoretical.Foundations.Coefficients.ColumnSupport

/-! # Projection ranges of a scaled embedding and its terminal columns -/

noncomputable section
namespace BoundaryDomains.Common

open Matrix
open scoped Matrix Classical

variable {D d m n : ℕ} {B : Block ℂ D d} {K : Block ℂ d D} {T : Square D}

theorem left_scale (hm : 0 < m) (hb : Bᴴ * B = (m:ℂ) • (1 : Square d)) :
    ((m:ℂ)⁻¹ • Bᴴ) * B = (1 : Square d) := by
  rw [Matrix.smul_mul,hb,inv_smul_smul₀ (by exact_mod_cast hm.ne')]

theorem embedded_rank (hm : 0 < m) (hb : Bᴴ * B = (m:ℂ) • (1 : Square d))
    (Y : Block ℂ d n) : (B * Y).rank = Y.rank := by
  refine le_antisymm (rank_mul_le_right _ _) ?_
  have h := rank_mul_le_right ((m:ℂ)⁻¹ • Bᴴ) (B * Y)
  rwa [← Matrix.mul_assoc,left_scale hm hb,Matrix.one_mul] at h

theorem terminal_range {P : Square d} (hk : T = B * K) (hpk : P * K = K)
    (ht : T * (B * P) = B * P) (x : Fin D → ℂ) :
    T *ᵥ x = x ↔ ∃ y : Fin d → ℂ, P *ᵥ y = y ∧ B *ᵥ y = x := by
  constructor
  · intro hx
    exact ⟨K *ᵥ x,by rw [mulVec_mulVec,hpk],by rw [mulVec_mulVec,← hk,hx]⟩
  · rintro ⟨y,hy,rfl⟩
    have h := congrArg (fun Z : Block ℂ D d => Z *ᵥ y) ht
    simpa only [← mulVec_mulVec,hy] using h

theorem project_from_terminal_range (hm : 0 < m) (hb : Bᴴ * B = (m:ℂ) • (1 : Square d))
    (hT : IsProjection T) (hk : T = B * K) :
    ∃ P : Square d, IsProjection P ∧ P.rank = T.rank ∧
      (∀ A : Square d, A * K = 0 → A * P = 0) ∧
      ∀ x : Fin D → ℂ, T *ᵥ x = x ↔ ∃ y : Fin d → ℂ, P *ᵥ y = y ∧ B *ᵥ y = x := by
  obtain ⟨P,W,hp,-,-,he,hw,hr⟩ := Factor.range_matrix (A := K) (F := .complex)
    (fun _ _ => trivial)
  refine ⟨P,hp,by rw [hk,embedded_rank hm hb,hr],?_,terminal_range hk he ?_⟩
  · intro A ha
    rw [← hw,← Matrix.mul_assoc,ha,Matrix.zero_mul]
  · rw [← hw,← Matrix.mul_assoc B,← hk,← Matrix.mul_assoc,hT.idem]

theorem terminal_from_project_range (hm : 0 < m) (hb : Bᴴ * B = (m:ℂ) • (1 : Square d))
    {P : Square d} (hp : IsProjection P) :
    ∃ T : Square D, IsProjection T ∧ T.rank = P.rank ∧
      (∀ x : Fin D → ℂ, T *ᵥ x = x ↔ ∃ y : Fin d → ℂ, P *ᵥ y = y ∧ B *ᵥ y = x) ∧
      ∃ K : Block ℂ d D, T = B * K ∧ ∀ A : Square d, A * P = 0 → A * K = 0 := by
  obtain ⟨T,W,hT,-,-,he,hw,hr⟩ := Factor.range_matrix (A := B*P) (F := .complex)
    (fun _ _ => trivial)
  have hk : T = B * (P * W) := by rw [← Matrix.mul_assoc,hw]
  have hpk : P * (P * W) = P * W := by rw [← Matrix.mul_assoc,hp.idem]
  refine ⟨T,hT,hr.trans (embedded_rank hm hb _),terminal_range hk hpk he,P*W,hk,?_⟩
  intro A ha
  rw [← Matrix.mul_assoc,ha,Matrix.zero_mul]

theorem terminal_from_project (hm : 0 < m) (hb : Bᴴ * B = (m:ℂ) • (1 : Square d))
    {P : Square d} (hp : IsProjection P) :
    ∃ T : Square D, IsProjection T ∧ T.rank = P.rank ∧
      ∃ K : Block ℂ d D, T = B * K ∧ ∀ A : Square d, A * P = 0 → A * K = 0 := by
  obtain ⟨T,hT,hr,-,h⟩ := terminal_from_project_range hm hb hp
  exact ⟨T,hT,hr,h⟩

end BoundaryDomains.Common
