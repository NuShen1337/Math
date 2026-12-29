import Theoretical.Bounds.GramTree.GramStep
import Theoretical.Bounds.GramTree.RankRemainder
import Theoretical.Bounds.LengthForms.RealLength
import Theoretical.Foundations.Tables.Edge

/-! # Real and complex factors by successive orthogonal rescaling -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open scoped Classical

open Matrix
open scoped ComplexOrder

variable {F : Coeff} {ι : Type} [Fintype ι] {d : ℕ}
  {M : Matrix ι ι ℂ} {P : Square d}

theorem continuous_factor (hF : F = .real ∨ F = .complex)
    (h : M.PosSemidef) (hf : Entries F M)
    (hp : IsProjection P) (he : Entries F P) (hd : M.rank ≤ P.rank) :
    ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ P*Z = Z ∧ Zᴴ*Z = M := by
  generalize hn : M.rank = n at hd
  induction n using Nat.strong_induction_on generalizing M P with
  | h n ih =>
    by_cases hm : M = 0
    · exact ⟨0,fun _ _ => F.zero,Matrix.mul_zero _,by rw [hm,Matrix.mul_zero]⟩
    obtain ⟨E,R,x,hx,hxf,_,hr,hpiv,hid⟩ := pivot h hf hm
    have hlt := residual_rank h hx hpiv hid
    rw [hn] at hlt
    obtain ⟨U,hu⟩ := real_length hF hp he (by omega) hx
    obtain ⟨Q,hq⟩ := remove_line hp he hu hx
    have hdrop := hq.rank
    obtain ⟨Z,hz,hqz,hg⟩ := ih _ hlt (residual_psd h hx hpiv hid)
      (residual_entries hf hr hxf) hq.proj hq.field rfl (by omega)
    exact ⟨U*R+Z,gram_step hu hq hr hz hqz hg⟩

theorem continuous_bag (hF : F = .real ∨ F = .complex)
    (h : M.PosSemidef) (hf : Entries F M) (hd : M.rank ≤ d) :
    ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ Zᴴ*Z = M := by
  obtain ⟨Z,hz,_,hm⟩ := continuous_factor hF h hf (projection_one d)
    (admits_one_matrix F) (by simpa only [Matrix.rank_one,Fintype.card_fin] using hd)
  exact ⟨Z,hz,hm⟩

end BoundaryDomains.Bounds.Bag
