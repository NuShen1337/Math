import Theoretical.Bounds.GramTree.RankRemainder
import Theoretical.Bounds.GramTree.GramStep
import Theoretical.Bounds.LengthForms.SelectedLength

/-! # Gram factorization inside a projection of prescribed rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem inside_bag (meyer : MeyerDiagonal) (h : M.PosSemidef) (hf : Entries F M)
    (hp : IsProjection P) (he : Entries F P) (hd : M.rank + extra F ≤ P.rank) :
    ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ P*Z = Z ∧ Zᴴ*Z = M := by
  generalize hn : M.rank = n at hd
  induction n using Nat.strong_induction_on generalizing M P with
  | h n ih =>
    by_cases hm : M = 0
    · exact ⟨0,fun _ _ => F.zero,Matrix.mul_zero _,by rw [hm,Matrix.mul_zero]⟩
    obtain ⟨E,R,x,hx,hxf,_,hr,hpiv,hid⟩ := pivot h hf hm
    have hrank := residual_rank h hx hpiv hid
    rw [hn] at hrank
    obtain ⟨U,hu⟩ := select_length meyer hp he (by omega) hx hxf
    obtain ⟨Q,hq⟩ := remove_line hp he hu hx
    have hdrop := hq.rank
    obtain ⟨Z,hz,hqz,hg⟩ := ih _ hrank (residual_psd h hx hpiv hid)
      (residual_entries hf hr hxf) hq.proj hq.field rfl (by omega)
    exact ⟨U*R+Z,gram_step hu hq hr hz hqz hg⟩

end BoundaryDomains.Bounds.Bag
