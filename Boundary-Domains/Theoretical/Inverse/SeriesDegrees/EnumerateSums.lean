import Theoretical.Inverse.SeriesDegrees.PrefixCertificates
import Theoretical.Inverse.SeriesDegrees.ArraySearch

/-! # Lower cuts of a family of nonnegative summable series -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem list_tsum {v : A → ℕ → ℝ}
    (h : Lists X (fun p : (A × ℕ) × ℚ => (p.2:ℝ) < v p.1.1 p.1.2))
    (hp : ∀ a i, 0 ≤ v a i) (hs : ∀ a, Summable (v a)) :
    Lists X (fun p : A × ℚ => (p.2:ℝ) < ∑' i, v p.1 i) := by
  exact (finite_certificate_search h).exists_code.ext
    (fun p => (prefix_certificates (hp p.1) (hs p.1) p.2).symm)

end BoundaryDomains.Effective
