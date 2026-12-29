import Paper.Inverse.SoftReward.RealAnswers
import Theoretical.Inverse.SoftRegisters.PrepareCross

/-! # Exact rational payment on every multiple of a single order -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem rational_payment (hn : 0 < n) {f : Fin n → Square d} (h : Perfect G f)
    (m : ℕ) (hm : (d+d)*4*G.len ∣ m) :
    ∃ P Z V : Square m, Registers .rational P Z V ∧ G.ranks P Z V=0 ∧ P.rank*G.len=m := by
  obtain ⟨k,hk⟩ := hm
  have ht : 0 < (tau n:ℝ) := by exact_mod_cast (tau_bounds n).1
  obtain ⟨g,hg,hf,he⟩ := rational_answers (h.multiple k) ht
  obtain ⟨P,Z,V,hr,hu,hv⟩ := certified hn hg hf he
  rw [hk,show (d+d)*4*G.len*k=(d*k+d*k)*4*G.len by ring]
  exact ⟨P,Z,V,hr,hu,by rw [hv]⟩

end BoundaryDomains.Payment
