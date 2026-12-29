import Theoretical.Foundations.FiniteTestFormula.WordPrefix
import Theoretical.Foundations.FiniteTestFormula.RatioBits
import Theoretical.Foundations.FiniteTestFormula.WordTerms

/-! # The machine emits the canonical rational literal, including its sign -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem emit_ratio (hn : Quick S n) :
    Emit S (fun a => ratCode ((n a:ℚ)/11)) := by
  have hg := gcd_eleven hn
  apply (((emit_binary (hn.div hg)).append (emit_binary (.const 0))).append
    (emit_binary ((Quick.const 11).div hg))).ext
  intro a
  have h (u : ℕ) : (-(u:ℤ)).toNat = 0 := by omega
  simp only [ratCode,numerator_eleven,denominator_eleven,Int.toNat_natCast,h]

theorem writes_ratio (hn : Quick S n) :
    Writes S (fun a => Term.const ((n a:ℚ)/11)) :=
  (Emit.literal [false,true]).append (emit_ratio hn)

end BoundaryDomains.Bounded
