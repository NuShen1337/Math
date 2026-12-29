import Statement.Inverse.CounterCode.DelayCode
import Theoretical.Inverse.PrimitiveCompiler.UnaryBinary

/-! # Computing a lower bound before printing -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ}

theorem delay_computable (hd : Computable D) :
    Computable (fun z : ℕ × ℕ => delay D z.1 z.2) := by
  have hx : Computable (fun z : ℕ × ℕ => z.1+2) :=
    Primrec.nat_add.to_comp.comp .fst (.const 2)
  have h₂ := Primrec.nat_mul.to_comp.comp hx hx
  have h₄ := Primrec.nat_mul.to_comp.comp h₂ h₂
  have hy : Computable (fun z : ℕ × ℕ => z.2+1) :=
    Primrec.nat_add.to_comp.comp .snd (.const 1)
  apply (Primrec.nat_add.to_comp.comp (hd.comp .fst) (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (.const 128) h₄) hy)).of_eq
  intro z
  dsimp [delay]
  ring

theorem delay_lower (D : ℕ → ℕ) (i m : ℕ) :
    D i ≤ delay D i m ∧ 128*(i+2)^4*(m+1) ≤ delay D i m ∧ 128*(m+1) ≤ delay D i m := by
  have hl : 128*1*(m+1) ≤ 128*(i+2)^4*(m+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr (by positivity)))
  unfold delay
  omega

end BoundaryDomains.Counter
