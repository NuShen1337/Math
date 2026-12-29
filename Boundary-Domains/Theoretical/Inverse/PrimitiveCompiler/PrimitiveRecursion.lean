import Theoretical.Inverse.PrimitiveCompiler.PrimitiveLoop
import Theoretical.Inverse.PrimitiveCompiler.CalculateComp

/-! # Every primitive recursive function has a finite counter program -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ} {g : Args (n+2) → ℕ}

theorem of_primitive (hf : @Nat.Primrec' n f) : Implements f := by
  induction hf with
  | zero => exact implements_zero
  | succ => exact implements_succ
  | get i => exact implements_get i
  | comp _ _ _ hf hg => exact implements_comp hf hg
  | prec _ _ hf hg => exact implements_prec hf hg

theorem of_primrec (hf : Primrec f) : Implements f := of_primitive (Nat.Primrec'.of_prim hf)

end BoundaryDomains.Counter
