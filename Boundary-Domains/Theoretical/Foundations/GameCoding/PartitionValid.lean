import Theoretical.Foundations.GameCoding.PartitionDigits
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Checking one partition code by bounded universal and existential tests -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {u : A → Graph} {v w p : A → ℕ}

theorem Run.colour (hv : Run X v) (hw : Run X w) (hp : Run X p) :
    Run X (fun a => Effective.colour (v a) (w a) (p a)) := by
  exact (hw.ndiv (hv.npow hp)).nmod hv

theorem checks_assignment (hu : Run X u) (hv : Run X v) (hw : Run X w) :
    Computes X (fun a => assignment (u a) (v a) (w a)) := by
  have h₁ : Run X (fun z : (A × ℕ) × ℕ => v z.1.1) := hv.comp Run.fst.left
  have h₂ : Run X (fun z : (A × ℕ) × ℕ => w z.1.1) := hw.comp Run.fst.left
  have h₃ : Run X (fun z : (A × ℕ) × ℕ => u z.1.1) := hu.comp Run.fst.left
  have h₄ : Run X (fun z : A × ℕ => (u z.1).n) := hu.order.comp Run.fst
  have hi : Run X (fun z : (A × ℕ) × ℕ => z.1.2) := Run.fst.right
  have hj : Run X (fun z : (A × ℕ) × ℕ => z.2) := Run.snd
  have hc := (h₁.colour h₂ hj).neqNat hi
  have he := (hi.neqNat hj).not.imp
    (((h₁.colour h₂ hi).neqNat (h₁.colour h₂ hj)).imp (h₃.edge hi hj))
  exact ((hc.ex_lt h₄).all_lt hv).and ((he.all_lt h₄).all_lt hu.order)

end BoundaryDomains.Effective
