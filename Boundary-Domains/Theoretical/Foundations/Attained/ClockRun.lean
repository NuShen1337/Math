import Theoretical.Foundations.Attained.ClockWidth

/-! # Effective construction of sign masks and output words -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y n : A → ℕ} {T : A → Graph}

theorem forward_run (hn : Run Zero n) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => forwardArc (n u) (x u) (y u)) := by
  have hw := width_run.comp hn
  exact (hw.nle hx).and ((hx.nlt (hw.nadd hn)).and (hy.neqNat (hx.nadd hn)))

theorem reverse_run (hn : Run Zero n) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => reverseArc (n u) (x u) (y u)) := by
  have hw := width_run.comp hn
  exact (forward_run hn hx hy).or ((hx.nlt hw).and ((hx.nlt hy).and
    (hy.nlt (hw.nadd hn))))

theorem record_run (ht : Run Zero T) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => recordBit (T u) (x u) (y u)) := by
  have hn := ht.order
  have hw := width_run.comp hn
  have hclock := (hy.nlt hw).and
    ((((Run.const 2).nmul hx).nadd (Run.const 1)).bit ((hw.nsub (Run.const 1)).nsub hy))
  have hmark := (hw.nle hy).and ((hy.nlt (hw.nadd hn)).and
    ((((hy.nsub hw).neqNat hx).not).and (ht.edge hx (hy.nsub hw)).not))
  exact hclock.or (hmark.or (hy.neqNat (hw.nadd (hn.nadd hx))))

theorem start_run (ht : Run Zero T) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => startBit (T u) (x u) (y u)) :=
  record_run ht hx (((length_run.comp ht.order).nsub (Run.const 1)).nsub hy)

end BoundaryDomains.Attained
