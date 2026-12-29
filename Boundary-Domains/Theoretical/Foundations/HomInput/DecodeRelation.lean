import Statement.Foundations.HomInput.NamedRelations
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # A single adjacency-bit algorithm handles all directed matrices -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem bit_read {A : Type} [Alphabet A] {f i j : A → ℕ}
    (hf : Run Zero f) (hi : Run Zero i) (hj : Run Zero j) :
    Computes Zero (fun a => entry (f a) (i a) (j a)) :=
  hf.unpair.right.bit ((hi.nmul hf.unpair.left).nadd hj)

theorem read_diagonal : Computes Zero diagonal :=
  (bit_read Run.fst Run.snd Run.snd).ex_lt Run.id.unpair.left

theorem read_symmetric : Run Zero symmetricPart := by
  refine Run.graph Run.id.unpair.left ?_
  have h : Run Zero (fun u : ℕ × ℕ × ℕ => u.1.unpair.1) := Run.fst.unpair.left
  refine ((Run.snd.left.nlt h).and ((Run.snd.right.nlt h).and
    ((Run.snd.left.neqNat Run.snd.right).not.and
      ((bit_read Run.fst Run.snd.left Run.snd.right).or
        (bit_read Run.fst Run.snd.right Run.snd.left))))).ext ?_
  rintro ⟨k,i,j⟩
  constructor
  · rintro ⟨hi,hj,hn,hb⟩
    exact ⟨hi,hj,fun e => hn (congrArg Fin.val e),hb⟩
  · rintro ⟨hi,hj,hn,hb⟩
    exact ⟨hi,hj,fun e => hn (Fin.ext e),hb⟩

theorem read_code (n : ℕ) : Run Zero (decode n) :=
  read_diagonal.ite (Run.const _) read_symmetric

end BoundaryDomains.HomInput
