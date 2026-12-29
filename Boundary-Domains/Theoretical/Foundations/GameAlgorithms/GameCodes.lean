import Statement.Foundations.GameAlgorithms.GameAlgorithm
import Theoretical.Foundations.Oracle.NatRules
import Statement.Foundations.Oracle.JumpData

/-! # Ordinary computability for game inputs and the universal program -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation

variable {H : Games}

theorem execute_partrec : Partrec execute := by
  exact Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    Computable.id

theorem triple_computation {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) : Run Zero f := by
  apply Run.codes.mp
  apply Run.of_computable
  exact hf.comp ((Computable.fst.comp Computable.unpair).pair
    (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))

theorem five_computation {f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ} (hf : Computable f) : Run Zero f := by
  apply Run.codes.mp
  apply Run.of_computable
  have h := Computable.snd.comp Computable.unpair
  have k := Computable.fst.comp Computable.unpair
  exact hf.comp (k.pair ((k.comp h).pair ((k.comp (h.comp h)).pair
    (Computable.unpair.comp (h.comp (h.comp h))))))

theorem ordinary_test {r : ℕ × ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ f : ℕ × ℕ × ℕ → ℕ, Computable f ∧ ∀ p, f p = 0 ↔ r p := by
  obtain ⟨F,hF,he⟩ := hr
  refine ⟨fun p => F (Nat.pair p.1 (Nat.pair p.2.1 p.2.2)),?_,?_⟩
  · exact hF.computable.comp (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).to_comp
  · rintro ⟨a,b,c⟩
    have hi : F (Nat.pair a (Nat.pair b c)) = flag r (a,b,c) := by
      have hc : (read (Nat.pair a (Nat.pair b c)) : ℕ × ℕ × ℕ) = (a,b,c) := by
        change ((Nat.pair a (Nat.pair b c)).unpair.1,
          (Nat.pair a (Nat.pair b c)).unpair.2.unpair) = _
        simp
      exact (he _).trans (congrArg _ hc)
    simp [hi,flag]

end BoundaryDomains.Effective
