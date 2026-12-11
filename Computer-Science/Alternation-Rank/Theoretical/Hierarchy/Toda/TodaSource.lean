import Theoretical.Hierarchy.Toda.TodaSourceModel
import Theoretical.Hierarchy.Toda.TodaDecode
import Theoretical.Hierarchy.Toda.TodaPolynomial
import Theoretical.Hierarchy.Toda.TodaUniform
import Theoretical.Hierarchy.Advice.SharedBooleanSeed
import Theoretical.Hierarchy.Advice.RandomQuery

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BitOracleTime

theorem Poly.comp {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f (g n)) := by
  obtain ⟨p,hp⟩ := hf
  exact (hg.eval p).bound fun n => hp (g n)

namespace Source

variable (S : Source)

theorem ask_exact {n : Nat} (x : Transcript n) (t : Transcript (S.coins.eval n)) :
    (S.ask x t).val = S.gen.generate (beforeInput (List.ofFn x) t) := by
  have length (w : List Bool) (e : w.length = n) :
      (S.gen.generate (beforeInput w t)).length ≤ S.cap n := by
    subst n
    exact RandomQuery.query_length S.gen S.coins w t
  unfold ask
  rw [dite_eq_left (length _ (List.length_ofFn (f := x)))]

theorem of_ph {L : List Bool → Prop} (hl : InPH L) : ∃ R : Source, R.Reduces L := by
  obtain ⟨g,p,ok⟩ := random_parity hl
  let R : Source := ⟨g,p⟩
  have parity : characteristic BitOracleCount.parityLanguage = wordCircuitParity := by
    funext w
    rw [Bool.eq_iff_iff]
    exact @decide_eq_true_iff (BitOracleCount.parityLanguage w) (Classical.propDecidable _)
  have at_size (n : Nat) (w : List Bool) (e : w.length = n) :
      3 * eventCount (Transcript (p.eval n))
        (fun t => wordCircuitParity (g.generate (beforeInput w t)) ≠ characteristic L w) ≤
          Fintype.card (Transcript (p.eval n)) := by
    subst n
    rw [← parity]
    exact ok w
  refine ⟨R,fun n x => ?_⟩
  simp only [reply,ask_exact]
  exact at_size n _ List.length_ofFn

theorem seeds_onto (n : Nat) : Function.Surjective (S.seeds n) :=
  Decode.rows_onto _ (Decode.bits_onto _)

private theorem good_tape {T : Type} [Fintype T] [Nonempty T] (P : T → Prop)
    (b : 9 * eventCount T P ≤ Fintype.card T) : ∃ t, ¬P t := by
  classical
  by_contra! h
  have eq : eventCount T P = Fintype.card T := by
    unfold eventCount
    simp [h]
  rw [eq] at b
  have : 0 < Fintype.card T := Fintype.card_pos
  omega

/-- The same list of reduction tapes works for every word of this length.
The number of copies grows linearly, even though there are 2^n words. -/
theorem simultaneous {L : List Bool → Prop} (h : S.Reduces L) (n : Nat) :
    ∃ s : S.Seeds n, S.Wins L n s := by
  classical
  have bound := majority_simultaneous (fun t x => S.reply x t)
    (fun x : Transcript n => characteristic L (List.ofFn x)) (h n)
  obtain ⟨s,hs⟩ := good_tape _ bound
  exact ⟨s,fun x => Classical.byContradiction fun e => hs ⟨x,e⟩⟩

theorem polynomial_cap : Poly S.cap := Poly.arg.eval _

theorem polynomial_copies : Poly copies :=
  (Poly.const 2).mul ((Poly.const 8).mul (Poly.arg.add (Poly.const 4)))

theorem polynomial_seeds : Poly S.seedBits := polynomial_copies.mul (Poly.arg.eval S.coins)

end Source

end NPOracle.TodaExistential.Timed.PaddedBatch
