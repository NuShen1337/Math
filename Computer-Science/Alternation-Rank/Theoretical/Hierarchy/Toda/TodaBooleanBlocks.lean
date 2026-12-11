import Theoretical.Hierarchy.Toda.TodaBooleanBlocksModel
import Theoretical.Hierarchy.Toda.TodaDecode
import Theoretical.Hierarchy.Toda.TodaPolynomial

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue Function

theorem layout_exists (A : PolynomialSATBatchDecision) : Nonempty (Layout A) := by
  obtain ⟨p,hp⟩ := ((Poly.fixed A).add (Poly.first A)).add (Poly.second A)
  exact ⟨⟨p,fun n => (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hp n)),
    fun n => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (hp n)),
    fun n => (Nat.le_add_left _ _).trans (hp n)⟩⟩

private theorem lift_bits {U V X Y : Type} {f : X → U} {g : Y → V} (hf : Surjective f)
    (hg : Surjective g) (p : U → V → Prop) :
    (∃ x, ∀ y, p (f x) (g y)) ↔ (∃ u, ∀ v, p u v) :=
  (exists_congr (fun x => (hg.forall (p := p (f x))).symm)).trans (hf.exists (p := fun u => ∀ v, p u v)).symm

variable {A : PolynomialSATBatchDecision} (D : Layout A) (F : ∀ m, FieldEncoding m)

theorem Layout.correct (hA : Accurate A) (n : Nat) :
    ∃ t : D.Block n, D.Correct F n t := by
  obtain ⟨s,hs⟩ := two_blocks A F hA n
  obtain ⟨t,rfl⟩ := Decode.front_onto (D.fixed n) (Decode.tapes_onto A n) s
  refine ⟨t,fun w b => ?_⟩
  have forward (c : Bool) :
      (∃ u, ∀ v, D.test F t w c u v = true) ↔ c = wordCircuitParity w.val :=
    (lift_bits (Decode.front_onto (D.first n) (Decode.claim_onto A n))
      (Decode.front_onto (D.second n) (Decode.challenge_onto A n))
      (fun u v => passes A F (Decode.front (D.fixed n) (Decode.tapes A n) t)
        (Layout.target w) c u v = true)).trans (hs (Layout.target w) w.property c).1
  refine ⟨forward b,?_⟩
  have flip (x y : Bool) : (!x) ≠ y ↔ x = y := by cases x <;> cases y <;> decide
  simpa only [not_exists,not_forall,Bool.not_eq_true,flip] using not_congr (forward (!b))

theorem parity_bit_blocks (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (layout : Layout B), Accurate B ∧
      ∀ (fields : ∀ m, FieldEncoding m) (n : Nat), ∃ t, layout.Correct fields n t := by
  obtain ⟨B,hB,_⟩ := parity_advice h
  obtain ⟨layout⟩ := layout_exists B
  exact ⟨B,layout,hB,fun f => layout.correct f hB⟩

end NPOracle.TodaExistential.Timed.PaddedBatch
