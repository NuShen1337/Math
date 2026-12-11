import Theoretical.Hierarchy.Advice.UniformAdviceClock
import Theoretical.Hierarchy.Advice.UniformAdviceCorrect

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

variable {X : Type} {s : X → List Bool} {n : X → Nat}

open BitOracleTime BitOracleCount

attribute [local irreducible] positions rowBits evidenceBits slots width limit
  degreeBound selectedParityFieldWidth adviceTapeCount parityRepeats

private theorem length_poly {f : Nat → Nat}
    (h : Counts (id : List Bool → List Bool) (fun w => f w.length)) : Poly f := by
  obtain ⟨p,hp⟩ := h.bound
  exact ⟨p,fun n => by simpa using hp (List.replicate n false)⟩

private theorem shorten {m : X → Nat} (hm : Counts s m) (le : ∀ a, m a ≤ n a)
    (b : ∀ a, Transcript (n a)) (hb : Writes s (fun a => List.ofFn (b a))) :
    Writes s (fun a => List.ofFn (padCoinPrefix (le a) (b a))) := by
  apply Writes.digits hm
  exact Tests.digit (f := fun z : Rows m => b z.1) (hb.row m)
    (fun z => z.2.castLE (le z.1)) (Counts.column s m)

private theorem onto {m n : Nat} (le : m ≤ n) :
    Function.Surjective (padCoinPrefix le) :=
  Decode.front_onto le (Decode.bits_onto m)

variable (A : PolynomialSATBatchDecision)

theorem padded {a p : Nat → Nat}
    (ha : ∀ n, rowBits A n ≤ a n) (hp : ∀ n, evidenceBits A n ≤ p n) :
    Tests (input (a := a) (p := p)) (fun z => verifyBits A z.1 z.2.1
      (padCoinPrefix (ha z.1) z.2.2.1) z.2.2.2.1 (padCoinPrefix (hp z.1) z.2.2.2.2)) := by
  obtain ⟨hx,hr,hg,he⟩ := parse (a := a) (p := p)
  have hn : Counts (input (a := a) (p := p)) Sigma.fst :=
    hx.length.same (fun _ => List.length_ofFn)
  obtain ⟨rows,ev⟩ := advice_size_writer A hn
  exact verify_writer A hn (fun z => z.2.1) hx _
    (shorten rows (fun z => ha z.1) (fun z => z.2.2.1) hr) hg _
    (shorten ev (fun z => hp z.1) (fun z => z.2.2.2.2) he)

/-- The existentially fixed sample has polynomial length. Shorter
encodings are read as prefixes, so padding introduces no new answers. -/
theorem two_sided_of_accurate (h : Accurate A) : TwoSidedAdvice parityLanguage := by
  obtain ⟨rows,ev,_⟩ := timed A
  obtain ⟨a,ha⟩ := length_poly rows
  obtain ⟨p,hp⟩ := length_poly ev
  obtain ⟨V,hV⟩ := padded A ha hp
  refine ⟨a,p,V,fun n => ?_⟩
  obtain ⟨advice,cert⟩ := correct A n (selected A h n)
  obtain ⟨row,hr⟩ := onto (ha n) advice
  refine ⟨row,fun x b => ?_⟩
  have eq (w : List Bool) : characteristic parityLanguage w = wordCircuitParity w :=
    Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))
  rw [eq,← cert x b]
  have accepts (y : Transcript (p.eval n)) :
      V.generate (certificateInput (List.ofFn x) (List.ofFn row) b (List.ofFn y)) = [true] ↔
      verifyBits A n x advice b (padCoinPrefix (hp n) y) = true := by
    have e := hV ⟨n,x,row,b,y⟩
    change V.generate (certificateInput _ _ _ _) =
      [verifyBits A n x (padCoinPrefix (ha n) row) b (padCoinPrefix (hp n) y)] at e
    rw [e,hr,List.cons.injEq]
    simp
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(accepts y).mp hy⟩
  · rintro ⟨v,hv⟩
    obtain ⟨y,rfl⟩ := onto (hp n) v
    exact ⟨y,(accepts y).mpr hv⟩

theorem two_sided (h : InBPPNPBatch parityLanguage) : TwoSidedAdvice parityLanguage := by
  obtain ⟨B,ok,_⟩ := parity_advice h
  exact two_sided_of_accurate B ok

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
