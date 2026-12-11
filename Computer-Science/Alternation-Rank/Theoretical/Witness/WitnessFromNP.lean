import Theoretical.Witness.WitnessToNP

namespace NPOracle.NondeterministicTime.Certificates

open Turing Polynomial BitEmit RawSATBatch SATQueryCertificate ThresholdEncoding
  TodaExistential.Timed

variable (P : WitnessProblem)

theorem pad_input :
    ∃ G : Generator, ∀ x y : List Bool,
      G.generate (packWitness x y) = frame x (List.ofFn (RawPorts.fit (P.witness.eval x.length) y)) := by
  let s := fun a : List Bool × List Bool => frame a.1 a.2
  obtain ⟨x,y⟩ := read_frame (w := Prod.fst) (r := Prod.snd) (Writes.input s)
  obtain ⟨G,h⟩ := (x.length.unary.append x).append (RawPorts.fit_writer y (x.length.eval P.witness))
  exact ⟨G,fun x y => h (x,y)⟩

/-- The verifier for bounded certificates has to halt on every length.
Fill a short witness with zeroes and use the prescribed prefix on longer
inputs. Both are actual assignments to the fixed-width verifier. -/
theorem from_np {L : List Bool → Prop} (h : InNP L) : HasPolynomialWitnesses L := by
  obtain ⟨D,total,rfl⟩ := h
  obtain ⟨G,hG⟩ := pad_input D
  choose f run using total
  let verify := fun x y => f x (RawPorts.fit (D.witness.eval x.length) y)
  refine ⟨D.witness,verify,?_,fun x => ?_⟩
  · let A := timedGenerator G
    let B := D.verifier
    let M := BitMachineCompose.machine A.tm B.tm A.outputAlphabet B.input
    let mid := X + 1 + X + D.witness
    let time := G.clock + D.clock + 2*mid + 4
    refine ⟨{
      tm := BitMachineClean.machine M (BitMachineClean.workSlots M)
      inputAlphabet := A.inputAlphabet
      outputAlphabet := B.output
      time := BitMachineClean.clock M time
      outputsFun := fun ⟨x,y⟩ => ?_ }⟩
    let s := packWitness x y
    let w := RawPorts.fit (D.witness.eval x.length) y
    let u := frame x (List.ofFn w)
    have le : x.length ≤ s.length := by
      rw [show s.length = _ from packWitness_length x y]
      omega
    have len : u.length ≤ mid.eval s.length := by
      have eq : u.length = mid.eval x.length := by
        simp only [u,frame,List.length_append,unary_length,List.length_ofFn,
          mid,eval_add,eval_one,eval_X]
      rw [eq]
      exact nat_polynomial_eval_monotone mid le
    have first : TM2OutputsInTime A.tm (s.map A.inputAlphabet.symm)
        (some (u.map A.outputAlphabet.symm)) (G.clock.eval s.length) := by
      rw [show u = G.generate s from (hG x y).symm]
      exact A.outputsFun s
    apply Classical.choice
    obtain ⟨d,ran,halt,out⟩ := run x w
    obtain ⟨e,⟨steps⟩,done,ans⟩ := Ports.sequence_run (out := A.outputAlphabet) (inp := B.input)
      _ u _ _ first ran halt
    have cost : G.clock.eval s.length + D.clock.eval x.length + 2*u.length + 4 ≤
        time.eval s.length := by
      simp only [time,eval_add,eval_ofNat,eval_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (nat_polynomial_eval_monotone D.clock le)) (Nat.mul_le_mul_left _ len)) le_rfl
    obtain ⟨clean⟩ := BitMachineClean.clean_clock M (s.map A.inputAlphabet.symm) e (time.eval s.length)
      ⟨⟨steps.toEvalsTo,steps.steps_le_m.trans cost⟩⟩ done
    have reply : e.stk M.k₁ = [B.output.symm (verify x y)] := ans.trans out
    rw [reply,List.length_map] at clean
    change Nonempty (TM2OutputsInTime _ _ _ ((BitMachineClean.clock M time).eval s.length))
    simp only [BitMachineClean.clock,eval_add,eval_mul,eval_X,eval_C,eval_ofNat,eval_one]
    exact ⟨clean⟩
  · constructor
    · rintro ⟨z,hz⟩
      refine ⟨List.ofFn z,by simp,?_⟩
      unfold verify
      rw [RawPorts.fit_exact]
      exact (D.verifier.circuit_eval _ _ _ _ (run x z)).symm.trans
        (D.verifier.circuit_eval (fixedInput x) z (D.clock.eval x.length) true hz)
    · rintro ⟨w,_,hw⟩
      have r := run x (RawPorts.fit (D.witness.eval x.length) w)
      unfold verify at hw
      rw [hw] at r
      exact ⟨_,r⟩

theorem witnesses_iff_np (L : List Bool → Prop) : HasPolynomialWitnesses L ↔ InNP L :=
  ⟨to_np,from_np⟩

theorem np_preimage {L K : List Bool → Prop} (red : PolyReduces L K) (h : InNP K) : InNP L :=
  to_np ((from_np h).of_reduction red)

theorem np_collapse {K : List Bool → Prop} (hard : NEXP₂Hard K) (h : InNP K) :
    ∀ L, NEXP₂ L → InNP L := fun L hl => np_preimage (hard L hl) h

end NPOracle.NondeterministicTime.Certificates
