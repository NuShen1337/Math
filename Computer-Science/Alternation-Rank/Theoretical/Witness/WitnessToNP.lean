import Theoretical.Rank.PolynomialWitness
import Theoretical.Hierarchy.Toda.TodaUniformTwo

namespace NPOracle.NondeterministicTime.Certificates

open Turing Polynomial BitEmit RawSATBatch SATQueryCertificate ThresholdEncoding
  TodaExistential.Timed

/-- Read a bounded prefix. The unary field identifies the exact end,
including when the chosen witness is empty. -/
def selected (p : Polynomial Nat) (x y : List Bool) :=
  ((CountAccess.argument y).take (CountAccess.index y)).take (p.eval x.length)

theorem selected_le (p : Polynomial Nat) (x y : List Bool) :
    (selected p x y).length ≤ p.eval x.length := List.length_take_le _ _

noncomputable def budget (p : Polynomial Nat) := p + 1 + p

theorem all_lengths (p : Polynomial Nat) (x w : List Bool) (hw : w.length ≤ p.eval x.length) :
    ∃ y : Transcript ((budget p).eval x.length), selected p x (List.ofFn y) = w := by
  let tail := List.replicate (2*(p.eval x.length-w.length)) false
  let packet := unary w.length ++ (w ++ tail)
  have len : packet.length = (budget p).eval x.length := by
    simp only [packet,tail,List.length_append,List.length_replicate,unary_length,
      budget,eval_add,eval_one]
    omega
  have existsBits {n : Nat} (h : packet.length = n) : ∃ y : Transcript n, List.ofFn y = packet := by
    subst n
    exact ⟨packet.get,List.ofFn_get _⟩
  obtain ⟨y,hy⟩ := existsBits len
  refine ⟨y,?_⟩
  rw [hy,selected,CountAccess.argument_eq,CountAccess.index_eq,List.take_left,List.take_of_length_le hw]

theorem prepare (p : Polynomial Nat) :
    ∃ G : Generator, ∀ x y : List Bool,
      G.generate (frame x y) = packWitness x (selected p x y) := by
  let s := fun a : List Bool × List Bool => frame a.1 a.2
  obtain ⟨x,y⟩ := read_frame (w := Prod.fst) (r := Prod.snd) (Writes.input s)
  obtain ⟨i,u⟩ := CountAccess.read y
  obtain ⟨G,h⟩ := (x.length.unary.append x).append ((u.take i).take (x.length.eval p))
  exact ⟨G,fun x y => h (x,y)⟩

theorem simulate (p : Polynomial Nat) (V : List Bool → List Bool → Bool) (hv : PolynomialVerifier V) :
    ∃ (W : Verifier) (clock : Polynomial Nat), ∀ (x : List Bool)
      (y : Transcript ((budget p).eval x.length)),
      W.Runs (clock.eval x.length) (fixedInput x) y (V x (selected p x (List.ofFn y))) := by
  obtain ⟨G,hG⟩ := prepare p
  obtain ⟨B⟩ := hv
  let A := timedGenerator G
  let M := BitMachineCompose.machine A.tm B.tm A.outputAlphabet B.inputAlphabet
  let src := X + 1 + X + budget p
  let mid := X + 1 + X + p
  let clock := G.clock.comp src + B.time.comp mid + 2*mid + 4
  refine ⟨FiniteControl.restrict M A.inputAlphabet B.outputAlphabet,clock,fun x y => ?_⟩
  let w := selected p x (List.ofFn y)
  let u := frame x (List.ofFn y)
  let v := packWitness x w
  have hu : u.length = src.eval x.length := by
    simp only [src,frame,u,List.length_append,unary_length,List.length_ofFn,eval_add,eval_one,eval_X]
  have le : v.length ≤ mid.eval x.length := by
    have hw : w.length ≤ p.eval x.length := selected_le p x _
    rw [show v.length = _ from packWitness_length x w]
    simp only [mid,eval_add,eval_one,eval_X]
    omega
  have first : TM2OutputsInTime A.tm (u.map A.inputAlphabet.symm)
      (some (v.map A.outputAlphabet.symm)) (G.clock.eval u.length) := by
    rw [show v = G.generate u from (hG x (List.ofFn y)).symm]
    exact A.outputsFun u
  let out := [B.outputAlphabet.symm (V x w)]
  have run := BitMachineCompose.run_compose (out := A.outputAlphabet) (inp := B.inputAlphabet)
    _ v out (G.clock.eval u.length) (B.time.eval v.length) first (B.outputsFun (x,w))
  refine FiniteControl.simulate M A.inputAlphabet B.outputAlphabet _ _ _ (haltList M out)
    ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩ rfl (BitMachineCompose.halt_at _ _)
  simp only [clock,eval_add,eval_comp,eval_ofNat,eval_mul,hu]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (nat_polynomial_eval_monotone B.time le)) (Nat.mul_le_mul_left 2 le)) le_rfl

theorem to_np {L : List Bool → Prop} (h : HasPolynomialWitnesses L) : InNP L := by
  obtain ⟨p,V,hv,yes⟩ := h
  obtain ⟨W,c,run⟩ := simulate p V hv
  let P : WitnessProblem := ⟨W,c,budget p⟩
  refine ⟨P,fun x y => ⟨_,run x y⟩,funext fun x => propext ?_⟩
  constructor
  · rintro ⟨y,h⟩
    refine (yes x).mpr ⟨_,selected_le p x (List.ofFn y),?_⟩
    exact (W.circuit_eval _ _ _ _ (run x y)).symm.trans
      (W.circuit_eval (fixedInput x) y (c.eval x.length) true h)
  · intro hx
    obtain ⟨w,hw,acc⟩ := (yes x).mp hx
    obtain ⟨y,hy⟩ := all_lengths p x w hw
    have r := run x y
    rw [hy,acc] at r
    exact ⟨y,r⟩

end NPOracle.NondeterministicTime.Certificates
