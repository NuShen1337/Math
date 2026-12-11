import Theoretical.Hierarchy.Toda.TodaRawPorts
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.TodaExistential.Timed.RawPorts

open Turing Polynomial BitEmit RawSATBatch SATQueryCertificate BinaryResidue
open Ports (pack packet_writer)

private noncomputable def time : Polynomial Nat := X + X + 4 + clock + 1

private noncomputable def clean :=
  BitMachineClean.machine (Ports.machine verifier) (BitMachineClean.workSlots (Ports.machine verifier))

private theorem clean_run (w : List Bool) (x : Transcript w.length) :
    let mid := pack w (List.ofFn x) [] []
    Nonempty (TM2OutputsInTime clean mid (some [rawParityWitness w x])
      ((BitMachineClean.clock (Ports.machine verifier) time).eval mid.length)) := by
  intro mid
  obtain ⟨d,run,halt,out⟩ := Ports.simulate verifier (evaluate w x)
  have hw : w.length ≤ mid.length := by
    simp only [mid,pack,List.length_append,Ports.packet_length,List.length_ofFn,List.length_nil]
    omega
  have ticks : w.length + (List.ofFn x).length + ([] : List Bool).length + ([] : List Bool).length +
      4 + clock.eval w.length + 1 ≤ time.eval mid.length := by
    refine le_trans ?_ (nat_polynomial_eval_monotone time hw)
    simp [time]
  obtain ⟨steps⟩ := run
  have h := BitMachineClean.clean_clock (Ports.machine verifier) mid d (time.eval mid.length)
    ⟨⟨steps.toEvalsTo,steps.steps_le_m.trans ticks⟩⟩ halt
  rw [out] at h
  simp only [BitMachineClean.clock,eval_add,eval_mul,eval_C,eval_X,eval_ofNat,eval_one]
  exact h

private theorem prepared {w : List Bool → List Bool}
    {x : (u : List Bool) → Transcript (w u).length}
    (h : Writes id (fun u => pack (w u) (List.ofFn (x u)) [] [])) :
    Tests id (fun u => rawParityWitness (w u) (x u)) := by
  obtain ⟨G,hG⟩ := h
  let A := timedGenerator G
  let inp : clean.Γ clean.k₀ ≃ Bool := Equiv.refl Bool
  let M := BitMachineCompose.machine A.tm clean A.outputAlphabet inp
  let p := BitMachineClean.clock (Ports.machine verifier) time
  let b := BitMachineCompose.sizeBound A
  let t := G.clock + p.comp b + 2*b + 4
  let H : Generator := {
    machine := M
    inputBool := G.inputBool
    outputBool := rfl
    generate := fun u => [rawParityWitness (w u) (x u)]
    clock := t
    runs := by
      intro u
      have second : Nonempty (TM2OutputsInTime clean ((G.generate u).map inp.symm)
          (some [rawParityWitness (w u) (x u)]) (p.eval (G.generate u).length)) := by
        have e : (G.generate u).map inp.symm = G.generate u := List.map_id _
        erw [e,show G.generate u = pack (w u) (List.ofFn (x u)) [] [] from hG u]
        exact clean_run _ _
      obtain ⟨s⟩ := second
      have run := BitMachineCompose.run_compose (out := A.outputAlphabet) (inp := inp)
        (u.map (Equiv.cast G.inputBool).symm) (G.generate u) _ (G.clock.eval u.length) _
        (A.outputsFun u) s
      erw [BitOracleAppendInput.map_asTape G.inputBool u] at run
      refine ⟨⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩⟩
      have le : (G.generate u).length ≤ b.eval u.length := BitMachineCompose.output_length A u
      simp only [t,eval_add,eval_comp,eval_mul,eval_ofNat]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (nat_polynomial_eval_monotone p le)) (Nat.mul_le_mul_left 2 le)) le_rfl }
  exact ⟨H,fun _ => rfl⟩

def fit (n : Nat) (xs : List Bool) : Transcript n := fun i => xs[i.val]?.getD false

theorem fit_exact {n : Nat} (x : Transcript n) : fit n (List.ofFn x) = x := by
  funext i
  simp [fit,i.isLt]

theorem fit_writer {A : Type} {s y : A → List Bool} {n : A → Nat}
    (hy : Writes s y) (hn : Counts s n) :
    Writes s (fun a => List.ofFn (fit (n a) (y a))) := by
  have cols := (hy.row n).bit (Counts.column s n)
  refine (Writes.rows hn (fun a i => [fit (n a) (y a) i]) cols).eq fun a => ?_
  rw [List.ofFn_eq_map]
  induction List.finRange (n a) with
  | nil => rfl
  | cons i xs ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

/-- On arbitrary source words both generators are total. We truncate
or zero-pad the second output before invoking the raw verifier. -/
theorem check {A : Type} {s w : A → List Bool} {x : (a : A) → Transcript (w a).length}
    (hw : Writes s w) (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => rawParityWitness (w a) (x a)) := by
  obtain ⟨G,hG⟩ := hw
  obtain ⟨H,hH⟩ := hx
  have g : Writes id G.generate := ⟨G,fun _ => rfl⟩
  have h : Writes id H.generate := ⟨H,fun _ => rfl⟩
  have e := packet_writer (Writes.fixed (id : List Bool → List Bool) [])
  have all := prepared (w := G.generate) (x := fun u => fit (G.generate u).length (H.generate u))
    ((packet_writer g).append ((packet_writer (fit_writer h g.length)).append (e.append e)))
  refine (all.reindex s).eq fun a => ?_
  change [rawParityWitness (G.generate (s a)) (fit _ (H.generate (s a)))] = _
  rw [hG,hH,fit_exact]

end NPOracle.TodaExistential.Timed.RawPorts
