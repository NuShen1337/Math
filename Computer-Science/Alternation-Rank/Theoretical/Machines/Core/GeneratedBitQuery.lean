import Theoretical.Machines.Core.GeneratedBitQueryModel
import Theoretical.Machines.BitOracle.BitQuerySubstitution
import Theoretical.Machines.BitOracle.BitWriter
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.GeneratedBitQuery

open Turing StateTransition SATQueryCertificate Polynomial BitOracleReplace BitOracleTime

variable (G : Generator) (O : List Bool → Bool)

private abbrev Output := G.machine.Γ G.machine.k₁
private abbrev result (b : Bool) := (Equiv.cast G.outputBool).symm b

private def ready (l : Label G) (w : List (Output G)) : Cfg G :=
  ⟨some l, .inl G.machine.initialState, (haltList G.machine w).stk⟩

private theorem work (raw : List Bool) :
    TraceWithin ((machine G).step O) (machine G).queryAt
      (initList (machine G).base (raw.map (machine G).inputAlphabet.symm))
      (ready G .ask ((G.generate raw).map (result G))) (G.clock.eval raw.length) [] := by
  let P := phase G
  let embed := StackPhaseLink.image P (fun _ => [])
  have exactImage (c : G.machine.Cfg) : embed c =
      ⟨some (c.l.elim .ask .work), .inl c.var, c.stk⟩ := by
    refine congrArg (TM2.Cfg.mk (some (c.l.elim .ask .work : Label G)) (.inl c.var : Reg G)) ?_
    apply StackPhaseLink.place_agrees _ Function.injective_id
    · intro k; rfl
    · exact fun k miss => False.elim (miss ⟨k,rfl⟩)
  have lift (a b : G.machine.Cfg) (h : G.machine.step a = some b) :
      (machine G).step O (embed a) = some (embed b) := by
    obtain ⟨l,r,t⟩ := a
    cases l with
    | none => cases h
    | some u =>
      have mapped := StackPhaseLink.embed_step P Function.injective_id (fun _ => rfl)
        (fun _ => []) G.machine.m (instructions G) (fun _ => rfl) h
      exact mapped
  have basic : Segment G.machine.step
      (initList G.machine (raw.map (Equiv.cast G.inputBool).symm))
      (haltList G.machine ((G.generate raw).map (result G))) (G.clock.eval raw.length) :=
    ⟨(RawSATBatch.timedGenerator G).outputsFun raw⟩
  have silent (a b : G.machine.Cfg) (h : G.machine.step a = some b) :
      (machine G).queryAt (embed a) = none := by
    obtain ⟨l,r,t⟩ := a
    cases l with
    | none => cases h
    | some l => rfl
  have lifted := TraceWithin.map embed lift silent (TraceWithin.of_ordinary_run basic)
  rw [exactImage, exactImage] at lifted
  exact lifted

private theorem write_output (w u : List (Output G)) :
    let _ := G.machine.kDecidableEq
    Function.update (haltList G.machine w).stk G.machine.k₁ u = (haltList G.machine u).stk := by
  let _ := G.machine.kDecidableEq
  funext k
  by_cases h : k = G.machine.k₁
  · subst k
    rw [Function.update_self, BitMachineCompose.halt_at]
  · rw [Function.update_of_ne h, BitMachineCompose.halt_else _ _ h, BitMachineCompose.halt_else _ _ h]

private theorem erase (b : Bool) (w : List (Output G)) :
    TraceWithin ((machine G).step O) (machine G).queryAt (ready G (.erase b) w)
      (haltList (machine G).base [result G b]) (w.length+1) [] := by
  let _ := G.machine.kDecidableEq
  have step (data : List (Output G)) :
      (machine G).step O (ready G (.erase b) data) =
        some (TM2.stepAux (instructions G (.erase b)) (.inl G.machine.initialState) (haltList G.machine data).stk) :=
    rfl
  induction w with
  | nil =>
    refine trace_single (ask := (machine G).queryAt) (a := ready G (.erase b) []) ?_
    rw [step]
    simp only [instructions,TM2.stepAux,BitMachineCompose.halt_at,List.head?_nil,List.tail_nil,
      Option.isSome_none,Sum.elim_inr,id_eq,Bool.cond_false,write_output]
    rfl
  | cons d w ih =>
    have cell : (machine G).step O (ready G (.erase b) (d::w)) = some (ready G (.erase b) w) := by
      rw [step]
      simp only [instructions,TM2.stepAux,BitMachineCompose.halt_at,List.head?_cons,List.tail_cons,
        Option.isSome_some,Sum.elim_inr,id_eq,Bool.cond_true,write_output]
      rfl
    rw [List.length_cons, Nat.add_comm (w.length+1) 1]
    exact (trace_single (ask := (machine G).queryAt) cell).follow ih

theorem traced (raw : List Bool) :
    TraceWithin ((machine G).step O) (machine G).queryAt
      (initList (machine G).base (raw.map (machine G).inputAlphabet.symm))
      (haltList (machine G).base [(machine G).outputAlphabet.symm (O (G.generate raw))])
      ((time G).eval raw.length) [G.generate raw] := by
  let tape := (G.generate raw).map (result G)
  have ask : (machine G).step O (ready G .ask tape) =
      some (ready G (.erase (O (G.generate raw))) tape) := by
    have h : ((haltList G.machine tape).stk G.machine.k₁).map (Equiv.cast G.outputBool) = G.generate raw := by
      rw [BitMachineCompose.halt_at]
      simp [tape,result,List.map_map,Function.comp_def]
    change some (ready G (.erase (O (((haltList G.machine tape).stk G.machine.k₁).map
      (Equiv.cast G.outputBool)))) tape) = _
    rw [h]
  have onlyCall : (machine G).queryAt (ready G .ask tape) = some (G.generate raw) := by
    change some (((haltList G.machine tape).stk G.machine.k₁).map (Equiv.cast G.outputBool)) = _
    rw [BitMachineCompose.halt_at]
    simp [tape,result,List.map_map,Function.comp_def]
  have step := trace_single (ask := (machine G).queryAt) ask
  rw [onlyCall] at step
  have seq := ((work G O raw).follow step).follow (erase G O (O (G.generate raw)) tape)
  refine seq.widen ?_
  simp only [tape,List.length_map,time,eval_add,eval_C]
  have := IndexedGenerator.output_length G raw
  omega

theorem run (raw : List Bool) :
    Segment ((machine G).step O)
      (initList (machine G).base (raw.map (machine G).inputAlphabet.symm))
      (haltList (machine G).base [(machine G).outputAlphabet.symm (O (G.generate raw))])
      ((time G).eval raw.length) :=
  (traced G O raw).to_run

end NPOracle.GeneratedBitQuery
