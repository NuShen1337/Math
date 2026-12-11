import Theoretical.Machines.Core.GeneratedSATWitnessCallModel
import Theoretical.Machines.Core.GeneratedSATWitnessTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.GeneratedSATWitnessCall

open Turing StateTransition SATQueryCertificate

noncomputable section

abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem verify_inj (G : Generator) : Function.Injective (verifyPhase G).slot := fun _ _ => Sum.inl.inj
private theorem clear_inj (G : Generator) : Function.Injective (clearPhase G).slot := fun _ _ => Sum.inl.inj

private theorem length_cast {α β : Type} (e : α = β) (xs : List α) :
    (cast (congrArg List e) xs).length = xs.length := by cases e; rfl

private theorem initial_space (G : Generator) (input candidate : List Bool) (k : Inner G) :
    ((GeneratedSATWitnessTM.start G input candidate).stk k).length ≤ input.length + candidate.length := by
  let init := initList G.machine (cast (congrArg List G.inputBool.symm) input)
  let frame := GeneratedSATWitnessTM.paddedTape G candidate
  cases k with
  | inl p =>
    have tape := StackPhaseLink.place_here (GeneratedSATWitnessTM.generatePhase G)
      (fun _ _ e => Sum.inl.inj e) frame init.stk p
    have bound : (init.stk p).length ≤ input.length + candidate.length := by
      by_cases hp : p = G.machine.k₀
      · subst p
        change ((initList G.machine (cast (congrArg List G.inputBool.symm) input)).stk G.machine.k₀).length ≤ _
        rw [BitMachineCompose.init_at]
        exact (length_cast G.inputBool.symm input).trans_le (Nat.le_add_right _ _)
      · have empty : init.stk p = [] := BitMachineCompose.init_else G.machine _ hp
        simp [empty]
    exact (congrArg List.length tape).trans_le bound
  | inr p =>
    have tape := StackPhaseLink.place_other (GeneratedSATWitnessTM.generatePhase G) frame init.stk (.inr p)
      (by rintro ⟨k, e⟩; cases e)
    change (StackPhaseLink.place (GeneratedSATWitnessTM.generatePhase G) frame init.stk (.inr p)).length ≤ _
    rw [tape]
    cases p with
    | inl p => cases p <;> simp [frame, GeneratedSATWitnessTM.paddedTape]
    | inr p => simp [frame, GeneratedSATWitnessTM.paddedTape]

private theorem read_reply (G : Generator) (c : GeneratedSATWitnessTM.Cfg G) (halt : c.l = none) (value : Bool)
    (bit : (c.stk (.inr PaddedSATWitnessTM.results)).headD false = value) :
    (machine G).step (StackPhaseLink.image (verifyPhase G) (blank G) c) =
      some (StackPhaseLink.image (clearPhase G) (reply G value) (StackClearTM.ready (clearSlots G) 0 c.stk)) := by
  let old := StackPhaseLink.place (verifyPhase G) (blank G) c.stk
  let fresh := StackPhaseLink.place (clearPhase G) (reply G value) c.stk
  have outside : ¬∃ k : Inner G, (verifyPhase G).slot k = .inr () := by
    rintro ⟨k, e⟩
    change Sum.inl k = Sum.inr () at e
    cases e
  have same : Function.update old (.inr ()) [value] = fresh := by
    funext k
    cases k with
    | inl q =>
      rw [Function.update_of_ne (by simp)]
      exact (StackPhaseLink.place_here (verifyPhase G) (verify_inj G) (blank G) c.stk q).trans
        (StackPhaseLink.place_here (clearPhase G) (clear_inj G) (reply G value) c.stk q).symm
    | inr u =>
      cases u
      rw [Function.update_self]
      exact (StackPhaseLink.place_other (clearPhase G) (reply G value) c.stk _ outside).symm
  have result : (old (.inl (.inr PaddedSATWitnessTM.results))).headD false = value := by
    rw [show old (.inl (.inr PaddedSATWitnessTM.results)) = c.stk (.inr PaddedSATWitnessTM.results) from
      StackPhaseLink.place_here (verifyPhase G) (verify_inj G) (blank G) c.stk _]
    exact bit
  have output : old (.inr ()) = [] :=
    StackPhaseLink.place_other (verifyPhase G) (blank G) c.stk _ outside
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (.inr (.inr false))) ((verifyPhase G).save c.var) old) = _
  simp only [instructions, TM2.stepAux, clearPhase, Sum.elim_inr, ← List.headD_eq_head?_getD,
    result, output]
  exact congrArg some (congrArg (fun t => ⟨some (.inr (.inl 0)), .inr false, t⟩ : Tapes G → Cfg G) same)

private theorem cleared (G : Generator) (t : GeneratedSATWitnessTM.Tapes G) (value : Bool) :
    (machine G).step (StackPhaseLink.image (clearPhase G) (reply G value) (StackClearTM.final (clearSlots G) t)) =
      some (final G value) := by
  have clean : StackPhaseLink.place (clearPhase G) (reply G value) (StackClearTM.final (clearSlots G) t).stk = reply G value := by
    apply StackPhaseLink.place_agrees (clearPhase G) (clear_inj G)
    · intro k
      have member : k ∈ clearSlots G := by
        let _ : Fintype (Inner G) := (GeneratedSATWitnessTM.machine G).kFin
        exact Finset.mem_toList.mpr (Finset.mem_univ k)
      change [] = StackClearTM.erased (clearSlots G) t k
      simp [StackClearTM.erased, member]
    · exact fun _ _ => rfl
  change some (⟨none, .inr false,
    StackPhaseLink.place (clearPhase G) (reply G value) (StackClearTM.final (clearSlots G) t).stk⟩ : Cfg G) = _
  rw [clean]
  rfl

/-- Run one generated SAT-witness check and retain only the answer bit.
The finite work tapes are empty on return and can be reused immediately. -/
theorem run_call (G : Generator) (program history : List Bool) {width : Nat}
    (fits : (G.query program history).length ≤ width) (a : Transcript width) :
    RunsIn G (start G (frame program history) (List.ofFn a))
      (final G ((RawSATBatch.paddedCircuit width (G.query program history)).eval a))
      (timeBound G (frame program history).length width) := by
  let input := frame program history
  let value := (RawSATBatch.paddedCircuit width (G.query program history)).eval a
  let basis := GeneratedSATWitnessTM.machine G
  let _ : Fintype (Inner G) := basis.kFin
  obtain ⟨c, runs, halt, result⟩ := GeneratedSATWitnessTM.run_generated_witness G program history fits a
  have verify := StackPhaseLink.embed_run (verifyPhase G) (verify_inj G) (fun _ => rfl) (blank G)
    (GeneratedSATWitnessTM.instructions G) (instructions G) (fun _ => rfl) runs
  have space (k : Inner G) : (c.stk k).length ≤ workBound G input.length width := by
    have cells := StackRunSize.length_after_run basis runs k
    have base := initial_space G input (List.ofFn a) k
    simp only [List.length_ofFn] at base
    exact cells.trans (Nat.add_le_add_right base _)
  have wipe := StackClearTM.run_clear (clearSlots G) (.inr PaddedSATWitnessTM.results) (.inr PaddedSATWitnessTM.results)
    c.stk (workBound G input.length width) space
  have cleanup := StackPhaseLink.embed_run (clearPhase G) (clear_inj G) (fun _ => rfl) (reply G value)
    (StackClearTM.instructions (clearSlots G)) (instructions G) (fun _ => rfl) wipe
  have all := follow G (follow G (follow G verify (one G (read_reply G c halt value result))) cleanup)
    (one G (cleared G c.stk value))
  have clock : (GeneratedSATWitnessTM.clock G).eval input.length + 1 +
      ((clearSlots G).length * (workBound G input.length width + 1) + 1) + 1 = timeBound G input.length width := by
    unfold timeBound
    omega
  rw [clock] at all
  exact all

end

end NPOracle.GeneratedSATWitnessCall
