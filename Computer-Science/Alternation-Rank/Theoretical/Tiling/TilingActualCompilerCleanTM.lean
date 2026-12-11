import Theoretical.Tiling.TilingActualCompilerCleanTMModel
import Theoretical.Tiling.TilingActualCompilerTM
import Theoretical.Machines.Circuits.CircuitSATGeneratorTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.GridTiling.TilingActualCompilerCleanTM

open Turing StateTransition

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩
private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private theorem compilation_image (s : Tapes) (c : TilingActualCompilerTM.Cfg) :
    StackPhaseLink.image compilationPhase s c = ⟨some (c.l.elim .eraseStart .compilation), .inl c.var, c.stk⟩ := by
  have h := StackPhaseLink.place_agrees compilationPhase (fun _ _ h => h) s c.stk c.stk
    (fun _ => rfl) (fun k missing => False.elim (missing ⟨k,rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem erase_image (s : Tapes) (c : StackClearTM.Cfg (Γ := Alphabet) clearSlots) :
    StackPhaseLink.image erasePhase s c = ⟨some (c.l.elim .done .erase), .inr c.var, c.stk⟩ := by
  have h := StackPhaseLink.place_agrees erasePhase (fun _ _ h => h) s c.stk c.stk
    (fun _ => rfl) (fun k missing => False.elim (missing ⟨k,rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem initial (raw : List Bool) :
    StackPhaseLink.image compilationPhase (fun _ => []) (initList TilingActualCompilerTM.machine raw) = initList machine raw := by
  exact (compilation_image _ (initList TilingActualCompilerTM.machine raw)).trans (by rfl)

private theorem halt_output (tm : FinTM2) (bits : List (tm.Γ tm.k₁)) :
    (haltList tm bits).stk tm.k₁ = bits := by
  simp [haltList]

private theorem halt_other (tm : FinTM2) (bits : List (tm.Γ tm.k₁)) (k : tm.K)
    (h : k ≠ tm.k₁) : (haltList tm bits).stk k = [] := by
  simp [haltList, h]

private theorem cleaned_tapes (s : Tapes) (bits : List Bool) (eq : s output = bits) :
    StackClearTM.erased clearSlots s = (haltList machine bits).stk := by
  funext k
  by_cases isOutput : k = output
  · subst k
    exact (by simpa [StackClearTM.erased, clearSlots] using eq :
      StackClearTM.erased clearSlots s output = bits).trans (halt_output machine bits).symm
  · have left : StackClearTM.erased clearSlots s k = [] := by
      simp [StackClearTM.erased, clearSlots, isOutput]
    have right : (haltList machine bits).stk k = [] := halt_other machine bits k isOutput
    exact left.trans right.symm

private theorem initial_length (tm : FinTM2) (raw : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm raw).stk k).length ≤ raw.length := by
  by_cases e : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, e]

private theorem clean_clock (n c slots p : Nat) :
    c*(n+1)^8+1+(slots*((n+c*(n+1)^8*p)+1)+1)+1 ≤ (c+slots*(c*p+2)+3)*(n+1)^8 := by
  have one : 1 ≤ (n+1)^8 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have width : n+1 ≤ (n+1)^8 := by
    calc
      n+1 ≤ (n+1)*(n+1)^7 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      _ = (n+1)^8 := by ring
  calc
    _ = c*(n+1)^8+slots*((n+1)+c*p*(n+1)^8)+3 := by ring
    _ ≤ c*(n+1)^8+slots*((n+1)^8+c*p*(n+1)^8)+3*(n+1)^8 := by
      gcongr
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 one
    _ ≤ _ := by ring_nf; omega

private theorem eval_time (rate n : Nat) : (time rate).eval n = cleanCoefficient rate*(n+1)^8 := by
  simp [time]

private theorem combined_bound (rate n : Nat) :
    TilingActualCompilerTM.timeBound rate n + 1 +
        (clearSlots.length * ((n + TilingActualCompilerTM.timeBound rate n *
          StackRunSize.machineBound TilingActualCompilerTM.machine) + 1) + 1) +
        1 ≤ (time rate).eval n := by
  rw [eval_time]
  exact clean_clock n (coefficient rate) clearSlots.length (StackRunSize.machineBound TilingActualCompilerTM.machine)

private theorem run_cleaned (rate : Nat) (cert : TilingCompilationTM.TileClockCertificate rate) (raw : List Bool) :
    Nonempty (TM2OutputsInTime (tm := machine) raw (some (reduceTilingActual raw)) ((time rate).eval raw.length)) := by
  let n := raw.length
  let limit := n + TilingActualCompilerTM.timeBound rate n * StackRunSize.machineBound TilingActualCompilerTM.machine
  obtain ⟨c, run, halt, out⟩ := TilingActualCompilerTM.run_actual_at rate cert raw
  change TilingActualCompilerTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l,r,t⟩ := c
    cases l with | none => rfl | some l => cases halt
  have space (k : Stack) : (c.stk k).length ≤ limit :=
    (StackRunSize.length_after_run TilingActualCompilerTM.machine run k).trans
      (Nat.add_le_add_right (initial_length TilingActualCompilerTM.machine raw k) _)
  have prepare := StackPhaseLink.embed_run compilationPhase (fun _ _ h => h) (fun _ => rfl) (fun _ => [])
    TilingActualCompilerTM.instructions instructions (fun _ => rfl) run
  rw [initial] at prepare
  let clearStart : StackClearTM.Cfg (Γ := Alphabet) clearSlots := StackClearTM.ready clearSlots 0 c.stk
  let clearEnd : StackClearTM.Cfg (Γ := Alphabet) clearSlots := StackClearTM.final clearSlots c.stk
  have enter : step (StackPhaseLink.image compilationPhase (fun _ => []) c) = some (StackPhaseLink.image erasePhase c.stk clearStart) := by
    rw [compilation_image, erase_image, stop]
    rfl
  have cleanup := StackPhaseLink.embed_run erasePhase (fun _ _ h => h) (fun _ => rfl) c.stk
    (StackClearTM.instructions clearSlots) instructions (fun _ => rfl)
    (@StackClearTM.run_clear Stack Alphabet _ _ clearSlots TilingActualCompilerTM.source output
      (inferInstanceAs (Fintype Bool)) c.stk limit space)
  have finish : step (StackPhaseLink.image erasePhase c.stk clearEnd) = some (haltList machine (reduceTilingActual raw)) := by
    rw [erase_image]
    change some (⟨none,initialState,StackClearTM.erased clearSlots c.stk⟩ : Cfg) = _
    rw [cleaned_tapes c.stk _ out]
    rfl
  have all := thenRun (thenRun (thenRun prepare (one enter)) cleanup) (one finish)
  exact widen all (combined_bound rate n)

/-- The reduction in mathlib's polynomial-time machine structure, with all
work tapes erased and the output tape in its required `haltList` form. -/
def polynomialCompiler (rate : Nat) (cert : TilingCompilationTM.TileClockCertificate rate) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := time rate
  outputsFun raw := by
    change TM2OutputsInTime machine (raw.map id) (some ((reduceTilingActual raw).map id)) ((time rate).eval raw.length)
    exact (congrArg₂
      (fun (input bits : List Bool) => TM2OutputsInTime machine input (some bits) ((time rate).eval raw.length))
      (List.map_id raw).symm (List.map_id (reduceTilingActual raw)).symm).mp
        (Classical.choice (run_cleaned rate cert raw))

/-- The reduction has a finite polynomial-time implementation on its raw
input and output bit strings. The certificate instantiates the clock with
the uniform bound proved for a row. -/
theorem polynomial_compiler :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual) := by
  obtain ⟨rate, certified⟩ := TilingCompilationTM.tileClockExists
  exact ⟨polynomialCompiler rate certified⟩

/-- The standard polynomial-time implementation computes the reduction to
the fixed-last-bit actual-rank threshold wire language. -/
theorem polynomial_reduction :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual) ∧
      ∀ raw, ActualRankEncoding.Language (reduceTilingActual raw) ↔ TilingLanguage raw :=
  ⟨polynomial_compiler, fun raw => (reduceTilingActual_correct raw).1⟩

/-- The same polynomial-time reduction produces fixed-last-bit instances
whose local circuit fields generate SAT queries in uniform quadratic time. -/
theorem polynomial_sat_reduction :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual) ∧
      ∀ raw, (∃ I, ActualRankEncoding.readInstance (reduceTilingActual raw) = some I ∧
        Respects I.signs.graph (CircuitSATGeneratorTM.generatedSystem I) ∧
        RankAtLeast I.signs.graph I.outputCircuit.eval (CircuitSATGeneratorTM.generatedSystem I) I.threshold) ↔
          TilingLanguage raw :=
  ⟨polynomial_compiler, CircuitSATGeneratorTM.tiling_sat_language⟩

end

end NPOracle.GridTiling.TilingActualCompilerCleanTM
