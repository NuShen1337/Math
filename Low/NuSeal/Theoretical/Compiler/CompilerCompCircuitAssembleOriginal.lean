import Theoretical.Compiler.CompilerCompTM2Assembled
import Theoretical.Compiler.CompilerCompCircuitOriginalLayoutOutput

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # The actual common TM2 emits the literal original RawScalarMatrix/Target -/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding

/-- The finishing stage sees the original tag words after ordinary input projection. -/
theorem commonPlan_permutation {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    permutation (commonShape g N) (commonPlan g N) (KESelectorCircuit.pinned (Fin.append code tape)) =
      parameterPermutation ((commonProgram g).compilerParameters N) (List.ofFn tape) := by
  simp only [permutation, commonPlan, Function.comp_def, KESelectorCircuit.pinned_left, Fin.append_right]
  exact CompilerTagCircuit.tapeTagSlots_permutation _ _ _ _ _ _ tape

/-- Signs retain the original sorted-position convention. -/
theorem commonPlan_sign {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (j : Fin (commonShape g N).columns) :
    KESelectorCircuit.pinned (Fin.append code tape) ((commonPlan g N).signs j) =
      parameterSigns ((commonProgram g).compilerParameters N) (List.ofFn tape) j := by
  exact CompilerCompCircuit.commonPlan_signs g N code tape j

theorem commonMixed_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (j : Fin (commonShape g N).columns) :
    commonMixed g N code tape i j.castSucc = commonSignedMatrix g N code tape i j := by
  rw [commonMixed, signedAugmented, Fin.lastCases_castSucc, commonPlan_permutation, commonPlan_sign]
  rfl

theorem commonMixed_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) :
    commonMixed g N code tape i (Fin.last (commonShape g N).columns) = commonTarget g N code tape i := by
  rw [commonMixed, signedAugmented, Fin.lastCases_last]
  rfl

theorem scalarValue_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256) (j : Fin (commonShape g N).columns) (l : Fin 256) :
    (scalarValue (commonShape g N) (commonMixed g N code tape) i k (finProdFinEquiv (j,l)).castSucc : Int) =
      commonScalarMatrix g N code tape (i,k) (j,l) := by
  simp only [scalarValue, Fin.lastCases_castSucc, Equiv.symm_apply_apply, commonMixed_matrix]
  rfl

theorem scalarValue_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256) :
    (scalarValue (commonShape g N) (commonMixed g N code tape) i k
      (Fin.last (commonShape g N).scalarColumns) : Int) = commonScalarTarget g N code tape (i,k) := by
  simp only [scalarValue, Fin.lastCases_last, commonMixed_target]
  rfl

/-- One machine fixed by g,N returns each literal original scalar matrix entry,
for every descriptor and every original raw tape, without any correctness input. -/
theorem compiledMachineOutput_original_matrix {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256) (j : Fin (commonShape g N).columns) (l : Fin 256) :
    (wordValue (fun b => compiledMachineOutput g N (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) i k (finProdFinEquiv (j,l)).castSucc,b))) : Int) =
      (g.pinned code).RawScalarMatrix N (List.ofFn tape)
        (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code i),k)
        (((g.pinned code).generatedColumnLayout N).symm (commonColumnCast g N code j),l) := by
  rw [compiledMachineOutput_value, scalarValue_matrix, commonScalarMatrix_original]

/-- The same machine emits every original target coefficient in its last field. -/
theorem compiledMachineOutput_original_target {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256) :
    (wordValue (fun b => compiledMachineOutput g N (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) i k (Fin.last (commonShape g N).scalarColumns),b))) : Int) =
      (g.pinned code).RawScalarTarget N (List.ofFn tape)
        (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code i),k) := by
  rw [compiledMachineOutput_value, scalarValue_target, commonScalarTarget_original]

/-- The exact raw scalar output format, defined only using the original compiler. -/
def originalOutputBits {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Fin (commonShape g N).outputBits → Bool :=
  fun out =>
    let fb : Fin (commonShape g N).fields × Fin ((commonShape g N).w+1) := finProdFinEquiv.symm out
    let rc : Fin (commonShape g N).scalarRows × Fin ((commonShape g N).scalarColumns+1) :=
      finProdFinEquiv.symm fb.1
    let ik : Fin (commonShape g N).rows × Fin 256 := finProdFinEquiv.symm rc.1
    let row := (((g.pinned code).generatedRowLayout N).symm (commonRowCast g N code ik.1),ik.2)
    let value : Int := Fin.lastCases ((g.pinned code).RawScalarTarget N (List.ofFn tape) row)
      (fun col =>
        let jl : Fin (commonShape g N).columns × Fin 256 := finProdFinEquiv.symm col
        (g.pinned code).RawScalarMatrix N (List.ofFn tape) row
          (((g.pinned code).generatedColumnLayout N).symm (commonColumnCast g N code jl.1),jl.2)) rc.2
    KEStatementEncoding.encodeNat ((commonShape g N).w+1) value.toNat fb.2

theorem commonOutputBits_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    commonOutputBits g N code tape = originalOutputBits g N code tape := by
  funext out
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective out
  obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective f
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective r
  simp only [commonOutputBits, scalarBits, originalOutputBits, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simp only [Fin.lastCases_last]
    have h := (scalarValue_target g N code tape i k).trans (commonScalarTarget_original g N code tape (i,k))
    have hn := congrArg Int.toNat h
    simpa only [Int.toNat_natCast] using congrArg (fun v => KEStatementEncoding.encodeNat ((commonShape g N).w+1) v b) hn
  · obtain ⟨⟨c,l⟩,rfl⟩ := finProdFinEquiv.surjective col
    simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
    have h := (scalarValue_matrix g N code tape i k c l).trans
      (commonScalarMatrix_original g N code tape (i,k) (c,l))
    have hn := congrArg Int.toNat h
    simpa only [Int.toNat_natCast] using congrArg (fun v => KEStatementEncoding.encodeNat ((commonShape g N).w+1) v b) hn

theorem compiledMachineOutput_original {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    compiledMachineOutput g N (Fin.append code tape) = originalOutputBits g N code tape := by
  rw [compiledMachineOutput_eq, commonOutputBits_original]

theorem compiledMachineOutput_original_jointLaw {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (μ : FiniteRealLaw ((Fin s → Bool) × (Fin ((commonProgram g).rawTapeLength N) → Bool))) :
    μ.map (fun z => compiledMachineOutput g N (Fin.append z.1 z.2)) =
      μ.map (fun z => originalOutputBits g N z.1 z.2) := by
  congr 1
  funext z
  exact compiledMachineOutput_original g N z.1 z.2

end NuSeal.CompilerCompAssembly
