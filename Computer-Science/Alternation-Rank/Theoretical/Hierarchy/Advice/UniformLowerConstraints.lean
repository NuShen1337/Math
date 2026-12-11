import Theoretical.Hierarchy.Advice.UniformLowerDecode

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

open BinaryResidue.Uniform (GateRows)

variable {n : Nat}

private theorem records_length (C : GateCircuit n) : (gateRecords C).length = C.constraints.length := by
  simp [gateRecords,GateCircuit.constraints]

private theorem entry (C : GateCircuit n) (i : Fin C.constraints.length) :
    ∃ m, ∃ g : Gate m, ∃ out, (gateRecords C)[i.val]'(by rw [records_length]; exact i.isLt) =
      encodeGate out g ∧ C.constraints.get i = g.constraint out := by
  by_cases h : i.val < C.gateCount
  · let j : Fin C.gateCount := ⟨i.val,h⟩
    refine ⟨_,C.gate j,n+j.val,?_,?_⟩
    · unfold gateRecords
      rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
    · rw [List.get_eq_getElem]
      unfold GateCircuit.constraints
      rw [List.getElem_append_left (by simpa using h),
        List.getElem_ofFn]
  · have eq : i.val = C.gateCount := by
      have hi := i.isLt
      simp only [GateCircuit.constraints,List.length_append,List.length_ofFn,List.length_cons,
        List.length_nil] at hi
      omega
    refine ⟨0,.literal true,C.output.val,?_,?_⟩
    · unfold gateRecords
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
      simp [eq]
    · rw [List.get_eq_getElem]
      unfold GateCircuit.constraints
      rw [List.getElem_append_right
        (by simpa using Nat.le_of_not_gt h)]
      simp [eq,Gate.constraint]

private theorem arity_three (C : GateCircuit n) : ∀ c ∈ C.constraints, c.arity ≤ 3 := by
  intro c hc
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hc
  obtain ⟨m,g,z,_,e⟩ := entry C i
  rw [← eq,e]
  cases g <;> simp [Gate.constraint,pinConstraint,unaryConstraint,binaryConstraint]

variable {A : Type} {s : A → List Bool} {n : A → Nat}

theorem read_table (C : ∀ a, GateCircuit (n a))
    (hg : Counts s (fun a => (C a).gateCount))
    (tableCode : Writes s (fun a => table (gateRecords (C a)))) :
    GateRows s (fun a => (C a).constraints) := by
  let k := fun a => (C a).constraints.length
  refine ⟨(hg.add (Counts.constant _ 1)).same (fun a => by simp [GateCircuit.constraints]),
    fun a => arity_three (C a),?_⟩
  choose m g out code eq using fun z : Rows k => entry (C z.1) z.2
  have h := (tableCode.row k).lookupFrame (Counts.column s k)
    (fun z => by rw [records_length]; exact z.2.isLt)
  have result := decode_writer (g := g) (o := out) (h.eq code)
  exact (funext eq).symm ▸ result

/-- Lower a uniformly generated circuit and expose every constraint,
including the final pin on the translated output wire. -/
theorem constraints (hn : Counts s n) (C : ∀ a, BooleanCircuit (n a))
    (hg : Counts s (fun a => (C a).gateCount)) (l : Nat) (small : ∀ a i, ((C a).gate i).size ≤ l)
    (gates : Writes (rowInput s (fun a => (C a).gateCount)) (fun z => encodeFormula ((C z.1).gate z.2)))
    (output : Counts s (fun a => (C a).output.val)) :
    GateRows s (fun a => (lowerCircuit (C a)).constraints) := by
  obtain ⟨cnt,code⟩ := records hn C hg l small gates output
  exact read_table (fun a => lowerCircuit (C a)) cnt code

end NPOracle.LocalArithmetization.UniformLower
