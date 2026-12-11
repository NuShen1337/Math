import Theoretical.Witness.RelativeGatesModel
import Theoretical.Witness.RelativeCoherent

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

namespace Generator

variable (M : Generator) (w : Word) {G : Type} [Encodable G] (lib : Library G)

theorem wires : (M.initial w).length ≤ M.size w := by
  rw [initial,List.length_take]
  exact min_le_left _ _

theorem gate_row (n i : Nat) : (M.gates w lib n i).length ≤ M.size w :=
  (List.length_filterMap_le _ _).trans_eq List.length_range

theorem stages : (M.circuit w lib).stages.length ≤ M.size w :=
  (List.length_filterMap_le _ _).trans_eq List.length_range

private theorem entry {n i : Nat} {u : Stage lib Unit n}
    (h : M.block w lib n i = some u) :
    u.gates.length ≤ M.size w ∧ u.layout.addressBits ≤ M.size w := by
  simp only [block] at h
  split at h
  · cases e : UniformQuantumCircuit.readOrder n (M.swaps w i 0) with
    | none => simp [e] at h
    | some perm =>
      simp [e] at h
      subst u
      exact ⟨gate_row M w lib n i,min_le_right _ _⟩
  · cases h

private theorem row (u : Stage lib Unit (M.initial w).length)
    (hu : u ∈ (M.circuit w lib).stages) :
    u.gates.length ≤ M.size w ∧ u.layout.addressBits ≤ M.size w := by
  simp only [circuit,List.mem_filterMap] at hu
  obtain ⟨i,_,hi⟩ := hu
  exact M.entry w lib hi

theorem gate_count : (M.circuit w lib).gateCount ≤ M.size w + M.size w * M.size w := by
  apply Nat.add_le_add (gate_row M w lib _ 0)
  have h (xs : List (Stage lib Unit (M.initial w).length))
      (hx : ∀ u ∈ xs, u.gates.length ≤ M.size w) :
      (xs.map (fun u => u.gates.length)).sum ≤ xs.length * M.size w := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * _)]
      exact Nat.add_le_add (hx u List.mem_cons_self)
        (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
  exact (h _ (fun u hu => (M.row w lib u hu).1)).trans (Nat.mul_le_mul_right _ (M.stages w lib))

theorem stage_bounds (t : Nat) (ht : t < (M.circuit w lib).stages.length) :
    let u := (M.circuit w lib).stage t
    u.layout.width ≤ M.size w ∧ u.layout.addressBits ≤ M.size w ∧
      u.budget (library M.verifier) ≤ 1 + M.verifier.clock.eval (M.size w) ∧
      u.clock (library M.verifier) ≤ M.size w + M.verifier.clock.eval (M.size w) := by
  let p := M.circuit w lib
  let u := p.stage t
  change t < p.stages.length at ht
  have hu : u ∈ p.stages := by
    simp only [u,Program.stage,List.getElem?_eq_getElem ht,Option.getD_some]
    exact List.getElem_mem _
  have bits := (M.row w lib u hu).2
  have bound : M.verifier.clock.eval u.layout.addressBits ≤ M.verifier.clock.eval (M.size w) :=
    RawSATBatch.nat_polynomial_eval_monotone M.verifier.clock bits
  refine ⟨u.layout.width_le.trans (M.wires w),bits,?_⟩
  change u.budget _ ≤ _ ∧ u.clock _ ≤ _
  cases h : u.kind <;> simp only [Stage.budget,Stage.clock,h,library] <;> constructor <;> omega

end Generator

end NPOracle.OracleDiagonal.Relative.Coherent
