import Theoretical.Witness.RelativePolynomial
import Theoretical.Witness.RelativeSeparation

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

open Filter

variable {G : Type} [Encodable G] (lib : Library G)

namespace Generator

theorem few_of_one (M : Generator) (one : M.OneBatch lib) : M.FewBatches lib := by
  intro δ hδ
  obtain ⟨start,hstart⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < δ / 2 by positivity))
  obtain ⟨N,hN⟩ := exists_nat_ge start
  refine ⟨N+1,fun x hx => ?_⟩
  have hn : (1 : ℝ) ≤ x.length := by exact_mod_cast (show 1 ≤ x.length by omega)
  have e := hstart ((x.length : ℝ)+1)
    (hN.trans (by exact_mod_cast (show N ≤ x.length+1 by omega)))
  have pos : 0 ≤ Real.log ((x.length : ℝ)+1) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg pos,
    abs_of_nonneg (show (0 : ℝ) ≤ x.length+1 by positivity)] at e
  have le : ((M.circuit x lib).paidRounds : ℝ) ≤ 1 := by exact_mod_cast one x
  have h := mul_le_mul_of_nonneg_right le pos
  rw [one_mul] at h
  exact h.trans (e.trans (by nlinarith))

/-- All finite generators are indexed by their instruction tables
and the coefficients of their clocks. -/
theorem countable : Countable Generator := by
  let f : Generator → Code × Nat × Code × (Nat →₀ Nat) :=
    fun M => (M.program,M.degree,M.verifier.code,M.verifier.clock.toFinsupp.coeff)
  apply Function.Injective.countable (f := f)
  rintro ⟨a,b,⟨c,⟨⟨d⟩⟩⟩⟩ ⟨x,y,⟨z,⟨⟨u⟩⟩⟩⟩ h
  simp only [f,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

end Generator

/-- A single choice of the classical oracle defeats every sufficiently
small round schedule. The finite gate library is fixed before the
oracle is chosen. Direct coherent access remains available. -/
theorem failures :
    ∃ O : Oracle, ∀ M : Generator, M.FewBatches lib → ∀ floor : Nat, ∃ q ≥ floor,
      M.success (List.replicate q true) lib O (orderedLayerLabel q O) < 2/3 := by
  classical
  let _ := Generator.countable
  let Valid := {M : Generator // M.FewBatches lib}
  by_cases hn : Nonempty Valid
  · let _ := hn
    obtain ⟨codes,onto⟩ := exists_surjective_nat Valid
    let gen (m : Nat) := (codes m).val
    let input (q : Nat) := List.replicate q true
    let basis (m q : Nat) := Bits ((gen m).initial (input q)).length
    let trial (m q : Nat) : LayerTrial (basis m q) :=
      ((gen m).circuit (input q) lib).toTrial (library (gen m).verifier)
    have budget (m : Nat) : ∃ d N : Nat, ∀ q ≥ N,
        (trial m q).stages ≤ (q+1)^d ∧ ∀ t < (trial m q).stages,
          ((trial m q).batch t).width ≤ (q+1)^d ∧ ((trial m q).batch t).budget ≤ (q+1)^d := by
      obtain ⟨d,N,h⟩ := (gen m).polynomial lib
      refine ⟨d,N,fun q hq => ?_⟩
      have e : (input q).length = q := List.length_replicate
      have hq' := h (input q) (e.symm ▸ hq)
      rw [e] at hq'
      obtain ⟨_,_,st,_,each⟩ := hq'
      exact ⟨st,fun t ht => ⟨(each t ht).1,(each t ht).2.1⟩⟩
    have rounds (m : Nat) (δ : ℝ) (hδ : 0 < δ) :
        ∃ N : Nat, ∀ q ≥ N, ((trial m q).paidRounds : ℝ) *
          Real.log ((q : ℝ)+1) ≤ δ * (q : ℝ) := by
      obtain ⟨N,h⟩ := (codes m).property δ hδ
      refine ⟨N,fun q hq => ?_⟩
      have e : (input q).length = q := List.length_replicate
      have hq' := h (input q) (e.symm ▸ hq)
      rw [e] at hq'
      unfold trial
      rw [Program.toTrial_paidRounds]
      exact hq'
    obtain ⟨O,bad⟩ := growing_round_layer_separation basis trial budget rounds
    refine ⟨O,fun M ok floor => ?_⟩
    obtain ⟨m,hm⟩ := onto ⟨M,ok⟩
    have e : gen m = M := congrArg Subtype.val hm
    obtain ⟨q,hq,no⟩ := bad m floor
    refine ⟨q,hq,?_⟩
    rw [← e]
    exact no
  · exact ⟨fun _ => false,fun M h => False.elim (hn ⟨M,h⟩)⟩

theorem separation :
    ∃ O : Oracle, InAdaptive O (language O) ∧
      ¬ InBQP lib (fun M => M.FewBatches lib) O (language O) ∧
      ¬ InBQP lib (fun M => M.OneBatch lib) O (language O) := by
  obtain ⟨O,h⟩ := failures lib
  have no : ¬ InBQP lib (fun M => M.FewBatches lib) O (language O) := by
    rintro ⟨M,few,good⟩
    obtain ⟨q,_,bad⟩ := h M few 0
    have yes := good (List.replicate q true)
    rw [language,List.length_replicate] at yes
    exact bad.not_ge yes
  refine ⟨O,adaptive O,no,?_⟩
  rintro ⟨M,one,yes⟩
  exact no ⟨M,Generator.few_of_one lib M one,yes⟩

end NPOracle.OracleDiagonal.Relative.Coherent
