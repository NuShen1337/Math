import Theoretical.Witness.RelativeM7

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

theorem loss_bound {B : Type} [Fintype B] (trial : LayerTrial B) (q H : Nat)
    (hr : trial.stages ≤ H)
    (hb : ∀ t < trial.stages, (trial.batch t).width ≤ H ∧ (trial.batch t).budget ≤ H) :
    trial.replacementLoss q ≤ 2 * (H : ℝ)^2 / 2^(2*q) := by
  have den : ((2^(4*q) : Nat) : ℝ) = ((2 : ℝ)^(2*q))^2 := by
    push_cast
    rw [← pow_mul]
    congr 1
    omega
  have each (t : Nat) (ht : t < trial.stages) :
      2 * Real.sqrt ((trial.batch t).width * ((trial.batch t).budget : ℝ) /
        ((2^(4*q) : Nat) : ℝ)) ≤ 2 * ((H : ℝ) / 2^(2*q)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.sqrt_sq (show 0 ≤ (H : ℝ) / 2^(2*q) by positivity),div_pow,den]
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul (hb t ht).1 (hb t ht).2
  calc
    _ ≤ ∑ _ ∈ Finset.range trial.stages, 2 * ((H : ℝ) / 2^(2*q)) :=
      Finset.sum_le_sum (fun t ht => each t (Finset.mem_range.mp ht))
    _ = (trial.stages : ℝ) * (2 * ((H : ℝ) / 2^(2*q))) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ (H : ℝ) * (2 * ((H : ℝ) / 2^(2*q))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    _ = _ := by ring

namespace Generator

variable (M : Generator) {G : Type} [Encodable G] (lib : Library G)

/-- At each sufficiently large length this bound applies to the
generated gates, on every background oracle and for every threshold.
All widths contribute to the loss. Only verifier widths appear in the
logarithmic lower bound. -/
theorem cost :
    ∃ d N : Nat, ∀ q ≥ N, ∀ (bg : Oracle) (ε : ℝ), 0 ≤ ε → ε ≤ 1/2 →
      (∀ i : Fin ((2^q-1)+1), (1-ε) + 2 * (((q+1)^d : Nat) : ℝ)^2 / 2^(2*q) ≤
        ∑ z : Marks q, uniformPrior _ z * M.success (List.replicate q true) lib
          (patched q bg (OrderedWitness.active i) z) (parityLabel i)) →
      let p := M.circuit (List.replicate q true) lib
      (1-2*Real.sqrt (ε*(1-ε))) * OrderedAdversary.initialWeight (2^q-1) /
        (2*(Real.pi+1)) ≤ ∑ t ∈ Finset.range p.stages.length,
        (Nat.clog 2 ((if (p.stage t).direct then 0 else (p.stage t).layout.width) + 1) : ℝ) := by
  obtain ⟨d,N,bound⟩ := M.polynomial lib
  refine ⟨d,N,fun q hq bg ε hε half ok => ?_⟩
  let x := List.replicate q true
  let p := M.circuit x lib
  let T := p.toTrial (library M.verifier)
  have len : x.length = q := List.length_replicate
  have hb := bound x (len.symm ▸ hq)
  rw [len] at hb
  obtain ⟨_,_,st,_,each⟩ := hb
  have loss := loss_bound T q ((q+1)^d) st (fun t ht => ⟨(each t ht).1,(each t ht).2.1⟩)
  refine T.installed_lower q bg ε hε half (fun i => ?_)
  refine (add_le_add_right loss _).trans ((ok i).trans_eq ?_)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [LayerTrial.score,orderedLayerLabel_installed]
  rfl

end Generator

end NPOracle.OracleDiagonal.Relative.Coherent
