import Theoretical.Compiler.CompilerFwdCircuitWitness

/-! # Common polynomial gates in the actual ordinary-input length -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit NandArithmetic SourceEncoding

/-- The original guard and every scalar payload bit are charged. -/
theorem outputLength_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    CompiledPublicData.length g N = payloadLength g N+1 := by
  change ((256*(params g N).width)*1)*(width g N+1)+1 =
    ((params g N).width*256)*(width g N+1)+1
  ring

/-- All construction parameters, including graph gates and magnitude width,
are bounded by the actual descriptor/tape/point input. -/
theorem dimensions_le_input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (params g N).width ≤ inputLength g N ∧
    (params g N).width*((commonProgram g).tagWidth N) ≤ inputLength g N ∧
    width g N ≤ inputLength g N+1 ∧ g.program.gates ≤ inputLength g N := by
  have hT : (commonProgram g).rawTapeLength N ≤ inputLength g N := by
    dsimp only [inputLength, commonInputLength]
    omega
  have hc : (params g N).width ≤ (commonProgram g).rawTapeLength N :=
    CompilerTagCircuit.columns_le_publicTapeLength _ _ _ _ _ _
  have ht : (params g N).width*((commonProgram g).tagWidth N) ≤ (commonProgram g).rawTapeLength N :=
    CompilerTagCircuit.tagBits_le_publicTapeLength _ _ _ _ _ _
  have hpos : 1 ≤ (params g N).width := by
    have h := parameter_width_gt_twice_k (params g N)
    omega
  have htag : (commonProgram g).tagWidth N ≤ (commonProgram g).rawTapeLength N := by
    have h := Nat.mul_le_mul_right ((commonProgram g).tagWidth N) hpos
    simpa only [Nat.one_mul] using h.trans ht
  have hR : (params g N).radius ≤ 2*(params g N).n := by
    have h := parameter_radius_square_lt (params g N)
    nlinarith
  have hw : width g N ≤ (params g N).radius+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    exact (Nat.lt_two_pow_self).le
  have hmag : width g N ≤ (commonProgram g).rawTapeLength N+1 := by
    change Nat.clog 2 ((params g N).width+1)+2*(params g N).n ≤ _ at htag
    omega
  have hg : g.program.gates ≤ (params g N).width := by
    have h := parameter_coreColumns_lt_width (params g N)
    have hwire := g.program.wire_count
    change 2*(m+2*(commonProgram g).clauses.length)+(params g N).pinCount < (params g N).width at h
    omega
  exact ⟨hc.trans hT, ht.trans hT, by omega, hg.trans (hc.trans hT)⟩

theorem payload_le_inputPolynomial {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    payloadLength g N ≤ 512*(inputLength g N+1)^2 := by
  obtain ⟨hc,ht,hw,hg⟩ := dimensions_le_input g N
  have hp := Nat.mul_le_mul (by omega : (params g N).width*256 ≤ 256*(inputLength g N+1))
    (by omega : width g N+1 ≤ 2*(inputLength g N+1))
  unfold payloadLength
  nlinarith

theorem outputLength_le_inputPolynomial {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    CompiledPublicData.length g N ≤ 513*(inputLength g N+1)^2 := by
  rw [outputLength_eq]
  have hp := payload_le_inputPolynomial g N
  have h : 1 ≤ (inputLength g N+1)^2 := by
    have hp : 0 < (inputLength g N+1)^2 := by positivity
    omega
  omega

/-- A purely numeric envelope: no graph-dependent coefficient is hidden. -/
theorem signedGateBound_le (L c t w : Nat) (hc : c ≤ L) (ht : c*t ≤ L) (hw : w ≤ L+1) :
    forwardGateBound c t (w+1)+3*w+10 ≤ 281*(L+1)^4 := by
  let u := L+1
  have hu : 1 ≤ u := by omega
  have hcu : c ≤ u := by omega
  have hctu : c*t ≤ u := by omega
  have hwu : w ≤ u := hw
  have h2 : u ≤ u^2 := le_self_pow hu (by decide : 2 ≠ 0)
  have h3 : u^2 ≤ u^3 := pow_le_pow_right' hu (by decide : 2 ≤ 3)
  have h4 : u^3 ≤ u^4 := pow_le_pow_right' hu (by decide : 3 ≤ 4)
  have hr : CompilerTagCircuit.gateBound c t ≤ 43*u^2 := by
    have hc2 := Nat.pow_le_pow_left (by omega : c ≤ u) 2
    unfold CompilerTagCircuit.gateBound
    nlinarith
  have hi : 2*CompilerTagCircuit.gateBound c t+40*c+7 ≤ 133*u^2 := by nlinarith
  have hp := Nat.mul_le_mul (by omega : c ≤ u) hi
  have hin : c*(2*CompilerTagCircuit.gateBound c t+40*c+7)+1 ≤ 134*u^3 := by nlinarith
  have hp2 := Nat.mul_le_mul (by omega : w+1 ≤ 2*u) hin
  unfold forwardGateBound
  change (w+1)*(c*(2*CompilerTagCircuit.gateBound c t+40*c+7)+1)+3*w+10 ≤ 281*u^4
  nlinarith

theorem witnessCircuit_gates_le_input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (witnessCircuit g N).gates ≤ 200000*(inputLength g N+1)^6 := by
  apply (witnessCircuit_gates_le g N).trans
  let u := inputLength g N+1
  have hu : 1 ≤ u := by omega
  obtain ⟨hc,ht,hw,hg⟩ := dimensions_le_input g N
  have hp := payload_le_inputPolynomial g N
  have ho := outputLength_le_inputPolynomial g N
  have hs := signedGateBound_le (inputLength g N) (params g N).width ((commonProgram g).tagWidth N)
    (width g N) hc ht hw
  change signedCoefficientGateBound g N ≤ 281*u^4 at hs
  have hlinear : 38+8*(width g N+1) ≤ 54*u := by dsimp only [u]; omega
  have hprod1 := Nat.mul_le_mul hp hlinear
  have hprod2 := Nat.mul_le_mul ho hs
  have hpow : u^3 ≤ u^6 := pow_le_pow_right' hu (by decide : 3 ≤ 6)
  have hpow1 : u ≤ u^6 := le_self_pow hu (by decide : 6 ≠ 0)
  unfold gateBound
  change 3+g.program.gates+payloadLength g N*(38+8*(width g N+1))+
    CompiledPublicData.length g N*signedCoefficientGateBound g N ≤ 200000*u^6
  change payloadLength g N*(38+8*(width g N+1)) ≤ 512*u^2*(54*u) at hprod1
  change CompiledPublicData.length g N*signedCoefficientGateBound g N ≤ 513*u^2*(281*u^4) at hprod2
  have hgg : g.program.gates ≤ u := by dsimp only [u]; omega
  nlinarith

end NuSeal.CompilerFwdCircuit
