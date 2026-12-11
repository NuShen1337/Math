import Audit.ScalarRoots

/-! Compare elaborated theorem types in two separately imported environments. -/
open Lean

/-- Follow proof terms (including private helper theorems) within this project. -/
private def proofClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut pending := [root]
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == `Solution || Name.isPrefixOf `Paper owner do continue
    seen := seen.insert n
    if let some (.thmInfo thm) := env.find? n then
      pending := thm.value.getUsedConstants.toList ++ pending
  return seen

private def requireSteps (env : Environment) (root : Name) (steps : List Name) : IO NameSet := do
  let used := proofClosure env root
  for step in steps do
    unless used.contains step do throw <| IO.userError s!"Proof of {root} does not reach {step}"
  return used

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := Audit.comparedTheorems
  if names.isEmpty then throw <| IO.userError "No scalar theorems to compare."
  let challenge ← importModules #[{module := `Challenge}] {}
  let solution ← importModules #[{module := `Solution}] {}
  if solution.allImportedModuleNames.contains `Challenge then
    throw <| IO.userError "Solution imports Challenge."
  for n in names do
    let some (.thmInfo a) := challenge.find? n | throw <| IO.userError s!"Missing challenge theorem {n}"
    let some (.thmInfo b) := solution.find? n | throw <| IO.userError s!"Missing solution theorem {n}"
    unless a.levelParams == b.levelParams && a.type == b.type do
      throw <| IO.userError s!"Different theorem type for {n}"
  IO.println s!"Identical theorem types in separate environments: {names.size}."
  let used ← requireSteps solution `Solution.original_cca2_profile
    [`Solution.adaptive_cca2, `Solution.adaptive_coupling, `Solution.single_batch_reduction,
     `NuSeal.BatchCCA.adaptive_bound, `NuSeal.BatchCCA.program_header,
     `NuSeal.BatchCCA.missing_bound, `NuSeal.BatchCCA.single_independent]
  if used.contains `Solution.cca_loss then throw <| IO.userError "CCA2 depends on the auxiliary loss lemma."
  let _ ← requireSteps solution `Solution.scalar_family_gap
    [`Solution.support_gap, `Paper.original_to_core]
  let scalar ← requireSteps solution `Solution.scalar_cca2_lwe
    [`Solution.adaptive_cca2, `Solution.single_batch_reduction, `NuSeal.OriginalScalar.scalar_cpa,
     `NuSeal.OriginalScalar.native_branch, `NuSeal.OriginalScalar.uniform_fair,
     `NuSeal.OriginalScalar.sampling_gap, `NuSeal.OriginalScalar.error_tensor,
     `NuSeal.OriginalScalar.mask_bias, `NuSeal.OriginalScalar.grid_bias,
     `NuSeal.OriginalScalar.failure_coupling, `NuSeal.OriginalScalar.keygen_legal,
     `NuSeal.OriginalScalar.residual_moment, `NuSeal.OriginalScalar.batch_residual_bound]
  if scalar.contains `Solution.original_cca2_profile || scalar.contains `Solution.cca_loss then
    throw <| IO.userError "The scalar proof uses a conditional or bookkeeping corollary."
  let _ ← requireSteps solution `NuSeal.OriginalScalar.chosen_profile
    [`NuSeal.OriginalScalar.chosen_cpa, `NuSeal.OriginalScalar.sampling_gap,
     `NuSeal.OriginalScalar.encrypt_response, `NuSeal.OriginalScalar.mask_bias]
  let native ← requireSteps solution `Solution.native_scalar_cca2
    [`Solution.adaptive_cca2, `Solution.single_batch_reduction, `Solution.scalar_correctness_273,
     `NuSeal.OriginalScalar.scalar_cpa, `NuSeal.OriginalScalar.ideal_failure_274,
     `NuSeal.OriginalScalar.rounded_mgf, `NuSeal.OriginalScalar.failure_coupling,
     `NuSeal.OriginalScalar.error_word_distance, `NuSeal.OriginalScalar.error_search_cdf,
     `NuSeal.OriginalScalar.CDF.normalizer_accuracy, `NuSeal.OriginalScalar.CDF.state_accuracy,
     `NuSeal.OriginalScalar.CDF.taylor_error, `NuSeal.OriginalScalar.cdf_discrepancy_bound]
  if native.contains `Solution.original_cca2_profile then
    throw <| IO.userError "Native numerical proof depends on the conditional profile."
  let keySteps := [`NuSeal.OriginalScalar.full_public_key_bias, `NuSeal.OriginalScalar.matrix_bias,
    `NuSeal.OriginalScalar.hash_one_column, `NuSeal.FiniteLaw.universal_hash_sq,
    `NuSeal.OriginalScalar.syndrome_universal, `NuSeal.OriginalScalar.secret_cdf_cells,
    `NuSeal.OriginalScalar.secret_peak, `NuSeal.OriginalScalar.clipping_bias, `NuSeal.OriginalScalar.secret_tail]
  let _ ← requireSteps solution `Solution.scalar_chosen_cpa_774
    ([`NuSeal.OriginalScalar.chosen_cpa, `NuSeal.OriginalScalar.full_error_sampler_bias] ++ keySteps)
  let _ ← requireSteps solution `Solution.scalar_cca2_774 ([`Solution.native_scalar_cca2] ++ keySteps)
  IO.println "Verified the scalar games, sampler couplings, one-batch reduction and signed-witness dependencies."

