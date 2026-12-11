import Theoretical
import Audit.TheoreticalRoots

set_option backward.isDefEq.respectTransparency false
open Lean NuSeal NuSeal.NativeCCA

private partial def ownedClosure (env : Environment) (pending : List Name)
    (seen : Std.HashSet Name := {}) : Std.HashSet Name :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name || !(name.toString.startsWith "NuSeal.") then ownedClosure env rest seen
    else match env.find? name with
    | none => ownedClosure env rest (seen.insert name)
    | some info =>
      let deps := info.type.getUsedConstants.toList ++
        ((info.value? true).map (fun value => value.getUsedConstants.toList)).getD []
      ownedClosure env (deps++rest) (seen.insert name)

open Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for root in Audit.sourceTheorems do
    unless env.contains root do throwError "Missing source root: {root}"
    let axs ← liftCoreM (collectAxioms root)
    let bad := axs.filter fun ax => !(allowed.contains ax)
    unless bad.isEmpty do throwError "Unexpected axioms in {root}: {bad}"
  for root in Audit.theoreticalPaperTheorems do
    let some info := env.find? root | throwError "Missing paper root: {root}"
    let axs ← liftCoreM (collectAxioms root)
    unless axs.all allowed.contains do throwError "Unexpected axioms in {root}: {axs}"
    let trivial ← liftTermElabM do
      Meta.forallTelescope info.type fun _ goal =>
        Meta.withTransparency .all (Meta.isDefEq goal (mkConst ``True))
    if trivial then throwError "Paper root {root} concludes True"
  logInfo m!"PAPER_ROOTS_PASS: {Audit.theoreticalPaperTheorems.length} named theoretical counterparts"
  let used := ownedClosure env [``SourceMain.end_to_end]
  let chain : List Name := [
    ``SamplingTwoStage.complete_native_two_stage_observation_law,
    ``ResponseDistribution.primitive_law, ``ResponseAlignment.primitive_fixedResponse,
    ``ResponseResources.polynomial_family, ``ResponseGame.cca_to_actual_bit,
    ``SourceMean.mean_eq, ``SourceTransport.cca_to_mean,
    ``EncodedINDClassicalNative.Family.threshold_mem_goodMass,
    ``EncodedClassicalOriginalRecoveryComplete.compile_law_eq,
    ``EncodedClassicalOriginalRecoveryEventual.actual_program_eventually_returns_checked_answer,
    ``FinalSourceMatrixTM2.returnedOriginal_sound]
  for name in chain do
    unless used.contains name do throwError "The composed root does not use required chain theorem: {name}"
  let securityUsed := ownedClosure env [``SourceCCA2.negligible_on_legal_indices]
  unless securityUsed.contains ``ConstructedSourceMenu.native_all_menu_interfaces do
    throwError "CCA2 security does not construct the source maps"
  let some securityInfo := env.find? ``SourceCCA2.negligible_on_legal_indices | throwError "Missing CCA2 root"
  for name in securityInfo.type.getUsedConstants do
    if name.toString.endsWith ".MapComplete" || name.toString.endsWith ".MapSound" then
      throwError "External source-map correctness premise leaked into CCA2 root: {name}"
  logInfo m!"NATIVE_CCA_SOURCE_GUARD_PASS: {Audit.sourceTheorems.length} roots; {chain.length} required transitive proof dependencies"
  logInfo "SCOPE: classical-ROM native CCA to actual CPA to checked original-source solver; original full KeyGen; fixed-index coordinate/sign; complete physical resource bound; existing native iO/strong OT/Perfect premises; source maps constructed internally; growing seed length for CCA2 negligibility"

#check @SourceMain.end_to_end
#check @SourceCCA2.negligible_on_legal_indices
