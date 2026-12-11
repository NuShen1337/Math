import Solution
import Audit.TheoreticalRoots
import Lean.Util.CollectAxioms

/-! Audit headline paper counterparts for strict axioms, non-triviality, and absence
of leaked external hypothesis premises on unconditional theorems. -/
open Lean Elab Command

private def externalHyps : List Name := [
  ``NPOracle.H2Lowness.ArvindKoblerNPMVLowness,
  ``NPOracle.FixedModH2.AKLownessHypothesis,
  ``NPOracle.FixedModH2.PrimeAKLownessHypothesis,
  ``NPOracle.FixedModH2.ShiftAKLownessHypothesis,
  ``NPOracle.FixedModH2.PHAKLownessHypothesis,
  ``NPOracle.GameComplexity.FeigeLovaszMIP,
  ``NPOracle.GameComplexity.NExpNotNSubexp,
  ``NPOracle.GameComplexity.FixedTopologyFeigeLovaszMIP,
  ``NPOracle.GameComplexity.WilliamsLowerBound,
  ``NPOracle.ReverseGame.FeigeLovaszMIP₂
]

private def unconditionalRoots : List Name := [
  `NPOracle.compatibleChains,
  `NPOracle.exactHeight,
  `NPOracle.orderedRandomizedMinimax,
  `NPOracle.orderedSingleBatchSpectralOptimum,
  `NPOracle.qgateUq4ElementaryExactIff,
  `NPOracle.relativeUniformCircuitSeparation,
  `NPOracle.tilingMathlibPolynomialReduction,
  `NPOracle.h2AkThm16Low,
  `NPOracle.h2AkThm20Low,
  `NPOracle.h2TwoSidedHasSafeEmpty,
  `NPOracle.h2Ak02Lemma19ZeroOnEmptyAdvice,
  `NPOracle.h2PhInSigmaTwoLogAdvice,
  `NPOracle.h2PhInThetaThree,
  `NPOracle.fixedModH1Unconditional,
  `NPOracle.fixedModH2SingleValued,
  `NPOracle.sgMinCertGraphSigmaThreeComplete,
  `NPOracle.g1CompileGameRank,
  `NPOracle.r3BidirectionalAffineAndMetric,
  `NPOracle.rgBridgeProbePreservingCompilerExists,
  `NPOracle.lcLocalCertCorollary1AmCoam,
  `NPOracle.lcBhzOfNpHard,
  `NPOracle.lcLocalCertCorollary2Npsv,
  `NPOracle.wlL1TwoSidedAdvice,
  `NPOracle.wlL2TrajectoryUniqueness,
  `NPOracle.wlL3CollapseUnconditional
]

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  for root in Audit.headlineTheorems do
    let some info := env.find? root | throwError "Missing headline root: {root}"
    let axs ← liftCoreM (collectAxioms root)
    unless axs.all allowed.contains do
      throwError "Unexpected axioms in {root}: {axs}"
    let head ← liftTermElabM do
      Meta.forallTelescope info.type fun _ goal => pure (goal.getAppFn.constName?.getD .anonymous)
    if head == ``True then throwError "Headline root {root} concludes True"
  for root in unconditionalRoots do
    let some info := env.find? root | throwError "Missing unconditional root: {root}"
    for c in info.type.getUsedConstants do
      if externalHyps.contains c then
        throwError "External hypothesis {c} leaked into unconditional root {root}"
  logInfo m!"HEADLINE_AUDIT_PASS: {Audit.headlineTheorems.size} roots; {unconditionalRoots.length} unconditional-premise guards"
