import Theoretical.LocalCert.LocalCertCouplingModel
import Theoretical.LocalCert.LocalCertHashModel
import Theoretical.LocalCert.LocalCertAMAMModel
import Theoretical.Machines.BitOracle.BitOracleReplayModel
import Theoretical.Machines.BitOracle.BitOracleTraceModel

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial BitEmit BitOracleTime BitOracleReplay
  SATQueryCertificate RawSATBatch H2Lowness

/-- Unroll a `BitOracleTime.Machine` for `t` ticks from configuration `c` into a
variable-depth `OracleDecision` tree recording only actual oracle-call ticks. -/
def machineDecision (M : Machine) (c : M.base.Cfg) : Nat → OracleDecision (List Bool) Bool
  | 0 => .result (report M c)
  | t + 1 =>
      match M.queryAt c with
      | some z => .ask z (fun b => machineDecision M (advance M c b) t)
      | none => machineDecision M (advance M c false) t

/-- Uniform local-certification system for a language `L` (§B.2):
a clocked randomized adaptive reduction `R` making at most `q(|x|) ≥ 1` queries to a
stateless randomized-response oracle `A(z) ~ Bernoulli(p(z))`, together with a
polynomial-time hidden-variable representation `(ctx, witLen, ver, outBit)` valid on
`Good` queries and a uniform `AM` approximate size upper-bound protocol `upperAM`
on contexts arising from `Good` queries. -/
structure LocalCertSystem (L : List Bool → Prop) where
  R : Machine
  coins : Polynomial Nat
  time : Polynomial Nat
  queries : Polynomial Nat
  queries_pos : ∀ n, 1 ≤ queries.eval n
  depth_le : ∀ (x : List Bool) (r : Transcript (coins.eval x.length)),
    decisionDepth (machineDecision R (initial R (beforeInput x r)) (time.eval x.length)) ≤
      queries.eval x.length
  p : List Bool → ℝ
  p_valid : ValidProb p
  ctx : List Bool → List Bool
  ctx_writes : Writes (id : List Bool → List Bool) ctx
  witLen : Polynomial Nat
  ver : List Bool → List Bool → Bool
  ver_tests : Tests (fun a : List Bool × List Bool => frame a.1 a.2) (fun a => ver a.1 a.2)
  outBit : List Bool → List Bool → Bool
  outBit_tests : Tests (fun a : List Bool × List Bool => frame a.1 a.2) (fun a => outBit a.1 a.2)
  Good : List Bool → Prop
  good_pos : ∀ z, Good z → 0 < witCount witLen.eval ver (ctx z)
  good_prob : ∀ z, Good z →
    p z = (answerWitCount ctx witLen.eval ver outBit z true : ℝ) /
      (witCount witLen.eval ver (ctx z) : ℝ)
  upperAM : ApproxUpperBoundAM witLen.eval ver (fun t => ∃ z, Good z ∧ ctx z = t)
  err_le_third : ∀ x : List Bool,
    avgExecExpect (pOpt p)
      (fun r : Transcript (coins.eval x.length) =>
        padTree false (queries.eval x.length)
          (machineDecision R (initial R (beforeInput x r)) (time.eval x.length)))
      (fun _ ty => @ite ℝ (ty.2 ≠ characteristic L x) (Classical.propDecidable _) 1 0) ≤
      (1 / 3 : ℝ)

namespace LocalCertSystem

variable {L : List Bool → Prop} (S : LocalCertSystem L)

/-- Fixed-depth padded adaptive query tree of `S.R` on input `x` and coin tape `r`. -/
def tree (x : List Bool) (r : Transcript (S.coins.eval x.length)) :
    AdaptiveTree (Option (List Bool)) Bool (S.queries.eval x.length) :=
  padTree false (S.queries.eval x.length)
    (machineDecision S.R (initial S.R (beforeInput x r)) (S.time.eval x.length))

/-- Error probability `e_R(x) = Pr[R^A(x) ≠ L(x)]` against the ideal stateless oracle `A` (§B.2.1). -/
noncomputable def errProb (x : List Bool) : ℝ :=
  avgExecExpect (pOpt S.p) (S.tree x)
    (fun _ ty => @ite ℝ (ty.2 ≠ characteristic L x) (Classical.propDecidable _) 1 0)

/-- Bad-query predicate `Bad := ¬ Good` (§B.2.2). -/
def Bad (z : List Bool) : Prop := ¬ S.Good z

/-- Bad-query hit probability `h_x = Pr[∃ i ≤ q, Z_i ∈ B]` against the ideal oracle `A` (§B.3). -/
noncomputable def badProb (x : List Bool) : ℝ :=
  avgExecExpect (pOpt S.p) (S.tree x)
    (fun _ ty => @ite ℝ (∃ i : Fin (S.queries.eval x.length), ∃ z, (ty.1 i).1 = some z ∧ S.Bad z)
      (Classical.propDecidable _) 1 0)

/-- Averaged variable-query counting measure `Λ_x(z) = E[∑_{i ≤ T} 1[Z_i = z]]` on input `x` (§B.5). -/
noncomputable def countingMeasureAt (x z : List Bool) : ℝ :=
  (∑ r : Transcript (S.coins.eval x.length),
    countingMeasure S.p (machineDecision S.R (initial S.R (beforeInput x r)) (S.time.eval x.length)) z) /
    (Fintype.card (Transcript (S.coins.eval x.length)) : ℝ)

/-- Uniformly averaged step-`i` query marginal on `Option (List Bool)`. -/
noncomputable def stepMarginalAt (x : List Bool) (i : Fin (S.queries.eval x.length))
    (z : Option (List Bool)) : ℝ :=
  avgStepMarginal (pOpt S.p) (S.tree x) i z

/-- Uniformly averaged query occupancy `ν̄_x(z)` on actual queries `z : List Bool` (§B.5). -/
noncomputable def occupancyAt (x z : List Bool) : ℝ :=
  avgOccupancy (pOpt S.p) (S.tree x) (some z)

end LocalCertSystem

end NPOracle.LocalCert
