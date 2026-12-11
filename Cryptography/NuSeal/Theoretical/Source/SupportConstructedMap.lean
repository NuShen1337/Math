import Theoretical.Source.SupportBaseNand
import Theoretical.Source.SupportIncidenceCircuit

/-! The actual source-map interface, assembled from the checked global PCP
query algorithm, actual NAND circuits and fixed-dimension normalization.
No source correctness, target complexity, or whole-wrapper budget is assumed.
The existence result is a nonuniform polynomial-size circuit family; it does
not assert a uniformly generated Lean circuit-code serializer. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.SupportConstructedMap
open NandArithmetic SupportRegCSPBridge

/-- Read only the actual output bits of an executed NAND circuit. -/
def evaluatedMatrix (k N : Nat) (c : Circuit (k+1) (N^2*N^2)) (input : Fin (k+1) → Bool) :
    Fin (N^2) → Fin (N^2) → Int :=
  fun row col=>FixedNormalizationCircuit.boolInt (c.eval input (finProdFinEquiv (row,col)))

/-- The concrete table and concrete normalizer share one input and compose. -/
theorem exists_normalized_circuits (t : Nat) :
    ∃ A j : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      ∃ c : Circuit (k+1) (SupportBaseNand.matrixWidth f t),
        (∀ (input : Fin (k+1) → Bool) (row col : Fin ((SupportPublicSource.index f t)^2)),
          FixedNormalizationCircuit.boolInt (c.eval input (finProdFinEquiv (row,col)))=
            SupportPublicSource.matrix f (fun i=>input i.castSucc) t row col) ∧
        c.gates≤A*(f.gates+f.wires+k+2)^j := by
  obtain ⟨A,j,hc⟩ := SupportIncidenceCircuit.exists_incidence_circuits t
  refine ⟨A+3,j,fun r k f=>?_⟩
  obtain ⟨table,heval,hgates⟩ := hc r k f
  exact ⟨SupportBaseNand.circuit f t table,
    SupportBaseNand.circuit_eval f t table heval,
    SupportBaseNand.circuit_gates_le f t table A j hgates⟩

/-- All coefficients and degrees precede every public circuit and runtime key.
The extra input is an arbitrary constant-synthesis seed; it does not affect
support membership or either source promise. This includes r=0 and k=0. -/
theorem exists_base_source_interface :
    ∃ C d A j : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      ∃ N : Nat, ∃ c : Circuit (k+1) (N^2*N^2),
        SourcePromise.LegalIndex N ∧ N≤C*(f.gates+f.wires+k+2)^d ∧
        c.gates≤A*(f.gates+f.wires+k+2)^j ∧
        (∀ (key : Fin k → Bool) (seed : Bool), InSupport f key →
          SourcePromise.Yes N (evaluatedMatrix k N c (Fin.lastCases seed key))) ∧
        (∀ (key : Fin k → Bool) (seed : Bool), ¬InSupport f key →
          SourcePromise.No N (evaluatedMatrix k N c (Fin.lastCases seed key))) := by
  obtain ⟨t,C,d,ht,hsource⟩ := SupportPublicSource.fixed_public_source
  obtain ⟨A,j,hcircuits⟩ := exists_normalized_circuits t
  refine ⟨C,d,A,j,fun r k f=>?_⟩
  obtain ⟨c,heval,hgates⟩ := hcircuits r k f
  have he (key : Fin k → Bool) (seed : Bool) :
      evaluatedMatrix k (SupportPublicSource.index f t) c (Fin.lastCases seed key)=
        SupportPublicSource.matrix f key t := by
    funext row col
    simpa only [evaluatedMatrix,Fin.lastCases_castSucc] using heval (Fin.lastCases seed key) row col
  have href := hsource r k f (fun _=>false)
  refine ⟨SupportPublicSource.index f t,c,href.1,href.2.2.1,hgates,?_,?_⟩
  · intro key seed hkey
    rw [he]
    exact (hsource r k f key).2.2.2.1 hkey
  · intro key seed hkey
    rw [he]
    exact (hsource r k f key).2.2.2.2 hkey

end NuSeal.Exploration.SupportConstructedMap
#print axioms NuSeal.Exploration.SupportConstructedMap.exists_base_source_interface
