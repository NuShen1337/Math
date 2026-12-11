import Theoretical.CCA2.Games.NativeCCAPublicOracleRefinement

set_option backward.isDefEq.respectTransparency false

/-! Zero-gate projection of the same trusted full cache into table rows.
Core, confirmation, pad and both authentication values all come from the
same stored value. Seeds and unused G bits are not table-decoder inputs.
-/
namespace NuSeal.NativeCCA.CacheToTable
open NandArithmetic ClassicalOracleBackend PublicOracleWiring
abbrev Bits := WordEncryption.Bits

def valueIndex {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat)
    (i : Fin (valueWidth base ell t)) : Fin (rowWidth base ell t) := i.natAdd (1+ell)

def labels {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    Fin (TableLogic.rowWidth (ell*c) t) → Fin (rowWidth base ell t) :=
  Fin.addCases
    (fun _ : Fin 1 => ((0 : Fin 1).castAdd ell).castAdd (valueWidth base ell t))
    (Fin.addCases (fun i => valueIndex base ell t (i.natAdd (CachedRowFactory.bundleWidth base ell t)))
      (Fin.addCases (fun i => valueIndex base ell t ((OracleBundle.confirmIndex (ell*base.coins) t i).castAdd (ell*c)))
        (Fin.addCases (fun _ : Fin 1 => valueIndex base ell t ((OracleBundle.padIndex (ell*base.coins) t).castAdd (ell*c)))
          (Fin.addCases (fun i => valueIndex base ell t ((OracleBundle.authFalseIndex (ell*base.coins) t i).castAdd (ell*c)))
            (fun i => valueIndex base ell t ((OracleBundle.authTrueIndex (ell*base.coins) t i).castAdd (ell*c)))))))

def rowCircuit {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    Circuit (rowWidth base ell t) (TableLogic.rowWidth (ell*c) t) := Circuit.select (labels base ell t)

theorem row_eval {p c ell t : Nat} (base : Primitive (p+1) c)
    (row : PriorityCircuit.Row ell (valueWidth base ell t)) :
    (rowCircuit base ell t).eval (CacheCircuit.encodeRow row) =
      TableLogic.encodeRow (CachedRowFactory.tableRow base row.1 row.2.2) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [rowCircuit,labels,CacheCircuit.encodeRow,TableLogic.encodeRow,CachedRowFactory.tableRow]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [rowCircuit,labels,valueIndex,CacheCircuit.encodeRow,TableLogic.encodeRow,CachedRowFactory.tableRow,CachedRowFactory.decodeCore]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [rowCircuit,labels,valueIndex,CacheCircuit.encodeRow,TableLogic.encodeRow,CachedRowFactory.tableRow,CachedRowFactory.decodeBundle,OracleBundle.decode]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [rowCircuit,labels,valueIndex,CacheCircuit.encodeRow,TableLogic.encodeRow,CachedRowFactory.tableRow,CachedRowFactory.decodeBundle,OracleBundle.decode]
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp only [rowCircuit,Circuit.eval_select,Function.comp_apply,labels,
              Fin.addCases_right,Fin.addCases_left,valueIndex,CacheCircuit.encodeRow,
              Fin.append_right,Fin.append_left,TableLogic.encodeRow,CachedRowFactory.tableRow,
              CachedRowFactory.decodeBundle,OracleBundle.decode,Bool.false_eq_true,↓reduceIte]

theorem row_gates {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : (rowCircuit base ell t).gates = 0 := rfl

def circuit {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Circuit (q*rowWidth base ell t) (q*TableLogic.rowWidth (ell*c) t) :=
  WordEncryption.bundle (fun r => (rowCircuit base ell t).relabel (fun i => finProdFinEquiv (r,i)))

theorem circuit_eval {p c ell t q : Nat} (base : Primitive (p+1) c)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    (circuit base ell t q).eval (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i))) =
      EncodedOracleDAG.Circuit.flattenBundle (fun i => TableLogic.encodeRow
        (CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)) := by
  rw [circuit,WordEncryption.bundle_eval]
  congr 1
  funext r
  rw [Circuit.eval_relabel]
  have hr : EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i)) ∘
      (fun i => finProdFinEquiv (r,i)) = CacheCircuit.encodeRow (rows r) := by
    funext i
    simp
  rw [hr,row_eval]

theorem circuit_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) : (circuit base ell t q).gates = 0 := by
  simp [circuit,WordEncryption.bundle_gates,row_gates]

end NuSeal.NativeCCA.CacheToTable
