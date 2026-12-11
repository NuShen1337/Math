import Theoretical.CCA2.Implementation.NativeCCAFrontendCache
import Theoretical.CCA2.Games.NativeCCAFrontendTwoStage

set_option backward.isDefEq.respectTransparency false

/-! Layout identities needed to connect complete native tapes to a typed
physical cache execution. Starting slots are an explicit offset, allowing a
later native stage to retain all slots of an earlier one.
-/
namespace NuSeal.NativeCCA.SamplingLayout
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring

def implementation {p c : Nat} (base : Primitive (p+1) c) (ell t offset : Nat) :
    StatefulBackend.Implementation (Frontend.Sig base ell t)
      (fun q => FiveDomainWiring.stateWidth base ell t (offset+q)) :=
  fun q op => FiveDomainCircuit.primitive base ell t (offset+q) op

theorem first_append {a b : Nat} (x : Bits a) (y : Bits b) : StatefulBackend.first (Fin.append x y) = x := by
  funext i
  exact Fin.append_left x y i

theorem second_append {a b : Nat} (x : Bits a) (y : Bits b) : StatefulBackend.second (Fin.append x y) = y := by
  funext i
  exact Fin.append_right x y i

theorem args_roundtrip {ell : Nat} (op : Domain) (raw : Bits (arity ell op)) :
    PublicOracleWiring.args op (Frontend.querySeed op raw) (Frontend.queryMasked op raw) = raw := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [PublicOracleWiring.args,Frontend.querySeed]
  · cases op <;> simp only [extra] at j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp [PublicOracleWiring.args,Frontend.queryMasked]

def packetOf {p c ell t : Nat} (base : Primitive (p+1) c) (raw : Bits (valueWidth base ell t)) :
    Bits (CachedRowFactory.bundleWidth base ell t) := fun i => raw (i.castAdd (ell*c))

theorem packet_value {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    packetOf base (CachedRowFactory.value base pub seed packet) = packet := by
  funext i
  simp [packetOf,CachedRowFactory.value]

theorem reconstruct_value {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (raw : Bits (valueWidth base ell t)) (hvalid : CachedRowFactory.Valid base pub seed raw) :
    CachedRowFactory.value base pub seed (packetOf base raw) = raw := by
  have hc : CachedRowFactory.core base pub seed (packetOf base raw) = CachedRowFactory.decodeCore base raw :=
    hvalid.symm
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [CachedRowFactory.value,packetOf]
  · simp only [CachedRowFactory.value,Fin.append_right,hc,CachedRowFactory.decodeCore,Function.comp_apply]

def cache {p c ell t q : Nat} (base : Primitive (p+1) c)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    LazyOracle.Cache (Bits ell) (Bits (CachedRowFactory.bundleWidth base ell t)) :=
  fun seed => (SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed).map (packetOf base)

theorem appended_history {k v q : Nat} (rows : Fin q → PriorityCircuit.Row k v)
    (row : PriorityCircuit.Row k v) :
    (List.ofFn (CacheTransition.appendRows rows row)).reverse = row::(List.ofFn rows).reverse := by
  rw [List.ofFn_succ_last,List.reverse_append]
  simp [CacheTransition.appendRows]

theorem cache_record {p c ell t q : Nat} (base : Primitive (p+1) c)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (e : Bool) (seed : Bits ell)
    (value : Bits (valueWidth base ell t)) :
    cache base (CacheTransition.appendRows rows (e,seed,value)) =
      if e then Function.update (cache base rows) seed (some (packetOf base value)) else cache base rows := by
  funext key
  simp only [cache,appended_history,CacheHistory.record_lookup]
  cases e with
  | false => rfl
  | true =>
    by_cases hk : key = seed <;> simp [Function.update,hk]
    rfl

theorem cache_blank {p c ell t q : Nat} (base : Primitive (p+1) c)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    cache base (CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t)) = cache base rows := by
  exact cache_record base rows false (fun _ => false) (fun _ => false)

theorem cache_lookup {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (hrows : PublicOracleRefinement.ValidRows base pub rows) (seed : Bits ell) :
    SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed =
      (cache base rows seed).map (CachedRowFactory.value base pub seed) := by
  cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
  | none => simp [cache,hl]
  | some saved =>
    have hh : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true →
        CachedRowFactory.Valid base pub row.2.1 row.2.2 := by
      intro row hr
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
      subst row
      exact hrows i
    have hv := PublicOracleRefinement.lookup_predicate (CachedRowFactory.Valid base pub)
      (List.ofFn rows).reverse hh seed saved hl
    simp only [cache,hl,Option.map_some,reconstruct_value base pub seed saved hv]

end NuSeal.NativeCCA.SamplingLayout
