import Theoretical.CCA2.Implementation.NativeCCATwoStageCircuit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Direct native membership in the retained public-query history. Only
occupied seed fields are read; inactive and decryption-only slots do not
count. No query-position guess or list-compaction algorithm is needed.
-/
namespace NuSeal.NativeCCA.SeedMembership
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring SamplingModel SamplingAgreement

def project {k v : Nat} (row : PriorityCircuit.Row k v) : PriorityCircuit.Row k 0 :=
  (row.1,row.2.1,Fin.elim0)

theorem castAdd_zero {k : Nat} (i : Fin k) : i.castAdd 0 = i := by apply Fin.ext; rfl

theorem append_empty {k : Nat} (x : Bits k) (i : Fin k) : Fin.append x (Fin.elim0 : Bits 0) i = x i := by
  change Fin.append x (Fin.elim0 : Bits 0) (i.castAdd 0) = x i
  rw [Fin.append_left]

theorem lookup_present {Key Value : Type*} [DecidableEq Key] (history : List (Key × Value)) (target : Key) :
    SparseCache.lookup history target ≠ none ↔ target ∈ history.map Prod.fst := by
  induction history with
  | nil => simp [SparseCache.lookup]
  | cons row rest ih =>
    rcases row with ⟨key,value⟩
    by_cases hk : target = key <;> simp [SparseCache.lookup,hk,ih]

theorem visible_projection {k v : Nat} (history : List (PriorityCircuit.Row k v)) :
    (CacheHistory.visible (history.map project)).map Prod.fst = (CacheHistory.visible history).map Prod.fst := by
  induction history with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨e,key,value⟩
    cases e <;> simp [CacheHistory.visible,project,ih]

def rowIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat)
    (i : Fin q) (j : Fin (1+ell)) : Fin (FiveDomainWiring.stateWidth base ell t q) :=
  (((finProdFinEquiv (i,j.castAdd (valueWidth base ell t))).natAdd p).natAdd (FiveDomainWiring.contextWidth base ell t))

def labels {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Fin (CacheCircuit.inputWidth ell 0 q+1) → Fin ((ell+FiveDomainWiring.stateWidth base ell t q)+1) :=
  Fin.addCases
    (Fin.addCases (fun i => (i.castAdd (FiveDomainWiring.stateWidth base ell t q)).castAdd 1)
      (fun i =>
        let pair := finProdFinEquiv.symm (Fin.cast (Nat.zero_add _) i)
        ((rowIndex base ell t q pair.1 pair.2).natAdd ell).castAdd 1))
    (fun i => i.natAdd (ell+FiveDomainWiring.stateWidth base ell t q))

def primitive {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Primitive (ell+FiveDomainWiring.stateWidth base ell t q) 1 :=
  ⟨1,(CacheCircuit.circuit ell 0 q).relabel (labels base ell t q)⟩

theorem labels_eval {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (rows : Rows base ell t q) (target : Bits ell) (seed : Bits 1) :
    Fin.append (Fin.append target (state ctx rows)) seed ∘ labels base ell t q =
      Fin.append (CacheCircuit.encodeInput target Fin.elim0 (fun i => project (rows i))) seed := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [labels,CacheCircuit.encodeInput]
    · refine Fin.addCases (fun i => Fin.elim0 i) (fun k => ?_) k
      obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective k
      have hc : Fin.cast (Nat.zero_add (q*CacheCircuit.rowWidth ell 0)) ((finProdFinEquiv (r,b)).natAdd 0) =
          finProdFinEquiv (r,b) := by apply Fin.ext; simp
      simp only [labels,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,hc,Equiv.symm_apply_apply]
      refine Fin.addCases (fun d => ?_) (fun i => Fin.elim0 i) b
      refine Fin.addCases (fun e => ?_) (fun e => ?_) d <;>
        simp only [rowIndex,state,FiveDomainWiring.state,CacheCircuit.encodeInput,project,
          Fin.append_left,Fin.append_right,castAdd_zero,Circuit.flattenBundle_apply]
      all_goals
        dsimp only [PublicOracleWiring.rowWidth,CacheCircuit.rowWidth]
        rw [EncodedOracleDAG.Circuit.flattenBundle_apply]
        simp only [CacheCircuit.encodeRow,append_empty,Fin.append_left,Fin.append_right]
  · simp [labels]

theorem primitive_run {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (rows : Rows base ell t q) (target : Bits ell) (seed : Bits 1) :
    (primitive base ell t q).run (Fin.append target (state ctx rows)) seed =
      fun _ : Fin 1 => decide (target ∈ seeds rows) := by
  have hp : (List.ofFn (fun i => project (rows i))).reverse = ((List.ofFn rows).reverse).map project := by
    rw [List.map_reverse,List.map_ofFn]
    rfl
  have hh := lookup_present (CacheHistory.visible (List.ofFn (fun i => project (rows i))).reverse) target
  have hk : (CacheHistory.visible (List.ofFn (fun i => project (rows i))).reverse).map Prod.fst = seeds rows := by
    rw [hp,visible_projection]
    rfl
  rw [hk] at hh
  funext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  change ((CacheCircuit.circuit ell 0 q).relabel (labels base ell t q)).eval (Fin.append (Fin.append target (state ctx rows)) seed) 0 = _
  rw [NandArithmetic.Circuit.eval_relabel,labels_eval]
  change (CacheCircuit.primitive ell 0 q).run (CacheCircuit.encodeInput target Fin.elim0 (fun i => project (rows i))) seed 0 = _
  rw [CacheHistory.native_lookup_refines]
  cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn (fun i => project (rows i))).reverse) target with
  | none =>
    have hn : target ∉ seeds rows := hh.not.mp (by simp [hl])
    simp [CacheHistory.answer,PriorityCircuit.pack,hn]
  | some value =>
    have hs : target ∈ seeds rows := hh.mp (by simp [hl])
    simp only [CacheHistory.answer,PriorityCircuit.pack,show decide (target ∈ seeds rows) = true from by simp [hs]]
    change Fin.append (fun _ : Fin 1 => true) value ((0 : Fin 1).castAdd 0) = true
    rw [Fin.append_left]

theorem gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (primitive base ell t q).circuit.gates = 5+q*(7*ell+10) := by
  simp [primitive,CacheCircuit.circuit_gates]

theorem primitive_law {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (rows : Rows base ell t q) (target : Bits ell) :
    (primitive base ell t q).law (Fin.append target (state ctx rows)) =
      FiniteRealLaw.pure (fun _ : Fin 1 => decide (target ∈ seeds rows)) := by
  apply FiniteRealLaw.eq_of_expect_eq
  intro test
  simp only [Primitive.law,FiniteRealLaw.expect_map,primitive_run,FiniteRealLaw.expect_const,FiniteRealLaw.expect_pure]

end NuSeal.NativeCCA.SeedMembership
