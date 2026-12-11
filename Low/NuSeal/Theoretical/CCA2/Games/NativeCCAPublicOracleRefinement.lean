import Theoretical.CCA2.Implementation.NativeCCAPublicOracleCircuit

set_option backward.isDefEq.respectTransparency false

/-! Inductive cached-core invariant and exact four-domain reply interface.
The invariant is derived from actual native row generation and cache reuse.
-/
namespace NuSeal.NativeCCA.PublicOracleRefinement
open ClassicalOracleBackend PublicOracleWiring
open PublicOracleCircuit

theorem lookup_predicate {k v : Nat} (good : Bits k → Bits v → Prop)
    (history : List (PriorityCircuit.Row k v))
    (hgood : ∀ row ∈ history, row.1 = true → good row.2.1 row.2.2)
    (key : Bits k) (value : Bits v)
    (hlookup : SparseCache.lookup (CacheHistory.visible history) key = some value) : good key value := by
  induction history with
  | nil => simp [CacheHistory.visible,SparseCache.lookup] at hlookup
  | cons row history ih =>
    rcases row with ⟨enabled,savedKey,savedValue⟩
    have htail : ∀ r ∈ history, r.1 = true → good r.2.1 r.2.2 :=
      fun r hr => hgood r (List.mem_cons_of_mem _ hr)
    cases enabled with
    | false =>
      apply ih htail
      simpa only [CacheHistory.visible,Bool.false_eq_true,↓reduceIte] using hlookup
    | true =>
      by_cases hk : key = savedKey
      · subst key
        have hv : savedValue = value := by simpa [CacheHistory.visible,SparseCache.lookup] using hlookup
        subst value
        exact hgood (true,savedKey,savedValue) (List.mem_cons_self) rfl
      · apply ih htail
        simpa [CacheHistory.visible,SparseCache.lookup,hk] using hlookup

def ValidRows {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) : Prop :=
  ∀ i, (rows i).1 = true → CachedRowFactory.Valid base pub (rows i).2.1 (rows i).2.2

theorem selected_valid {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : ValidRows base pub rows)
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    CachedRowFactory.Valid base pub seed (selected base true pub seed rows packet) := by
  have hgood : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true →
      CachedRowFactory.Valid base pub row.2.1 row.2.2 := by
    intro row hr
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
    subst row
    exact hrows i
  change CachedRowFactory.Valid base pub seed (CacheAccess.reply true seed _ rows)
  rw [CacheAccess.enabled_reply]
  cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
  | none => exact CachedRowFactory.value_valid base pub seed packet
  | some value => exact lookup_predicate (CachedRowFactory.Valid base pub) (List.ofFn rows).reverse hgood seed value hl

theorem recorded_valid {p c ell t q : Nat} (base : Primitive (p+1) c) (e : Bool) (pub : Bits p) (seed : Bits ell)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : ValidRows base pub rows)
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    ValidRows base pub (CacheTransition.appendRows rows (e,seed,selected base e pub seed rows packet)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [CacheTransition.appendRows,Fin.lastCases_last]
    intro he
    subst e
    exact selected_valid base pub seed rows hrows packet
  · simpa only [CacheTransition.appendRows,Fin.lastCases_castSucc] using hrows j

theorem disabled_projection {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (pub : Bits p)
    (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    projection base op masked (selected base false pub seed rows packet) = fun _ => false := by
  simp only [selected,CacheAccess.disabled_reply]
  cases op <;> funext i <;>
    simp [projection,CachedRowFactory.decodeBundle,OracleBundle.decode,Function.comp_def]

def request {ell : Nat} (op : Domain) (seed : Bits ell) (masked : Bool) : Interaction.Request (Bits ell) :=
  match op with
  | .coins => .coins seed
  | .confirm => .confirm seed
  | .pad => .pad seed
  | .auth => .auth seed masked

def embedReply {g t : Nat} : (op : Domain) → Bits (replyWidth g t op) → Interaction.Reply (Bits g) (Bits t)
  | .coins,value => .inl value
  | .confirm,value => .inr (.inl value)
  | .pad,value => .inr (.inr (value (0 : Fin 1)))
  | .auth,value => .inr (.inl value)

/-- The enabled response is literally the existing Interaction reply for
the chosen cached bundle. No unused G/J/H/T or core field is disclosed. -/
theorem projection_reply {p c ell t : Nat} (base : Primitive (p+1) c) (op : Domain)
    (seed : Bits ell) (masked : Bool) (value : Bits (valueWidth base ell t)) :
    embedReply (g := ell*base.coins) (t := t) op (projection base op masked value) =
      Interaction.answer (InteractionLazy.oracles (fun _ : Bits ell => CachedRowFactory.decodeBundle base value))
        (request op seed masked) := by
  cases op <;> rfl

theorem functional_cache_update {p c ell t q : Nat} (base : Primitive (p+1) c) (e : Bool) (pub : Bits p) (seed : Bits ell)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    SparseCache.lookup (CacheHistory.visible (List.ofFn (CacheTransition.appendRows rows
      (e,seed,selected base e pub seed rows packet))).reverse) =
      if e then
        match SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
        | some _ => SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse)
        | none => Function.update (SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse)) seed
            (some (CachedRowFactory.value base pub seed packet))
      else SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) := by
  simp only [selected]
  rw [CacheTransition.appended_history]
  cases e with
  | false => simp only [CacheHistory.record_lookup,Bool.false_eq_true,↓reduceIte]
  | true =>
    rw [CacheAccess.enabled_reply]
    cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
    | none => simp only [Option.getD_none,CacheHistory.record_lookup,↓reduceIte]
    | some saved =>
      simp only [Option.getD_some,↓reduceIte]
      exact CacheHistory.duplicate_hit_keeps_cache seed saved (List.ofFn rows).reverse hl

end NuSeal.NativeCCA.PublicOracleRefinement
