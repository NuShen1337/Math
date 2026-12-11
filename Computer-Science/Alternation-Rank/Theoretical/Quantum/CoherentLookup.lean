import Theoretical.Quantum.CoherentBatch
import Theoretical.Quantum.LookupModel

open scoped BigOperators

namespace NPOracle

variable {Addr Work : Type} {k q : Nat}

private theorem load_involutive (key : Addr → Transcript q) :
    Function.Involutive (lookupLoad (k := k) (Work := Work) key) := by
  rintro ⟨a, x, s, w⟩
  have he : (fun i j => Bool.xor (Bool.xor (s i j) (key (a i) j)) (key (a i) j)) = s := by
    funext i j
    cases s i j <;> cases key (a i) j <;> rfl
  unfold lookupLoad
  rw [he]

private theorem scratch_flip_involutive (f : Transcript q → Bool) :
    Function.Involutive (lookupFlip (k := k) (Addr := Addr) (Work := Work) f) := by
  rintro ⟨a, x, s, w⟩
  have he : (fun i => Bool.xor (Bool.xor (x i) (f (s i))) (f (s i))) = x := by
    funext i
    cases x i <;> cases f (s i) <;> rfl
  unfold lookupFlip
  rw [he]

private def lookupPerm (key : Addr → Transcript q) (f : Transcript q → Bool) :
    Equiv.Perm (LookupBasis Addr Work k q) :=
  let L := (load_involutive key).toPerm (lookupLoad key)
  let O := (scratch_flip_involutive f).toPerm (lookupFlip f)
  L.trans (O.trans L)

private theorem lookup_scratch_preserved (key : Addr → Transcript q) (f : Transcript q → Bool)
    (b : LookupBasis Addr Work k q) :
    ((lookupPerm key f).symm b).2.2.1 = b.2.2.1 := by
  change (lookupLoad key (lookupFlip f (lookupLoad key b))).2.2.1 = b.2.2.1
  funext i j
  change Bool.xor (Bool.xor (b.2.2.1 i j) (key (b.1 i) j)) (key (b.1 i) j) = b.2.2.1 i j
  cases b.2.2.1 i j <;> cases key (b.1 i) j <;> rfl

private theorem lookup_input (key : Addr → Transcript q) (f : Transcript q → Bool)
    (b : BatchBasis Addr Work k) :
    (lookupPerm key f).symm (lookupInput b) = lookupInput (batchFlip (f ∘ key) b) := by
  have hs := lookup_scratch_preserved key f (lookupInput (q := q) b)
  have hv : (fun i j => Bool.xor (zeroTranscript q j) (key (b.1 i) j)) = fun i => key (b.1 i) := by
    funext i j
    simp [zeroTranscript]
  rcases b with ⟨a, x, w⟩
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hs rfl))
  change (fun i => Bool.xor (x i) (f (fun j => Bool.xor (zeroTranscript q j) (key (a i) j)))) = _
  funext i
  rw [congrFun hv i]
  rfl

private theorem scratch_lookup_state (key : Addr → Transcript q) (f : Transcript q → Bool)
    (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) :
    basisPermutation (lookupPerm key f) (withScratch x) =
      withScratch (basisPermutation (batchPermutation (f ∘ key)) x) := by
  classical
  ext b
  change withScratch x ((lookupPerm key f).symm b) =
    withScratch (basisPermutation (batchPermutation (f ∘ key)) x) b
  by_cases h : b.2.2.1 = (fun _ => zeroTranscript q)
  · have he : lookupInput (discardScratch b) = b := by
      rcases b with ⟨a, y, s, w⟩
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext h.symm rfl))
    conv_lhs => rw [← he, lookup_input]
    simp [withScratch, lookupInput, discardScratch, h]
    rfl
  · have hh : ¬ ((lookupPerm key f).symm b).2.2.1 = (fun _ => zeroTranscript q) := by
      rw [lookup_scratch_preserved]
      exact h
    unfold withScratch
    simp [h, hh]

theorem withScratch_isometry [Fintype (BatchBasis Addr Work k)] [Fintype (LookupBasis Addr Work k q)] :
    Isometry (withScratch (Addr := Addr) (Work := Work) (k := k) (q := q)) := by
  classical
  apply Isometry.of_dist_eq
  intro x y
  simp only [EuclideanSpace.dist_eq]
  congr 1
  let P (b : LookupBasis Addr Work k q) := b.2.2.1 = fun _ => zeroTranscript q
  let S := @Finset.filter _ P (fun _ => Classical.propDecidable _) Finset.univ
  let mass (b : LookupBasis Addr Work k q) := dist (x (discardScratch b)) (y (discardScratch b)) ^ 2
  have hset : S = Finset.univ.image lookupInput := by
    ext b
    have he : (∃ a, lookupInput a = b) ↔ P b := by
      constructor
      · rintro ⟨a, rfl⟩
        rfl
      · intro hb
        rcases b with ⟨a, z, s, w⟩
        exact ⟨(a, z, w), Prod.ext rfl (Prod.ext rfl (Prod.ext hb.symm rfl))⟩
    simpa [S] using he.symm
  calc
    _ = ∑ b ∈ S, mass b := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : P b <;> simp [withScratch, P, mass, hb]
    _ = ∑ b, mass (lookupInput b) := by
      rw [hset, Finset.sum_image]
      intro i _ j _ h
      exact congrArg discardScratch h
    _ = _ := rfl

/-- Loading an input-independent address encoding, querying the scratch
register, and unloading it agrees with a direct query on the original labels. -/
theorem coherent_address_lookup (key : Addr → Transcript q) :
    ∃ L : Equiv.Perm (LookupBasis Addr Work k q), (∀ b, L b = lookupLoad key b) ∧
      (∀ b, L (L b) = b) ∧
      ∀ f : Transcript q → Bool, ∃ O : Equiv.Perm (LookupBasis Addr Work k q),
        (∀ b, O b = lookupFlip f b) ∧
        ∀ x : EuclideanSpace ℂ (BatchBasis Addr Work k),
          basisPermutation (L.trans (O.trans L)) (withScratch x) =
            withScratch (basisPermutation (batchPermutation (f ∘ key)) x) :=
  ⟨(load_involutive key).toPerm (lookupLoad key), fun _ => rfl, load_involutive key,
    fun f => ⟨(scratch_flip_involutive f).toPerm (lookupFlip f), fun _ => rfl, scratch_lookup_state key f⟩⟩

end NPOracle
