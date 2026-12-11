import Theoretical.Quantum.QuantumCompileGatesModel
import Theoretical.Quantum.QuantumGateCircuit
import Paper.CompleteNegative
import Theoretical.Witness.UniformQuantumCircuitModel
import Theoretical.Quantum.Measurement

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCircuit

open OracleDiagonal.QuantumOracleCircuit (Layout)
open OracleDiagonal.UniformQuantumCircuit (readOrder)

section BasicEval

variable {G : Type} {lib : Library G} {n : Nat}

@[simp] theorem eval_nil (x : State n) : eval ([] : List (Call lib n)) x = x := rfl

@[simp] theorem eval_cons (c : Call lib n) (gs : List (Call lib n)) (x : State n) :
    eval (c :: gs) x = eval gs (c.eval x) := rfl

@[simp] theorem eval_append (gs₁ gs₂ : List (Call lib n)) (x : State n) :
    eval (gs₁ ++ gs₂) x = eval gs₂ (eval gs₁ x) :=
  List.foldl_append

theorem Call.eval_add (c : Call lib n) (x y : State n) :
    c.eval (x + y) = c.eval x + c.eval y := by
  apply PiLp.ext; intro b
  have hs : slice (basisRelabel c.coordinates (x + y)) (c.coordinates b).2 =
      slice (basisRelabel c.coordinates x) (c.coordinates b).2 +
        slice (basisRelabel c.coordinates y) (c.coordinates b).2 := rfl
  change lib.action c.gate (slice (basisRelabel c.coordinates (x + y)) (c.coordinates b).2)
      (c.coordinates b).1 =
    lib.action c.gate (slice (basisRelabel c.coordinates x) (c.coordinates b).2)
      (c.coordinates b).1 +
    lib.action c.gate (slice (basisRelabel c.coordinates y) (c.coordinates b).2)
      (c.coordinates b).1
  rw [hs, map_add]; rfl

theorem Call.eval_smul (c : Call lib n) (a : ℂ) (x : State n) :
    c.eval (a • x) = a • c.eval x := by
  apply PiLp.ext; intro b
  have hs : slice (basisRelabel c.coordinates (a • x)) (c.coordinates b).2 =
      a • slice (basisRelabel c.coordinates x) (c.coordinates b).2 := rfl
  change lib.action c.gate (slice (basisRelabel c.coordinates (a • x)) (c.coordinates b).2)
      (c.coordinates b).1 =
    a * lib.action c.gate (slice (basisRelabel c.coordinates x) (c.coordinates b).2)
      (c.coordinates b).1
  rw [hs, map_smul]; rfl

/-- Package a gate call as a complex-linear isometry on `State n`. -/
noncomputable def Call.linearIsometry (c : Call lib n) : State n →ₗᵢ[ℂ] State n where
  toFun := c.eval
  map_add' := c.eval_add
  map_smul' := c.eval_smul
  norm_map' x := by simpa [c.eval_zero, dist_zero_right] using c.eval_isometry.dist_eq x 0

/-- Package a gate list as a complex-linear isometry on `State n`. -/
noncomputable def evalLinearIsometry (gs : List (Call lib n)) : State n →ₗᵢ[ℂ] State n where
  toFun := eval gs
  map_add' x y := by
    induction gs generalizing x y with
    | nil => rfl
    | cons c rest ih => simp only [eval_cons, c.eval_add, ih]
  map_smul' a x := by
    induction gs generalizing x with
    | nil => rfl
    | cons c rest ih => simp only [eval_cons, c.eval_smul, ih]
  norm_map' x := by simpa [eval_zero, dist_zero_right] using (eval_isometry gs).dist_eq x 0

theorem eval_norm (gs : List (Call lib n)) (x : State n) : ‖eval gs x‖ = ‖x‖ :=
  (evalLinearIsometry gs).norm_map x

@[simp] theorem Call.eval_liftLeft {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    (c : Call lib₁ n) (x : State n) :
    (liftLeftCall (lib₂ := lib₂) c).eval x = c.eval x := rfl

@[simp] theorem Call.eval_liftRight {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    (c : Call lib₂ n) (x : State n) :
    (liftRightCall (lib₁ := lib₁) c).eval x = c.eval x := rfl

@[simp] theorem eval_liftLeft {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    (gs : List (Call lib₁ n)) (x : State n) :
    eval (gs.map (liftLeftCall (lib₂ := lib₂))) x = eval gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

@[simp] theorem eval_liftRight {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    (gs : List (Call lib₂ n)) (x : State n) :
    eval (gs.map (liftRightCall (lib₁ := lib₁))) x = eval gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

end BasicEval

section WireLayoutHelpers

variable {n k : Nat}

theorem wireLayout_fst (fits : k ≤ n) (p : Equiv.Perm (Fin n)) (b : Bits n) (i : Fin k) :
    (wireLayout fits p b).1 i = b (p ⟨i.val, lt_of_lt_of_le i.isLt fits⟩) := rfl

theorem wireLayout_snd (fits : k ≤ n) (p : Equiv.Perm (Fin n)) (b : Bits n) (j : Fin (n - k)) :
    (wireLayout fits p b).2 j = b (p ⟨k + j.val, by omega⟩) := rfl

theorem wireLayout_symm_of_lt (fits : k ≤ n) (p : Equiv.Perm (Fin n))
    (u : Bits k) (w : Bits (n - k)) (i : Fin k) :
    (wireLayout fits p).symm (u, w) (p ⟨i.val, lt_of_lt_of_le i.isLt fits⟩) = u i := by
  have h := wireLayout_fst fits p ((wireLayout fits p).symm (u, w)) i
  simpa using h.symm

theorem wireLayout_symm_of_ge (fits : k ≤ n) (p : Equiv.Perm (Fin n))
    (u : Bits k) (w : Bits (n - k)) (j : Fin (n - k)) :
    (wireLayout fits p).symm (u, w) (p ⟨k + j.val, by omega⟩) = w j := by
  have h := wireLayout_snd fits p ((wireLayout fits p).symm (u, w)) j
  simpa using h.symm

theorem wireLayout_symm_update_single {m : Nat} (fits : 1 ≤ m) (p : Equiv.Perm (Fin m))
    (u : Bits 1) (w : Bits (m - 1)) :
    (wireLayout fits p).symm (u, w) =
      Function.update ((wireLayout fits p).symm (fun _ => false, w))
        (p ⟨0, fits⟩) (u 0) := by
  funext i
  obtain ⟨r, rfl⟩ := p.surjective i
  by_cases hr : r.val = 0
  · have hreq : r = ⟨0, fits⟩ := Fin.ext hr
    subst hreq
    rw [Function.update_self]
    exact wireLayout_symm_of_lt fits p u w 0
  · have hne : p r ≠ p ⟨0, fits⟩ := fun h => hr (congrArg Fin.val (p.injective h))
    let j : Fin (m - 1) := ⟨r.val - 1, by omega⟩
    have hreq : r = ⟨1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hreq, wireLayout_symm_of_ge fits p u w j, Function.update_of_ne (hreq ▸ hne),
      wireLayout_symm_of_ge fits p _ w j]

end WireLayoutHelpers

section Embedding

variable {G : Type} {lib : Library G} {m n : Nat}

@[simp] theorem restrictBits_padBits (h : m ≤ n) (b : Bits m) :
    restrictBits h (padBits (n := n) b) = b := by
  funext i; simp [restrictBits, padBits, i.isLt]

theorem cleanAbove_padBits (b : Bits m) : CleanAbove (m := m) (padBits (n := n) b) := by
  intro i hi; simp [padBits, Nat.not_lt_of_ge hi]

theorem padBits_restrictBits (h : m ≤ n) {b : Bits n} (hb : CleanAbove (m := m) b) :
    padBits (n := n) (restrictBits h b) = b := by
  funext i
  by_cases hi : i.val < m
  · simp [padBits, restrictBits, hi]
  · simp [padBits, hi, hb i (Nat.le_of_not_lt hi)]

@[simp] theorem padState_apply (h : m ≤ n) (ψ : State m) (b : Bits n) :
    padState h ψ b =
      if @decide (CleanAbove (m := m) b) (Classical.propDecidable _) then ψ (restrictBits h b) else 0 :=
  rfl

theorem padState_single (h : m ≤ n) (b : Bits m) :
    padState h (EuclideanSpace.single b 1) = EuclideanSpace.single (padBits (n := n) b) 1 := by
  apply PiLp.ext; intro c
  simp only [padState_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hc : CleanAbove (m := m) c
  · simp only [hc, decide_true, ite_true]
    have hiff : c = padBits (n := n) b ↔ restrictBits h c = b := by
      constructor
      · intro he; subst he; exact restrictBits_padBits h b
      · intro he; rw [← he, padBits_restrictBits h hc]
    by_cases hcb : c = padBits (n := n) b
    · rw [ite_eq_left hcb, ite_eq_left (hiff.mp hcb)]
    · rw [ite_eq_right hcb, ite_eq_right (fun hr => hcb (hiff.mpr hr))]
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (fun (he : c = padBits (n := n) b) => hc (he ▸ cleanAbove_padBits b))]

theorem padState_norm (h : m ≤ n) (ψ : State m) : ‖padState h ψ‖ = ‖ψ‖ := by
  classical
  have hsq : ‖padState h ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun b : Bits n => CleanAbove (m := m) b))]
    · refine Finset.sum_nbij' (fun b : Bits n => restrictBits h b) (fun a : Bits m => padBits a)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, cleanAbove_padBits a⟩)
        (fun b hb => padBits_restrictBits h (Finset.mem_filter.mp hb).2)
        (fun a _ => restrictBits_padBits h a)
        (fun b hb => by simp [padState_apply, (Finset.mem_filter.mp hb).2])
    · intro b _ hb
      have hnc : ¬ CleanAbove (m := m) b := by simpa using hb
      simp [padState_apply, hnc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem eventProbability_padState (h : m ≤ n) (event : Bits m → Prop) (ψ : State m) :
    eventProbability (fun b : Bits n => event (restrictBits h b)) (padState h ψ) =
      eventProbability event ψ := by
  classical
  unfold eventProbability
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun b : Bits n => CleanAbove (m := m) b))]
  · refine Finset.sum_nbij' (fun b : Bits n => restrictBits h b) (fun a : Bits m => padBits a)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, cleanAbove_padBits a⟩)
      (fun b hb => padBits_restrictBits h (Finset.mem_filter.mp hb).2)
      (fun a _ => restrictBits_padBits h a)
      (fun b hb => by simp [padState_apply, (Finset.mem_filter.mp hb).2])
  · intro b _ hb
    have hnc : ¬ CleanAbove (m := m) b := by simpa using hb
    by_cases he : event (restrictBits h b) <;> simp [padState_apply, hnc, he]

theorem eventProbability_padState_read (h : m ≤ n) (out : Option (Fin m)) (goal : Bool) (ψ : State m) :
    eventProbability (fun b : Bits n =>
        ((out.map fun i => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n)).map b).getD false = goal)
      (padState h ψ) =
    eventProbability (fun a : Bits m => (out.map a).getD false = goal) ψ := by
  cases out with
  | none => exact eventProbability_padState h (fun _ => false = goal) ψ
  | some i => exact eventProbability_padState h (fun a => a i = goal) ψ

theorem eventProbability_of_agree {P Q : Bits n → Prop} (ψ : State n)
    (h : ∀ b, ψ b ≠ 0 → (P b ↔ Q b)) :
    eventProbability P ψ = eventProbability Q ψ := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  by_cases hz : ψ b = 0
  · simp [hz]
  · simp [h b hz]

theorem padState_clean_vanish (h : m ≤ n) (ψ : State m) {b : Bits n}
    (hb : ¬ CleanAbove (m := m) b) : padState h ψ b = 0 := by
  simp [padState_apply, hb]

theorem padState_of_clean (h : m ≤ n) (ψ : State m) {b : Bits n}
    (hb : CleanAbove (m := m) b) : padState h ψ b = ψ (restrictBits h b) := by
  simp [padState_apply, hb]

theorem embedPerm_lt (h : m ≤ n) (p : Equiv.Perm (Fin m)) (i : Fin m) :
    embedPerm h p ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
      ⟨(p i).val, lt_of_lt_of_le (p i).isLt h⟩ := by
  simp [embedPerm, i.isLt]

theorem embedPerm_ge (h : m ≤ n) (p : Equiv.Perm (Fin m)) (i : Fin n) (hi : m ≤ i.val) :
    embedPerm h p i = i := by
  simp [embedPerm, Nat.not_lt_of_ge hi]

theorem Call.eval_embed_padState (h : m ≤ n) (c : Call lib m) (ψ : State m) :
    (embedCall h c).eval (padState h ψ) = padState h (c.eval ψ) := by
  apply PiLp.ext; intro b
  let k := lib.arity c.gate
  have fits1 : k ≤ m := c.fits
  have fits2 : k ≤ n := c.fits.trans h
  let p2 := embedPerm h c.order
  have hcoord : ∀ (u : Bits k) (i : Fin n), m ≤ i.val →
      (wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 b).2) i = b i := by
    intro u i hi
    have hge : k ≤ i.val := fits1.trans hi
    let j : Fin (n - k) := ⟨i.val - k, by omega⟩
    have hieq : i = p2 ⟨k + j.val, by omega⟩ := by
      rw [embedPerm_ge h c.order ⟨k + j.val, by omega⟩ (by dsimp [j]; omega)]
      exact Fin.ext (by dsimp [j]; omega)
    conv_lhs => rw [hieq]
    rw [wireLayout_symm_of_ge fits2 p2 u (wireLayout fits2 p2 b).2 j, wireLayout_snd fits2 p2 b j, ← hieq]
  have hlt : ∀ (u : Bits k) (i : Fin m),
      (wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 b).2) ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
        (wireLayout fits1 c.order).symm (u, (wireLayout fits1 c.order (restrictBits h b)).2) i := by
    intro u i
    obtain ⟨r, rfl⟩ := c.order.surjective i
    have hpe : (⟨(c.order r).val, lt_of_lt_of_le (c.order r).isLt h⟩ : Fin n) =
        p2 ⟨r.val, lt_of_lt_of_le r.isLt h⟩ := (embedPerm_lt h c.order r).symm
    rw [hpe]
    by_cases hr : r.val < k
    · let r' : Fin k := ⟨r.val, hr⟩
      have he1 : (⟨r.val, lt_of_lt_of_le r.isLt h⟩ : Fin n) = ⟨r'.val, lt_of_lt_of_le r'.isLt fits2⟩ := rfl
      have he2 : r = ⟨r'.val, lt_of_lt_of_le r'.isLt fits1⟩ := rfl
      rw [he1, wireLayout_symm_of_lt fits2 p2 u _ r']
      conv_rhs => rw [he2]
      rw [wireLayout_symm_of_lt fits1 c.order u _ r']
    · let j₁ : Fin (m - k) := ⟨r.val - k, by omega⟩
      let j₂ : Fin (n - k) := ⟨r.val - k, by omega⟩
      have he1 : (⟨r.val, lt_of_lt_of_le r.isLt h⟩ : Fin n) = ⟨k + j₂.val, by omega⟩ :=
        Fin.ext (by dsimp [j₂]; omega)
      have he2 : r = ⟨k + j₁.val, by omega⟩ := Fin.ext (by dsimp [j₁]; omega)
      rw [he1, wireLayout_symm_of_ge fits2 p2 u _ j₂]
      conv_rhs => rw [he2]
      rw [wireLayout_symm_of_ge fits1 c.order u _ j₁, wireLayout_snd, wireLayout_snd, ← he1, ← he2, ← hpe]
      rfl
  have hfst : (wireLayout fits2 p2 b).1 = (wireLayout fits1 c.order (restrictBits h b)).1 := by
    funext i
    rw [wireLayout_fst, wireLayout_fst]
    exact congrArg b (embedPerm_lt h c.order ⟨i.val, lt_of_lt_of_le i.isLt fits1⟩)
  have hclean_iff : ∀ u : Bits k,
      CleanAbove (m := m) ((wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 b).2)) ↔
        CleanAbove (m := m) b := fun u =>
    ⟨fun hc i hi => (hcoord u i hi).symm.trans (hc i hi),
     fun hc i hi => (hcoord u i hi).trans (hc i hi)⟩
  have heval2 : (embedCall h c).eval (padState h ψ) b =
      lib.action c.gate (slice (basisRelabel (wireLayout fits2 p2) (padState h ψ))
        (wireLayout fits2 p2 b).2) (wireLayout fits2 p2 b).1 := by
    have h2 := Call.eval_coordinate (embedCall h c) (padState h ψ)
      (wireLayout fits2 p2 b).1 (wireLayout fits2 p2 b).2
    change (embedCall h c).eval (padState h ψ) ((wireLayout fits2 p2).symm (wireLayout fits2 p2 b)) = _ at h2
    rwa [Equiv.symm_apply_apply] at h2
  have heval1 : c.eval ψ (restrictBits h b) =
      lib.action c.gate (slice (basisRelabel (wireLayout fits1 c.order) ψ)
        (wireLayout fits1 c.order (restrictBits h b)).2)
        (wireLayout fits1 c.order (restrictBits h b)).1 := by
    have := Call.eval_coordinate c ψ
      (wireLayout fits1 c.order (restrictBits h b)).1 (wireLayout fits1 c.order (restrictBits h b)).2
    simpa [Call.coordinates, k, fits1] using this
  rw [heval2]
  by_cases hb : CleanAbove (m := m) b
  · rw [padState_of_clean h _ hb, heval1, hfst]
    have hslice : slice (basisRelabel (wireLayout fits2 p2) (padState h ψ)) (wireLayout fits2 p2 b).2 =
        slice (basisRelabel (wireLayout fits1 c.order) ψ)
          (wireLayout fits1 c.order (restrictBits h b)).2 := by
      apply PiLp.ext; intro u
      change padState h ψ ((wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 b).2)) =
        ψ ((wireLayout fits1 c.order).symm (u, (wireLayout fits1 c.order (restrictBits h b)).2))
      rw [padState_of_clean h ψ ((hclean_iff u).mpr hb)]
      exact congrArg ψ (funext (hlt u))
    rw [hslice]
  · rw [padState_clean_vanish h _ hb]
    have hslice : slice (basisRelabel (wireLayout fits2 p2) (padState h ψ))
        (wireLayout fits2 p2 b).2 = 0 := by
      apply PiLp.ext; intro u
      change padState h ψ ((wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 b).2)) = 0
      exact padState_clean_vanish h ψ (fun hc => hb ((hclean_iff u).mp hc))
    rw [hslice, map_zero]; rfl

theorem eval_embed_padState (h : m ≤ n) (gs : List (Call lib m)) (ψ : State m) :
    eval (embedGates h gs) (padState h ψ) = padState h (eval gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [embedGates, List.map_cons, eval_cons, Call.eval_embed_padState]
    exact ih _

theorem embedLayout_applyOracle (h : m ≤ n) (l : Layout m) (f : Bits l.addressBits → Bool)
    (ψ : State m) :
    basisRelabel (embedLayout h l).basis.symm
      (basisPermutation (batchPermutation f) (basisRelabel (embedLayout h l).basis (padState h ψ))) =
    padState h (basisRelabel l.basis.symm
      (basisPermutation (batchPermutation f) (basisRelabel l.basis ψ))) := by
  let k := l.width * l.addressBits + l.width
  let inner : Bits k ≃ (Fin l.width → Bits l.addressBits) × (Fin l.width → Bool) :=
    (Fin.appendEquiv (l.width * l.addressBits) l.width).symm.trans
      (Equiv.prodCongr (OracleDiagonal.QuantumOracleCircuit.Lane.splitAddress l.width l.addressBits)
        (Equiv.refl _))
  let step : (Fin l.width → Bits l.addressBits) × (Fin l.width → Bool) →
      (Fin l.width → Bits l.addressBits) × (Fin l.width → Bool) :=
    fun p => (p.1, fun i => Bool.xor (p.2 i) (f (p.1 i)))
  have hinv : Function.Involutive step := by
    rintro ⟨a, r⟩
    change (a, fun i => Bool.xor (Bool.xor (r i) (f (a i))) (f (a i))) = (a, r)
    congr 1; funext i; cases r i <;> cases f (a i) <;> rfl
  let gPerm : Equiv.Perm (Bits k) := (inner.trans (hinv.toPerm step)).trans inner.symm
  let singleLib : Library Unit := ⟨fun _ => k, fun _ => permIsometry gPerm⟩
  have hcall : ∀ {w : Nat} (ord : Equiv.Perm (Fin w)) (fits : k ≤ w) (x : State w),
      (Call.mk (library := singleLib) () ord fits).eval x =
      let lw : Layout w := ⟨l.width, l.addressBits, fits, ord⟩
      basisRelabel lw.basis.symm (basisPermutation (batchPermutation f) (basisRelabel lw.basis x)) := by
    intro w ord fits x
    apply PiLp.ext; intro b
    change x ((wireLayout fits ord).symm (gPerm.symm (wireLayout fits ord b).1, (wireLayout fits ord b).2)) =
      x ((Layout.basis ⟨l.width, l.addressBits, fits, ord⟩).symm
        (batchFlip f ((Layout.basis ⟨l.width, l.addressBits, fits, ord⟩) b)))
    apply congrArg x
    change _ = (wireLayout fits ord).symm
      (inner.symm (step (inner (wireLayout fits ord b).1)), (wireLayout fits ord b).2)
    congr 2
  exact (hcall (embedPerm h l.order) (l.fits.trans h) (padState h ψ)).symm.trans
    ((Call.eval_embed_padState h (Call.mk (library := singleLib) () l.order l.fits) ψ).trans
      (congrArg (padState h) (hcall l.order l.fits ψ)))

/-- General routing of a `Call lib m` along a permutation `route : Equiv.Perm (Fin n)`. -/
theorem Call.eval_route {m n : Nat} (h : m ≤ n) (c : Call lib m) (route : Equiv.Perm (Fin n))
    (ψ : State n) :
    (Call.mk c.gate ((embedPerm h c.order).trans route) (c.fits.trans h)).eval ψ =
      basisPermutation (wirePermutation route.symm)
        ((embedCall h c).eval (basisPermutation (wirePermutation route) ψ)) := by
  have heq : wireLayout (c.fits.trans h) ((embedPerm h c.order).trans route) =
      (wirePermutation route).trans (wireLayout (c.fits.trans h) (embedPerm h c.order)) := by
    apply Equiv.ext; intro b
    exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  apply PiLp.ext; intro b
  simp only [Call.eval, embedCall, blockAction, basisRelabel_apply, Equiv.symm_symm, heq]
  have hr : (wirePermutation route.symm).symm b = wirePermutation route b := by funext i; simp [wirePermutation]
  have hrel : basisRelabel ((wirePermutation route).trans (wireLayout (c.fits.trans h) (embedPerm h c.order))) ψ =
      basisRelabel (wireLayout (c.fits.trans h) (embedPerm h c.order)) (basisPermutation (wirePermutation route) ψ) := by
    apply PiLp.ext; intro p; rfl
  rw [hrel, Equiv.trans_apply, hr]
  rfl

end Embedding

section PlacePerm

theorem readOrder_append {n : Nat} (xs ys : List (Nat × Nat)) (px py : Equiv.Perm (Fin n))
    (hx : readOrder n xs = some px) (hy : readOrder n ys = some py) :
    readOrder n (xs ++ ys) = some (px.trans py) := by
  induction xs generalizing px with
  | nil => simp [readOrder] at hx; subst hx; simpa using hy
  | cons ab rest ih =>
    simp only [readOrder, List.cons_append] at hx ⊢
    split at hx
    · rename_i hab
      cases hr : readOrder n rest with
      | none => simp [hr] at hx
      | some pr =>
        have hpx : (Equiv.swap ⟨ab.1, hab.1⟩ ⟨ab.2, hab.2⟩).trans pr = px := by
          simpa [hr] using hx
        rw [← hpx, dite_eq_left hab]
        change (readOrder n (rest ++ ys)).bind _ = _
        rw [ih pr hr]
        simp [Equiv.trans_assoc]
    · cases hx

theorem placeAux_spec {n : Nat} : ∀ {k : Nat} (start : Nat) (f : Fin k → Fin n)
    (_hfit : start + k ≤ n), Function.Injective f → (∀ i, start ≤ (f i).val) →
    (placeAux start f).1.length = k ∧
    readOrder n (placeAux start f).1 = some (placeAux start f).2 ∧
    (∀ i : Fin n, i.val < start → (placeAux start f).2 i = i) ∧
    (∀ i : Fin k, (placeAux start f).2 ⟨start + i.val, by have := i.isLt; omega⟩ = f i)
  | 0, _, _, _, _, _ => ⟨rfl, rfl, fun _ _ => rfl, fun i => Fin.elim0 i⟩
  | k + 1, start, f, hfit, hinj, hge => by
    have hs : start < n := by omega
    let t := f 0
    let sw := Equiv.swap ⟨start, hs⟩ t
    let f' : Fin k → Fin n := fun i => sw.symm (f i.succ)
    have hinj' : Function.Injective f' := sw.symm.injective.comp (hinj.comp (Fin.succ_injective k))
    have hge' : ∀ i : Fin k, start + 1 ≤ (f' i).val := by
      intro i
      have hne0 : f i.succ ≠ t := fun h => Fin.succ_ne_zero i (hinj h)
      have hnes : f' i ≠ ⟨start, hs⟩ := by
        intro h
        have hc := congrArg sw h
        rw [Equiv.apply_symm_apply] at hc
        exact hne0 (hc.trans (Equiv.swap_apply_left _ _))
      have hval : start ≤ (f' i).val := by
        change start ≤ (Equiv.swap ⟨start, hs⟩ t (f i.succ)).val
        rw [Equiv.swap_apply_def]
        by_cases h1 : f i.succ = ⟨start, hs⟩
        · rw [ite_eq_left h1]; exact hge 0
        · rw [ite_eq_right h1, ite_eq_right hne0]; exact hge i.succ
      have hvne : (f' i).val ≠ start := fun h => hnes (Fin.ext h)
      omega
    obtain ⟨hlen, hread, hfix, hmap⟩ := placeAux_spec (start + 1) f' (by omega) hinj' hge'
    have hstep : placeAux start f = ((placeAux (start + 1) f').1 ++ [(start, t.val)],
        (placeAux (start + 1) f').2.trans sw) := by
      simp [placeAux, hs, f', sw, t]
    rw [hstep]
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · refine readOrder_append _ [(start, t.val)] _ sw hread ?_
      simp [readOrder, hs, t.isLt, sw, Equiv.trans_refl]
    · intro i hi
      change sw ((placeAux (start + 1) f').2 i) = i
      rw [hfix i (by omega)]
      have h1 : i ≠ ⟨start, hs⟩ := fun h => by
        have := congrArg Fin.val h; change i.val = start at this; omega
      have h2 : i ≠ t := fun h => by
        have := congrArg Fin.val h; have := hge 0; omega
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hzero : (⟨start + (0 : Fin (k + 1)).val, by omega⟩ : Fin n) = ⟨start, hs⟩ := Fin.ext (by simp)
        rw [hzero]
        change sw ((placeAux (start + 1) f').2 ⟨start, hs⟩) = t
        rw [hfix ⟨start, hs⟩ (by dsimp; omega)]
        exact Equiv.swap_apply_left _ _
      · have heq : (⟨start + j.succ.val, by omega⟩ : Fin n) = ⟨start + 1 + j.val, by omega⟩ :=
          Fin.ext (by dsimp [Fin.succ]; omega)
        rw [heq]
        change sw ((placeAux (start + 1) f').2 ⟨start + 1 + j.val, by omega⟩) = f j.succ
        rw [hmap j]
        exact sw.apply_symm_apply _

theorem placePerm_apply {n k : Nat} (f : Fin k → Fin n) (hfit : k ≤ n) (hinj : Function.Injective f)
    (i : Fin k) : placePerm f ⟨i.val, lt_of_lt_of_le i.isLt hfit⟩ = f i := by
  simpa [placePerm] using (placeAux_spec 0 f (by omega) hinj (fun _ => Nat.zero_le _)).2.2.2 i

theorem placeSwaps_length {n k : Nat} (f : Fin k → Fin n) (hfit : k ≤ n) (hinj : Function.Injective f) :
    (placeSwaps f).length = k :=
  (placeAux_spec 0 f (by omega) hinj (fun _ => Nat.zero_le _)).1

theorem readOrder_placeSwaps {n k : Nat} (f : Fin k → Fin n) (hfit : k ≤ n)
    (hinj : Function.Injective f) :
    readOrder n (placeSwaps f) = some (placePerm f) :=
  (placeAux_spec 0 f (by omega) hinj (fun _ => Nat.zero_le _)).2.1

theorem placeListSwapsAux_eq {n : Nat} : ∀ {k : Nat} (start : Nat) (f : Fin k → Fin n),
    placeListSwapsAux n start (List.ofFn fun i => (f i).val) = (placeAux start f).1
  | 0, _, _ => by simp [placeListSwapsAux, placeAux]
  | k + 1, start, f => by
    rw [List.ofFn_succ, placeListSwapsAux, placeAux]
    by_cases hs : start < n
    · simp only [hs, ite_true]
      congr 1
      rw [List.map_ofFn]
      have hfn : ((fun x => if x = start then (f 0).val else if x = (f 0).val then start else x) ∘
          fun i : Fin k => (f i.succ).val) =
          fun i : Fin k => ((Equiv.swap ⟨start, hs⟩ (f 0)).symm (f i.succ)).val := by
        funext i
        rw [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_def]
        by_cases h1 : (f i.succ).val = start
        · have hf1 : f i.succ = ⟨start, hs⟩ := Fin.ext h1; simp [hf1]
        · have hf1 : f i.succ ≠ ⟨start, hs⟩ := fun h => h1 (congrArg Fin.val h)
          rw [ite_eq_right h1, ite_eq_right hf1]
          by_cases h2 : (f i.succ).val = (f 0).val
          · have hf2 : f i.succ = f 0 := Fin.ext h2; simp [hf2]
          · have hf2 : f i.succ ≠ f 0 := fun h => h2 (congrArg Fin.val h)
            rw [ite_eq_right h2, ite_eq_right hf2]
      rw [hfn, placeListSwapsAux_eq]
    · simp [hs]

end PlacePerm

section ElementarySemantics

@[simp] theorem flipBit_self {n : Nat} (t : Fin n) (b : Bits n) :
    flipBit t (flipBit t b) = b := by
  funext i; by_cases h : i = t <;> simp [flipBit, h]

theorem flipBit_involutive {n : Nat} (t : Fin n) : Function.Involutive (flipBit t) :=
  flipBit_self t

private theorem Call.eval_at {G : Type} {lib : Library G} {n : Nat} (c : Call lib n)
    (ψ : State n) (b : Bits n) :
    c.eval ψ b =
      lib.action c.gate (slice (basisRelabel c.coordinates ψ) (c.coordinates b).2)
        (c.coordinates b).1 := by
  have h := Call.eval_coordinate c ψ (c.coordinates b).1 (c.coordinates b).2
  rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h

theorem Call.eval_mkX {n : Nat} (t : Fin n) (ψ : State n) (b : Bits n) :
    (mkX t).eval ψ b = ψ (flipBit t b) := by
  have h := Call.eval_at (mkX t) ψ b
  rw [h]
  let p := (mkX t).order
  have fits : 1 ≤ n := (mkX t).fits
  have hp0 : p ⟨0, fits⟩ = t := Equiv.swap_apply_left _ _
  change ψ ((wireLayout fits p).symm (flipBit 0 (wireLayout fits p b).1, (wireLayout fits p b).2)) =
    ψ (flipBit t b)
  apply congrArg ψ
  rw [wireLayout_symm_update_single fits p (flipBit 0 (wireLayout fits p b).1) (wireLayout fits p b).2, hp0]
  have hbase : Function.update b t false =
      (wireLayout fits p).symm (fun _ => false, (wireLayout fits p b).2) := by
    conv_lhs => rw [← (wireLayout fits p).symm_apply_apply b, ← Prod.mk.eta (p := wireLayout fits p b),
      wireLayout_symm_update_single fits p _ (wireLayout fits p b).2, hp0]
    have h0 : (wireLayout fits p).symm (fun _ => false, (wireLayout fits p b).2) t = false := by
      rw [← hp0]; exact wireLayout_symm_of_lt fits p _ _ 0
    simp [h0]
  have hb0 : (wireLayout fits p b).1 0 = b t := by rw [← hp0]; exact wireLayout_fst fits p b 0
  rw [← hbase]; simp [flipBit, hb0]

theorem Call.eval_mkZ {n : Nat} (t : Fin n) (ψ : State n) (b : Bits n) :
    (mkZ t).eval ψ b = if b t then -(ψ b) else ψ b := by
  rw [Call.eval_at]
  let p := (mkZ t).order
  have fits : 1 ≤ n := (mkZ t).fits
  have hp0 : p ⟨0, fits⟩ = t := Equiv.swap_apply_left _ _
  have hb0 : (wireLayout fits p b).1 0 = b t := by rw [← hp0]; exact wireLayout_fst fits p b 0
  change (if (wireLayout fits p b).1 0 then -(ψ ((wireLayout fits p).symm (wireLayout fits p b)))
          else ψ ((wireLayout fits p).symm (wireLayout fits p b))) = _
  simp [hb0]

theorem Call.eval_mkH {n : Nat} (t : Fin n) (ψ : State n) (b : Bits n) :
    (mkH t).eval ψ b =
      (if b t then ψ (Function.update b t false) - ψ (Function.update b t true)
       else ψ (Function.update b t false) + ψ (Function.update b t true)) / (Real.sqrt 2 : ℂ) := by
  rw [Call.eval_at]
  let p := (mkH t).order
  have fits : 1 ≤ n := (mkH t).fits
  have hp0 : p ⟨0, fits⟩ = t := Equiv.swap_apply_left _ _
  have hb0 : (wireLayout fits p b).1 0 = b t := by rw [← hp0]; exact wireLayout_fst fits p b 0
  have hupd : ∀ v : Bool, (wireLayout fits p).symm (fun _ => v, (wireLayout fits p b).2) =
      Function.update b t v := by
    intro v
    rw [wireLayout_symm_update_single fits p (fun _ => v) (wireLayout fits p b).2, hp0]
    conv_rhs => rw [← (wireLayout fits p).symm_apply_apply b, ← Prod.mk.eta (p := wireLayout fits p b),
      wireLayout_symm_update_single fits p _ (wireLayout fits p b).2, hp0]
    simp
  change (if (wireLayout fits p b).1 0 then
      ψ ((wireLayout fits p).symm (fun _ => false, (wireLayout fits p b).2)) -
      ψ ((wireLayout fits p).symm (fun _ => true, (wireLayout fits p b).2))
    else
      ψ ((wireLayout fits p).symm (fun _ => false, (wireLayout fits p b).2)) +
      ψ ((wireLayout fits p).symm (fun _ => true, (wireLayout fits p b).2))) / (Real.sqrt 2 : ℂ) = _
  rw [hb0, hupd false, hupd true]

private theorem eval_controlled_flip {n k : Nat} (p : Equiv.Perm (Fin n)) (fits : k ≤ n)
    (b : Bits n) (j : Fin k) :
    (wireLayout fits p).symm (flipBit j (wireLayout fits p b).1, (wireLayout fits p b).2) =
      flipBit (p ⟨j.val, lt_of_lt_of_le j.isLt fits⟩) b := by
  funext i
  obtain ⟨r, rfl⟩ := p.surjective i
  by_cases hr : r.val < k
  · let r' : Fin k := ⟨r.val, hr⟩
    have hreq : r = ⟨r'.val, lt_of_lt_of_le r'.isLt fits⟩ := rfl
    rw [hreq, wireLayout_symm_of_lt fits p _ _ r']
    by_cases hj : r' = j
    · subst hj; simp [flipBit, wireLayout_fst fits p b r']
    · have hne : p ⟨r'.val, lt_of_lt_of_le r'.isLt fits⟩ ≠ p ⟨j.val, lt_of_lt_of_le j.isLt fits⟩ :=
        fun h => hj (Fin.ext (by have := congrArg Fin.val (p.injective h); exact this))
      simp [flipBit, hj, hne, wireLayout_fst fits p b r']
  · let s : Fin (n - k) := ⟨r.val - k, by omega⟩
    have hreq : r = ⟨k + s.val, by omega⟩ := Fin.ext (by dsimp [s]; omega)
    have hne : p ⟨k + s.val, by omega⟩ ≠ p ⟨j.val, lt_of_lt_of_le j.isLt fits⟩ := fun h => by
      have hv := congrArg Fin.val (p.injective h)
      have hj := j.isLt
      change k + s.val = j.val at hv
      omega
    rw [hreq, wireLayout_symm_of_ge fits p _ _ s, flipBit, Function.update_of_ne hne,
      wireLayout_snd fits p b s]

/-- Target flip map for `CNOT`. -/
def cnotFlip {n : Nat} (c t : Fin n) (b : Bits n) : Bits n :=
  if b c then flipBit t b else b

/-- Target flip map for `CCNOT`. -/
def ccnotFlip {n : Nat} (c₁ c₂ t : Fin n) (b : Bits n) : Bits n :=
  if b c₁ && b c₂ then flipBit t b else b

theorem Call.eval_mkCNOT {n : Nat} (c t : Fin n) (hct : c ≠ t) (ψ : State n) (b : Bits n) :
    (mkCNOT c t hct).eval ψ b = ψ (cnotFlip c t b) := by
  rw [Call.eval_at]
  let p := (mkCNOT c t hct).order
  have fits : 2 ≤ n := (mkCNOT c t hct).fits
  let f : Fin 2 → Fin n := fun i => if i.val = 0 then c else t
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact (hct hij).elim
    · exact (hct hij.symm).elim
  have hp0 : p ⟨0, by omega⟩ = c := placePerm_apply f fits hinj 0
  have hp1 : p ⟨1, by omega⟩ = t := placePerm_apply f fits hinj 1
  have hb0 : (wireLayout fits p b).1 0 = b c := by rw [← hp0]; exact wireLayout_fst fits p b 0
  change ψ ((wireLayout fits p).symm (if (wireLayout fits p b).1 0 then flipBit 1 (wireLayout fits p b).1
    else (wireLayout fits p b).1, (wireLayout fits p b).2)) = ψ (cnotFlip c t b)
  apply congrArg ψ; rw [hb0, cnotFlip]
  cases b c
  · simp
  · simp only [ite_true]
    simpa [hp1] using eval_controlled_flip p fits b 1

theorem Call.eval_mkCCNOT {n : Nat} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (ψ : State n) (b : Bits n) :
    (mkCCNOT c₁ c₂ t h12 h1t h2t).eval ψ b = ψ (ccnotFlip c₁ c₂ t b) := by
  rw [Call.eval_at]
  let p := (mkCCNOT c₁ c₂ t h12 h1t h2t).order
  have fits : 3 ≤ n := (mkCCNOT c₁ c₂ t h12 h1t h2t).fits
  let f : Fin 3 → Fin n := fun i => if i.val = 0 then c₁ else if i.val = 1 then c₂ else t
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  have hp0 : p ⟨0, by omega⟩ = c₁ := placePerm_apply f fits hinj 0
  have hp1 : p ⟨1, by omega⟩ = c₂ := placePerm_apply f fits hinj 1
  have hp2 : p ⟨2, by omega⟩ = t := placePerm_apply f fits hinj 2
  have hb0 : (wireLayout fits p b).1 0 = b c₁ := by rw [← hp0]; exact wireLayout_fst fits p b 0
  have hb1 : (wireLayout fits p b).1 1 = b c₂ := by rw [← hp1]; exact wireLayout_fst fits p b 1
  change ψ ((wireLayout fits p).symm (if (wireLayout fits p b).1 0 && (wireLayout fits p b).1 1 then
    flipBit 2 (wireLayout fits p b).1 else (wireLayout fits p b).1, (wireLayout fits p b).2)) =
    ψ (ccnotFlip c₁ c₂ t b)
  apply congrArg ψ; rw [hb0, hb1, ccnotFlip]
  cases b c₁ && b c₂
  · simp
  · simp only [ite_true]
    simpa [hp2] using eval_controlled_flip p fits b 2

private theorem involutiveIsometry_involutive {B : Type} [Fintype B] {f : B → B}
    (hf : Function.Involutive f) (ψ : EuclideanSpace ℂ B) :
    involutiveIsometry hf (involutiveIsometry hf ψ) = ψ := by
  apply PiLp.ext; intro b
  exact congrArg ψ (hf b)

/-- Every elementary gate is a Hermitian involution (`g² = I`). -/
theorem elementary_action_involutive (g : ElementaryGate) (ψ : State (elementaryLib.arity g)) :
    elementaryLib.action g (elementaryLib.action g ψ) = ψ := by
  cases g with
  | x => exact involutiveIsometry_involutive _ ψ
  | cnot => exact involutiveIsometry_involutive _ ψ
  | ccnot => exact involutiveIsometry_involutive _ ψ
  | z =>
    apply PiLp.ext; intro b
    dsimp only [elementaryLib] at b ψ ⊢
    change (if b 0 then -(if b 0 then -(ψ b) else ψ b) else if b 0 then -(ψ b) else ψ b) = ψ b
    cases b 0 <;> simp
  | h =>
    have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    apply PiLp.ext; intro b
    dsimp only [elementaryLib] at b ψ ⊢
    change (if b 0 then
        ((ψ (fun _ => false) + ψ (fun _ => true)) / (Real.sqrt 2 : ℂ)) -
        ((ψ (fun _ => false) - ψ (fun _ => true)) / (Real.sqrt 2 : ℂ))
      else
        ((ψ (fun _ => false) + ψ (fun _ => true)) / (Real.sqrt 2 : ℂ)) +
        ((ψ (fun _ => false) - ψ (fun _ => true)) / (Real.sqrt 2 : ℂ))) / (Real.sqrt 2 : ℂ) = ψ b
    cases hb : b 0 with
    | false =>
      have hbeq : b = fun _ => false := funext fun i => by fin_cases i; exact hb
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]; field_simp; rw [hsq]; ring
    | true =>
      have hbeq : b = fun _ => true := funext fun i => by fin_cases i; exact hb
      rw [hbeq]; simp only [ite_true]; field_simp; rw [hsq]; ring

theorem elementary_call_self_inverse {n : Nat} (c : Call elementaryLib n) (ψ : State n) :
    c.eval (c.eval ψ) = ψ := by
  apply PiLp.ext; intro b
  rw [← Equiv.symm_apply_apply c.coordinates b, Call.eval_coordinate]
  have hslice : slice (basisRelabel c.coordinates (c.eval ψ)) (c.coordinates b).2 =
      elementaryLib.action c.gate (slice (basisRelabel c.coordinates ψ) (c.coordinates b).2) := by
    apply PiLp.ext; intro u
    exact Call.eval_coordinate c ψ u (c.coordinates b).2
  rw [hslice, elementary_action_involutive]
  simp [slice]

/-- Reversing any list of elementary gates exactly uncomputes its action. -/
theorem elementary_eval_reverse {n : Nat} (gs : List (Call elementaryLib n)) (ψ : State n) :
    eval gs.reverse (eval gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.reverse_cons, eval_cons, eval_append, eval_nil, ih, elementary_call_self_inverse]

/-- Reversing any elementary gate list lifted into `sumLib lib elementaryLib` uncomputes it. -/
theorem elementary_eval_reverse_right {G : Type} {lib : Library G} {n : Nat}
    (gs : List (Call elementaryLib n)) (ψ : State n) :
    eval (gs.reverse.map (liftRightCall (lib₁ := lib)))
      (eval (gs.map (liftRightCall (lib₁ := lib))) ψ) = ψ := by
  rw [eval_liftRight, eval_liftRight, elementary_eval_reverse]

/-- Rewriting a gate-symbol code to its arity in `elementaryLib` is primitive recursive. -/
theorem elementaryLib_arity_primrec :
    Primrec (fun k : Nat => (Encodable.decode k : Option ElementaryGate).map elementaryLib.arity) := by
  have har : Primrec elementaryLib.arity := by
    refine Primrec.of_eq (f := fun g : ElementaryGate =>
      if (Encodable.encode g : Nat) < 3 then 1 else if Encodable.encode g = 3 then 2 else 3) ?_ ?_
    · exact Primrec.ite (Primrec.nat_lt.comp Primrec.encode (Primrec.const 3))
        (Primrec.const 1)
        (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 3))
          (Primrec.const 2) (Primrec.const 3))
    · intro g; cases g <;> decide
  exact Primrec.option_map Primrec.decode (har.comp Primrec.snd)

end ElementarySemantics

end NPOracle.QuantumQuery.GateCircuit
