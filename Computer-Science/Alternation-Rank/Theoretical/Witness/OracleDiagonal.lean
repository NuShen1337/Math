import Theoretical.Witness.OracleDiagonalModel
import Mathlib.Data.Nat.Pairing

namespace NPOracle

namespace OracleDiagonal

private theorem layer_tag (q : Nat) (ys : Word) :
    layer (List.replicate q true ++ false :: ys) = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, layer, ih]

theorem layer_address (q : Nat) (label : Transcript q) (mark : Transcript (4 * q)) :
    layer (address q label mark) = q := layer_tag q _

theorem address_length (q : Nat) (label : Transcript q) (mark : Transcript (4 * q)) :
    (address q label mark).length = 6 * q + 1 := by
  simp [address, List.length_ofFn]
  omega

theorem address_injective (q : Nat) {x y : Transcript q} {u v : Transcript (4 * q)}
    (h : address q x u = address q y v) : x = y ∧ u = v := by
  have he : List.ofFn x ++ List.ofFn u = List.ofFn y ++ List.ofFn v := by
    exact List.cons.inj (List.append_cancel_left h) |>.2
  have hxy := congrArg (List.take q) he
  have huv := congrArg (List.drop q) he
  have ht (x : Transcript q) (u : Transcript (4 * q)) :
      (List.ofFn x ++ List.ofFn u).take q = List.ofFn x := by
    exact List.take_left' (List.length_ofFn (f := x))
  have hd (x : Transcript q) (u : Transcript (4 * q)) :
      (List.ofFn x ++ List.ofFn u).drop q = List.ofFn u := by
    exact List.drop_left' (List.length_ofFn (f := x))
  rw [ht, ht] at hxy
  rw [hd, hd] at huv
  exact ⟨List.ofFn_injective hxy, List.ofFn_injective huv⟩

private theorem layer_le_length (w : Word) : layer w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b bs ih => cases b <;> simp [layer, ih]

theorem install_preserves_prefix {q floor : Nat} (h : floor < q) (bg payload : Oracle) :
    AgreesThrough floor bg (install q bg payload) := by
  intro w hw
  have hn : layer w ≠ q := Nat.ne_of_lt ((layer_le_length w).trans_lt (hw.trans_lt h))
  simp [install, hn]

theorem install_address (q : Nat) (bg payload : Oracle)
    (label : Transcript q) (mark : Transcript (4 * q)) :
    install q bg payload (address q label mark) = payload (address q label mark) := by
  simp [install, layer_address]

theorem install_other_layer {q r : Nat} (h : r ≠ q) (bg payload : Oracle)
    (label : Transcript r) (mark : Transcript (4 * r)) :
    install q bg payload (address r label mark) = bg (address r label mark) := by
  simp [install, layer_address, h]

/-- Agreement along the actual path is enough, even when addresses depend
on earlier answers. -/
theorem run_tree_on_agreement {Output : Type} (program : OracleDecision Word Output)
    (left right : Oracle) (h : ∀ w ∈ program.trace left, left w = right w) :
    program.eval left = program.eval right := by
  induction program with
  | result _ => rfl
  | ask w next ih =>
    have hsame := h w List.mem_cons_self
    change (next (left w)).eval left = (next (right w)).eval right
    rw [← hsame]
    apply ih (left w)
    exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem run_tree_local {Output : Type} (bound : Nat) (program : OracleDecision Word Output)
    (h : ∀ (O : Oracle) w, w ∈ program.trace O → w.length ≤ bound) :
    LengthLocal bound (fun O => program.eval O) :=
  fun left right he => run_tree_on_agreement program left right (fun w hw => he w (h left w hw))

private structure Prefix where
  bound : Nat
  oracle : Oracle

private noncomputable def chooseInput {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) (m : Nat) (old : Prefix) : Nat :=
  Classical.choose (bad m old.bound old.oracle)

private noncomputable def choosePatch {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) (m : Nat) (old : Prefix) : Oracle :=
  Classical.choose (Classical.choose_spec (bad m old.bound old.oracle)).2

private theorem chosen_spec {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) (m : Nat) (old : Prefix) :
    old.bound < chooseInput bad m old ∧ AgreesThrough old.bound old.oracle (choosePatch bad m old) ∧
      family.score m (chooseInput bad m old) (choosePatch bad m old) < target :=
  ⟨(Classical.choose_spec (bad m old.bound old.oracle)).1,
    Classical.choose_spec (Classical.choose_spec (bad m old.bound old.oracle)).2⟩

private noncomputable def stages {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) : Nat → Prefix
  | 0 => ⟨0, fun _ => false⟩
  | t + 1 =>
    let old := stages bad t
    let m := (Nat.unpair t).1
    let q := chooseInput bad m old
    ⟨max q (family.clock m q), choosePatch bad m old⟩

theorem length_local_diagonal {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target := by
  let frozen := stages bad
  have hgrow (t : Nat) : (frozen t).bound < (frozen (t + 1)).bound :=
    (chosen_spec bad (Nat.unpair t).1 (frozen t)).1.trans_le (le_max_left _ _)
  have hchain (s t : Nat) (hst : s ≤ t) :
      (frozen s).bound ≤ (frozen t).bound ∧
        AgreesThrough (frozen s).bound (frozen s).oracle (frozen t).oracle := by
    induction t, hst using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ t _ ih =>
      refine ⟨ih.1.trans (hgrow t).le, fun w hw => (ih.2 w hw).trans ?_⟩
      exact (chosen_spec bad (Nat.unpair t).1 (frozen t)).2.1 w (hw.trans ih.1)
  have hlarge (t : Nat) : t ≤ (frozen t).bound := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => exact Nat.succ_le_of_lt (ih.trans_lt (hgrow t))
  let O : Oracle := fun w => (frozen w.length).oracle w
  have hO (s : Nat) : AgreesThrough (frozen s).bound (frozen s).oracle O := by
    intro w hw
    by_cases hs : s ≤ w.length
    · exact (hchain s w.length hs).2 w hw
    · exact ((hchain w.length s (Nat.le_of_lt (Nat.lt_of_not_ge hs))).2 w (hlarge w.length)).symm
  refine ⟨O, ?_⟩
  intro m floor
  let t := Nat.pair m floor
  have hm : (Nat.unpair t).1 = m := by simp [t]
  let q := chooseInput bad m (frozen t)
  have hspec := chosen_spec bad m (frozen t)
  have hf : floor ≤ t := Nat.right_le_pair m floor
  refine ⟨q, hf.trans ((hlarge t).trans hspec.1.le), ?_⟩
  have hc : family.clock m q ≤ (frozen (t + 1)).bound := by
    change family.clock m q ≤ max (chooseInput bad (Nat.unpair t).1 (frozen t)) _
    simp only [hm]
    exact le_max_right _ _
  have he := family.local_score m q (frozen (t + 1)).oracle O (fun w hw => hO _ w (hw.trans hc))
  rw [← he]
  change family.score m q (choosePatch bad (Nat.unpair t).1 (frozen t)) < target
  simpa only [hm] using hspec.2.2

end OracleDiagonal

end NPOracle
