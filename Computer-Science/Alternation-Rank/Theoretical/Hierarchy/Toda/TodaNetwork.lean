import Theoretical.Hierarchy.Toda.TodaNetworkModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.TodaExistential.Network

open UnboundedFormula AdaptiveParityFlatten

variable {α β γ : Type} {q w : Nat}

theorem direct_computes (p : UnboundedFormula α) (x : α → Bool) :
    (direct p).Computes x (p.eval x) := by
  refine ⟨Empty.elim, fun u => iff_of_true rfl (Subsingleton.elim _ _), ?_⟩
  rw [direct, rename_inputs_eval]
  rfl

theorem place_eval (f : β → γ) (p : UnboundedFormula (α ⊕ β)) (x : α → Bool) (u : γ → Bool) :
    (place f p).eval (Sum.elim x u) = p.eval (Sum.elim x (u ∘ f)) := by
  rw [place, rename_inputs_eval]
  congr 1
  funext i
  cases i <;> rfl

theorem conjunction_computes {A : Network α β} {B : Network α γ} {x : α → Bool} {a b : Bool}
    (ha : A.Computes x a) (hb : B.Computes x b) :
    (conjunction A B).Computes x (a && b) := by
  obtain ⟨s, hs, es⟩ := ha
  obtain ⟨t, ht, et⟩ := hb
  refine ⟨Sum.elim s t, fun u => ?_, ?_⟩
  · simp only [conjunction, eval_both, Bool.and_eq_true, place_eval, hs, ht]
    constructor
    · rintro ⟨h, k⟩
      funext i
      cases i with
      | inl j => exact congrFun h j
      | inr j => exact congrFun k j
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · simp only [conjunction, eval_both, place_eval]
    exact congrArg₂ Bool.and es et

private theorem select_eval (wire : Wires α (StaticParity.arity q w)) (i : Fin q) (C : Network α β)
    (x : α → Bool) (u : StaticAux q β γ → Bool) (f : Transcript w → Bool)
    (hc : C.output.eval (Sum.elim x (u ∘ slot i)) = f (x ∘ block wire i)) :
    (selectBlock wire i C).eval (Sum.elim x u) = true ↔
      blockCheck f (x (answers wire i)) (x (control wire i), x ∘ block wire i) = true := by
  simp only [selectBlock, eval_select, eval_input, Sum.elim_inl, place_eval, hc, blockCheck]
  cases x (control wire i) <;>
    simp [eval_all, List.all_eq_true, Function.comp_def]

theorem static_computes (wire : Wires α (StaticParity.arity q w))
    (verify : Fin q → Wires α w → Network α β)
    (readout : Wires α q → Network α γ) (x : α → Bool)
    (f : Fin q → Transcript w → Bool) (g : Transcript q → Bool)
    (hf : ∀ i v, (verify i v).Computes x (f i (x ∘ v)))
    (hg : ∀ v, (readout v).Computes x (g (x ∘ v))) :
    (staticRead wire verify readout).Computes x (StaticParity.verifier f g (x ∘ wire)) := by
  choose s hs es using fun i => hf i (block wire i)
  obtain ⟨t, ht, et⟩ := hg (answers wire)
  let trace : StaticAux q β γ → Bool := Sum.elim (fun p => s p.1 p.2) t
  refine ⟨trace, fun u => ?_, ?_⟩
  · simp only [staticRead, eval_both, Bool.and_eq_true, eval_all, place_eval, ht, hs]
    constructor
    · rintro ⟨h, k⟩
      funext i
      rcases i with ⟨i, j⟩ | j
      · exact congrFun (k i) j
      · exact congrFun h j
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [staticRead, eval_both, Bool.and_eq_true, eval_all, place_eval,
      StaticParity.verifier, checkBits, List.all_eq_true, List.forall_mem_ofFn_iff, id_eq]
    refine and_congr (Iff.of_eq (congrArg (· = true) et)) (forall_congr' fun i => ?_)
    exact select_eval wire i _ x trace (f i) (es i)

theorem direct_fits (p : UnboundedFormula α) {b : Nat} (h : p.size ≤ b) :
    (direct p).Fits (1 + b) := by
  simp only [Fits, direct, size_literal, rename_inputs_size]
  omega

theorem conjunction_fits {A : Network α β} {B : Network α γ} {a b : Nat}
    (ha : A.Fits a) (hb : B.Fits b) : (conjunction A B).Fits (1 + (a + b)) := by
  simp only [Fits, conjunction, size_both, place, rename_inputs_size]
  exact ⟨Nat.add_le_add_left (Nat.add_le_add ha.1 hb.1) _, Nat.add_le_add_left (Nat.add_le_add ha.2 hb.2) _⟩

theorem static_fits (wire : Wires α (StaticParity.arity q w))
    (verify : Fin q → Wires α w → Network α β)
    (readout : Wires α q → Network α γ) {a b : Nat}
    (hf : ∀ i v, (verify i v).Fits a) (hg : ∀ v, (readout v).Fits b) :
    (staticRead wire verify readout).Fits (1 + (b + (1 + q * (10 + a + 2 * w)))) := by
  have pin (i : Fin q) :
      (UnboundedFormula.all (fun j => .neg (.input (.inl (block wire i j) : α ⊕ StaticAux q β γ)))).size ≤
        1 + w * 2 := size_all_le _ 2 fun _ => le_rfl
  simp only [Fits, staticRead, size_both, place, rename_inputs_size]
  constructor
  · refine Nat.add_le_add_left (Nat.add_le_add (hg _).1 (size_all_le _ _ fun i => ?_)) _
    rw [rename_inputs_size]
    have := (hf i (block wire i)).1
    omega
  · refine Nat.add_le_add_left (Nat.add_le_add (hg _).2 (size_all_le _ _ fun i => ?_)) _
    simp only [selectBlock, size_select, size_both, size_neg, size_input, place, rename_inputs_size]
    have := (hf i (block wire i)).2
    have := pin i
    omega

end NPOracle.TodaExistential.Network
