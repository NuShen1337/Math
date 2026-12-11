import Theoretical.Hierarchy.Toda.TodaPortCompose
import Theoretical.Hierarchy.Toda.TodaHierarchy

namespace NPOracle.TodaExistential.Timed

open Quantifiers Polynomial BitOracleTime

private theorem valuation_surj (q : Quantifiers) (f : Inputs q → Bool) :
    ∃ a, valuation q a = f := by
  induction q with
  | done => exact ⟨(),funext fun i => Empty.elim i⟩
  | existsBits n rest ih | forallBits n rest ih =>
    obtain ⟨a,ha⟩ := ih (fun j => f (.inr j))
    refine ⟨(fun i => f (.inl i),a),?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact congrFun ha j

theorem flat_surjective (q : Quantifiers) : Function.Surjective (Word.flat q) := by
  intro x
  obtain ⟨a,e⟩ := valuation_surj q (x ∘ (Word.order q).index)
  exact ⟨a, by funext i; simp [Word.flat,e]⟩

theorem flat_layer (n : Nat) (q : Quantifiers) (a : Transcript n) (b : Assignments q) :
    List.ofFn (Word.flat (.existsBits n q) (a,b)) = List.ofFn a ++ List.ofFn (Word.flat q b) := by
  let x : Transcript (n + (Word.order q).width) := Word.flat (.existsBits n q) (a,b)
  change List.ofFn x = _
  rw [List.ofFn_add]
  have left (i : Fin n) : x (i.castAdd (Word.order q).width) = a i := by
    change valuation (.existsBits n q) (a,b) ((Word.order (.existsBits n q)).index.symm
      ((Word.order (.existsBits n q)).index (.inl i))) = _
    erw [Equiv.symm_apply_apply]
    rfl
  have right (i : Fin (Word.order q).width) : x (i.natAdd n) = Word.flat q b i := by
    obtain ⟨j,rfl⟩ := (Word.order q).index.surjective i
    change valuation (.existsBits n q) (a,b) ((Word.order (.existsBits n q)).index.symm
      ((Word.order (.existsBits n q)).index (.inr j))) = _
    erw [Equiv.symm_apply_apply]
    simp only [Word.flat,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  exact congrArg₂ List.append (congrArg List.ofFn (funext left)) (congrArg List.ofFn (funext right))

theorem flat_layer_all (n : Nat) (q : Quantifiers) (a : Transcript n) (b : Assignments q) :
    List.ofFn (Word.flat (.forallBits n q) (a,b)) = List.ofFn a ++ List.ofFn (Word.flat q b) :=
  flat_layer n q a b

private def triple (p q r : Polynomial Nat) : Bool → Blocks
  | true => .existsBits p (.forallBits q (.existsBits r .done))
  | false => .forallBits p (.existsBits q (.forallBits r .done))

private theorem classical_true (P : Prop) : @decide P (Classical.propDecidable _) = true ↔ P :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem flat_done (x : Assignments .done) : List.ofFn (Word.flat .done x) = [] := by
  exact List.ofFn_zero

private theorem triple_truth (p q r : Polynomial Nat) (e : Bool) (n : Nat)
    (f : Assignments ((triple p q r e).instantiate n) → Bool)
    (P : List Bool → List Bool → List Bool → Prop)
    (h : ∀ a : Transcript (p.eval n), ∀ b : Transcript (q.eval n), ∀ c : Transcript (r.eval n),
      ∀ x : Assignments ((triple p q r e).instantiate n),
        List.ofFn (Word.flat _ x) = List.ofFn a ++ (List.ofFn b ++ List.ofFn c) →
        (f x = true ↔ P (List.ofFn a) (List.ofFn b) (List.ofFn c))) :
    trueFor _ f = true ↔ ThreeBlockTime.Prefix e (p.eval n) (q.eval n) (r.eval n) P := by
  cases e <;> simp only [triple,Blocks.instantiate,trueFor,ThreeBlockTime.Prefix,
    Bool.false_eq_true,↓reduceIte]
  · refine (classical_true _).trans (forall_congr' fun a => (classical_true _).trans
      (exists_congr fun b => (classical_true _).trans (forall_congr' fun c => ?_)))
    apply h a b c
    unfold triple
    dsimp only [Blocks.instantiate]
    erw [flat_layer_all,flat_layer,flat_layer_all,flat_done]
    simp only [List.append_nil]
  · refine (classical_true _).trans (exists_congr fun a => (classical_true _).trans
      (forall_congr' fun b => (classical_true _).trans (exists_congr fun c => ?_)))
    apply h a b c
    unfold triple
    dsimp only [Blocks.instantiate]
    erw [flat_layer,flat_layer_all,flat_layer,flat_done]
    simp only [List.append_nil]

private theorem triple_data (p q r : Polynomial Nat) (e : Bool) (n : Nat)
    (x : Transcript (Word.order ((triple p q r e).instantiate n)).width) :
    ∃ (a : Transcript (p.eval n)) (b : Transcript (q.eval n)) (c : Transcript (r.eval n)),
      List.ofFn x = List.ofFn a ++ (List.ofFn b ++ List.ofFn c) := by
  obtain ⟨y,rfl⟩ := flat_surjective _ x
  cases e <;> change (Transcript (p.eval n) × Transcript (q.eval n) × Transcript (r.eval n) × Unit) at y <;>
    obtain ⟨a,b,c,z⟩ := y <;> refine ⟨a,b,c,?_⟩ <;> dsimp only [triple,Blocks.instantiate]
  · erw [flat_layer_all,flat_layer,flat_layer_all,flat_done,List.append_nil]
  · erw [flat_layer,flat_layer_all,flat_layer,flat_done,List.append_nil]

theorem three_in_ph {L : List Bool → Prop} {e : Bool}
    (h : ThreeBlockTime.Defines e (characteristic L)) : InPH L := by
  obtain ⟨V,clock,p,q,r,accept,hV⟩ := h
  obtain ⟨W,time,run⟩ := Ports.compile V accept p q r clock
  let D : Description := ⟨triple p q r e,W,time⟩
  refine ⟨D,?_,?_⟩
  · intro w x
    obtain ⟨a,b,c,hx⟩ := triple_data p q r e w.length x
    obtain ⟨bit,hbit⟩ := (hV w).1 a b c
    exact ⟨_,run w _ _ _ bit x List.length_ofFn List.length_ofFn List.length_ofFn hx hbit⟩
  · intro w
    apply Bool.eq_iff_iff.mpr
    refine Iff.trans (triple_truth p q r e w.length (D.accepts w)
      (fun a b c => V.runs clock w a b c accept) ?_) (hV w).2.symm
    intro a b c y hy
    let x := Word.flat (D.prefixAt w) y
    have valid (bit : Bool) (hb : V.runs clock w (List.ofFn a) (List.ofFn b) (List.ofFn c) bit) :
        W.Runs (time.eval w.length) (fixedInput w) x (bit == accept) :=
      run w _ _ _ bit x List.length_ofFn List.length_ofFn List.length_ofFn hy hb
    unfold Description.accepts
    rw [classical_true]
    constructor
    · intro success
      obtain ⟨bit,hb⟩ := (hV w).1 a b c
      have eq := (W.circuit_eval _ _ _ _ (valid bit hb)).symm.trans
        (W.circuit_eval (fixedInput w) x (time.eval w.length) true success)
      exact (beq_iff_eq.mp eq) ▸ hb
    · intro hb
      simpa only [BEq.rfl] using valid accept hb

end NPOracle.TodaExistential.Timed
