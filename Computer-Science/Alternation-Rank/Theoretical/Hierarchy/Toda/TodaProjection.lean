import Theoretical.Hierarchy.Toda.TodaProjectionClock

namespace NPOracle.TodaExistential.Timed

open Quantifiers Polynomial BitOracleTime SATQueryCertificate

namespace Projection

noncomputable def resize (m : Polynomial Nat) : Blocks → Blocks
  | .done => .done
  | .existsBits p t => .existsBits (p.comp m) (resize m t)
  | .forallBits p t => .forallBits (p.comp m) (resize m t)

theorem instantiate (m : Polynomial Nat) (B : Blocks) (n : Nat) :
    (resize m B).instantiate n = B.instantiate (m.eval n) := by
  induction B <;> simp_all only [resize,Blocks.instantiate,eval_comp]

private def add (e : Bool) (p : Polynomial Nat) (t : Blocks) : Blocks :=
  if e then .existsBits p t else .forallBits p t

private def quantified (e : Bool) (p : Polynomial Nat) (L : List Bool → Prop) (w : List Bool) :=
  if e then ∃ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))
  else ∀ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))

private theorem holds (P : Prop) : @decide P (Classical.propDecidable _) = true ↔ P :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem truth (e : Bool) (p : Polynomial Nat) (t : Blocks) (w : List Bool)
    (f : Assignments ((add e p t).instantiate w.length) → Bool) (L : List Bool → Prop)
    (h : ∀ (x : Transcript (p.eval w.length)) (g : Assignments (t.instantiate w.length) → Bool),
      (∀ a, ∃ z, List.ofFn (Word.flat ((add e p t).instantiate w.length) z) =
        List.ofFn x ++ List.ofFn (Word.flat (t.instantiate w.length) a) ∧ g a = f z) →
      (trueFor _ g = true ↔ L (frame w (List.ofFn x)))) :
    trueFor _ f = true ↔ quantified e p L w := by
  cases e <;> simp only [add,quantified,Bool.false_eq_true,↓reduceIte]
  · exact (holds _).trans (forall_congr' fun x =>
      h x _ (fun a => ⟨(x,a),flat_layer_all _ _ x a,rfl⟩))
  · exact (holds _).trans (exists_congr fun x =>
      h x _ (fun a => ⟨(x,a),flat_layer _ _ x a,rfl⟩))

private theorem split_word (e : Bool) (p : Polynomial Nat) (t : Blocks) (n : Nat)
    (z : Transcript (Word.order ((add e p t).instantiate n)).width) :
    ∃ (x : Transcript (p.eval n)) (y : Transcript (Word.order (t.instantiate n)).width),
      List.ofFn z = List.ofFn x ++ List.ofFn y := by
  obtain ⟨a,rfl⟩ := flat_surjective _ z
  cases e <;> change (Transcript (p.eval n) × Assignments (t.instantiate n)) at a <;>
    obtain ⟨x,b⟩ := a <;> refine ⟨x,Word.flat _ b,?_⟩
  · exact flat_layer_all _ _ x b
  · exact flat_layer _ _ x b



private theorem inner {L : List Bool → Prop} (D : Description) (hd : D.Defines L)
    (u : List Bool) (q : Quantifiers) (eq : q = D.prefixAt u)
    (g : Assignments q → Bool)
    (ok : ∀ (a : Assignments q) (b : Bool) (y : Transcript (D.width u)),
      List.ofFn (Word.flat q a) = List.ofFn y →
      D.verifier.Runs (D.clock.eval u.length) (fixedInput u) y b → g a = b) :
    trueFor _ g = true ↔ L u := by
  subst q
  have same : g = D.accepts u := by
    funext a
    obtain ⟨b,hb⟩ := hd.1 u (Word.flat _ a)
    rw [← D.matrix_correct hd.1,ok a b (Word.flat _ a) rfl hb]
    exact (D.verifier.circuit_eval _ _ _ _ hb).symm
  rw [same,hd.2]
  exact holds _

theorem closure (e : Bool) (p : Polynomial Nat) {L : List Bool → Prop} (h : InPH L) :
    InPH (quantified e p L) := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨V,clock,run⟩ := compile D p
  let t := resize (size p) D.blocks
  let E : Description := ⟨add e p t,V,clock⟩
  have eq (w : List Bool) (x : Transcript (p.eval w.length)) :
      t.instantiate w.length = D.prefixAt (frame w (List.ofFn x)) := by
    rw [Description.prefixAt,size_eq]
    exact instantiate _ _ _
  have ht : E.Total := by
    intro w z
    obtain ⟨x,y,hz⟩ := split_word e p t w.length z
    have lift (q : Quantifiers) (hq : q = D.prefixAt (frame w (List.ofFn x)))
        (v : Transcript (Word.order q).width) (hv : List.ofFn z = List.ofFn x ++ List.ofFn v) :
        ∃ b, V.Runs (clock.eval w.length) (fixedInput w) z b := by
      subst q
      obtain ⟨b,hb⟩ := hd.1 _ v
      exact ⟨b,run w x v z b hv hb⟩
    exact lift _ (eq w x) y hz
  refine ⟨E,ht,fun w => Bool.eq_iff_iff.mpr ?_⟩
  refine (truth e p t w (E.accepts w) L ?_).trans (holds _).symm
  intro x g hg
  refine inner D hd _ _ (eq w x) g ?_
  intro a bit y hy ha
  obtain ⟨z,hz,hval⟩ := hg a
  refine hval.trans ((E.matrix_correct ht w z).symm.trans ?_)
  rw [hy] at hz
  exact V.circuit_eval _ _ _ _ (run w x y (Word.flat _ z) bit hz ha)

end Projection

theorem ph_exists (p : Polynomial Nat) {L : List Bool → Prop} (h : InPH L) :
    InPH (fun w => ∃ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))) :=
  Projection.closure true p h

theorem ph_forall (p : Polynomial Nat) {L : List Bool → Prop} (h : InPH L) :
    InPH (fun w => ∀ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))) :=
  Projection.closure false p h

end NPOracle.TodaExistential.Timed
