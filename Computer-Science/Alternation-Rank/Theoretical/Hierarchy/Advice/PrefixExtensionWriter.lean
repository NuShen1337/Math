import Theoretical.Hierarchy.Advice.PrefixExtension
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.PrefixSearch.Extension

open BitEmit SATQueryCertificate

variable {A : Type} {s f g : A → List Bool}

private theorem split (h : Writes s f) :
    Writes s (fun a => left (f a)) ∧ Writes s (fun a => right (f a)) := by
  have v : Writes s (fun a => strip (f a)) := h.drop (h.ones.add (Counts.constant s 1))
  exact ⟨v.take h.ones,v.drop h.ones⟩

private theorem both {p q : A → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    (h : Tests s (fun a => decide (p a))) (k : Tests s (fun a => decide (q a))) :
    Tests s (fun a => decide (p a ∧ q a)) := by
  refine (Writes.branch h k (Writes.fixed _ [false])).eq fun a => ?_
  by_cases hp : p a <;> simp [hp]

private theorem framed (h : Writes s f) (k : Writes s g) :
    Writes s (fun a => frame (f a) (g a)) := (h.length.unary.append h).append k

variable (R : Task) (b : Bool)

theorem pair_writer (h : Writes s f) :
    Writes s (fun a => frame (pair R b (f a)).1 (pair R b (f a)).2) := by
  obtain ⟨q,t⟩ := split h
  obtain ⟨w,r⟩ := split q
  have n := (w.length.eval R.witness).add (Counts.constant s 1)
  have size : Tests s (fun a => decide ((right (left (f a))).length = R.width (left (left (f a))))) := by
    refine (both (r.length.le n) (n.le r.length)).same fun a => ?_
    simp only [Task.width,le_antisymm_iff]
  have ok : Tests s (fun a => decide (good R (left (f a)) (right (f a)))) :=
    both (((q.ones.add (Counts.constant s 1)).add q.ones).le q.length)
      (both (r.ones.lt r.length) (both size (r.ones.le t.length)))
  have c : Writes s (fun a => candidate (left (f a)) (right (f a))) :=
    (t.take r.ones).append ((Writes.fixed _ [false]).append
      (r.drop (r.ones.add (Counts.constant s 1))))
  refine (Writes.branch ok (framed w c) (Writes.fixed _ (frame [] (fallback R b)))).eq fun a => ?_
  by_cases hok : good R (left (f a)) (right (f a)) <;> simp [pair,hok]

theorem writer (h : Writes s f) :
    Writes s (fun a => frame (frame (pair R b (f a)).1 (pair R b (f a)).2) []) :=
  framed (pair_writer R b h) (Writes.fixed _ [])

end NPOracle.PrefixSearch.Extension
