import Statement.Inverse.CounterCode.Alphabet

/-! # Effective concatenation over a variable finite range -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem compute_range {u : A → ℕ} {v : A → ℕ → List B}
    (hu : Computable u) (hv : Computable (fun z : A × ℕ => v z.1 z.2)) :
    Computable (fun a => (List.range (u a)).flatMap (v a)) := by
  let step (a : A) (p : ℕ × List B) := p.2 ++ v a p.1
  have hs : Computable₂ step := (Computable.list_append.comp
    (Computable.snd.comp Computable.snd)
    (hv.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec hu (.const []) hs).of_eq ?_
  intro a
  induction u a with
  | zero => rfl
  | succ n ih => simp [List.range_succ,step,ih]

theorem compute_repeat {u : A → ℕ} (hu : Computable u) (b : B) :
    Computable (fun a => List.replicate (u a) b) := by
  refine (compute_range (v:=fun _ _ => [b]) hu (.const _)).of_eq ?_
  intro a
  induction u a with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih,List.replicate_succ']

end BoundaryDomains.Counter
