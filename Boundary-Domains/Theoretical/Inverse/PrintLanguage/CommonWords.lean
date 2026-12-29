import Theoretical.Inverse.PrintLanguage.DigitWords
import Theoretical.Inverse.PrintLanguage.PairedBits

/-! # Variable lists of ordered-pair tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem compute_pairs {u : ℕ → ℕ} {p : ℕ → ℕ → ℕ → Prop}
    {f : ℕ → ℕ → ℕ → Request}
    (hu : Computable u) (hp : Computes Zero (fun z : ℕ × ℕ × ℕ => p z.1 z.2.1 z.2.2))
    (hf : Computable (fun z : ℕ × ℕ × ℕ => phrase (f z.1 z.2.1 z.2.2))) :
    Computable (fun a => spell (pairRows (u a) (p a) (f a))) := by
  let b (a i j : ℕ) := if p a i j then phrase (f a i j) else []
  have hb : Computable (fun z : ℕ × ℕ × ℕ => b z.1 z.2.1 z.2.2) := by
    refine (Computable.cond (test_three hp) hf (.const [])).of_eq ?_
    intro z
    by_cases h : p z.1 z.2.1 z.2.2 <;> simp [b,h]
  have hv : Computable (fun z : ℕ × ℕ => (List.range (u z.1)).flatMap (b z.1 z.2)) := by
    refine compute_range (v:=fun z j => b z.1 z.2 j) (hu.comp Computable.fst) ?_
    exact hb.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
  refine (compute_range (v:=fun a i => (List.range (u a)).flatMap (b a i)) hu hv).of_eq ?_
  intro a
  have aux (i j : ℕ) :
      (if p a i j then [f a i j] else []).flatMap phrase=b a i j := by
    by_cases h : p a i j <;> simp [b,h]
  simp only [spell,pairRows,List.flatMap_assoc,aux]

end BoundaryDomains.Counter
