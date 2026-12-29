import Theoretical.Inverse.PrimitiveCompiler.PrimitiveBranch
import Theoretical.Inverse.CounterCode.LoopRun

/-! # An accumulator loop implements primitive recursion -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ} {g : Args (n+2) → ℕ}

theorem iter_loop (ha : Below σ r) (hs : Loaded σ s x)
    (hg : ComputesAt q (recursiveInputs r σ) (r+3) g)
    (h₀ : s r=f x) (h₁ : s (r+1)=m) (h₂ : s (r+2)=0) :
    ∃ t, Does (.loop (r+1) (updateValue r q)) s t ∧ Keeps r s t ∧
      t r=recursion f g x m := by
  let I (j : ℕ) (t : File) :=
    Keeps r s t ∧ t r=recursion f g x j ∧ t (r+1)=m-j ∧ t (r+2)=j
  have h : I 0 s := ⟨.refl _ _,h₀,h₁,h₂⟩
  have guard (j : ℕ) (hj : j ≤ m) (t : File) (ht : I j t) : t (r+1)=0 ↔ j=m := by
    rw [ht.2.2.1]
    omega
  have step (j : ℕ) (_ : j < m) (t : File) (ht : I j t) :
      ∃ u, Does (updateValue r q) t u ∧ I (j+1) u := by
    obtain ⟨u,hu,hk,he,hh,hv⟩ := iter_step (hs.keep ha ht.1) hg
    refine ⟨u,hu,ht.1.trans hk,?_,?_,?_⟩
    · rw [he,ht.2.1,ht.2.2.2,recursion]
    · rw [hh,ht.2.2.1,Nat.sub_sub]
    rw [hv,ht.2.2.2]
  obtain ⟨t,ht,hi⟩ := complete_loop guard step h
  exact ⟨t,ht,hi.1,hi.2.1⟩

theorem implements_prec (hf : Implements f) (hg : Implements g) :
    Implements (fun v : Args (n+1) => v.head.rec (f v.tail)
      (fun j acc => g (j ::ᵥ acc ::ᵥ v.tail))) := by
  intro r a ha
  let σ : Fin n → ℕ := fun i => a i.succ
  have hb : Below σ r := fun i => ha _
  obtain ⟨p,hp⟩ := hf _ _ hb
  obtain ⟨q,hq⟩ := hg _ _ (below_rec hb)
  refine ⟨iterateValue r (a 0) p q,fun s v hv => ?_⟩
  obtain ⟨t,ht,hk,he⟩ := hp _ _ hv.tail
  obtain ⟨u,hu,hi,hu'⟩ := copy_value t (show a 0 < r+1 by have := ha 0; omega)
  let w := write u (r+2) 0
  have hx : Keeps r s w := (hk.trans (hi.weaken (by omega))).written (by omega) _
  have hr : w r=f v.tail := by unfold w; rw [away (by omega : r≠r+2),hi _ (by omega),he]
  have hw : w (r+1)=v.head := by
    unfold w
    rw [away (by omega : r+1≠r+2),hu',hk (a 0) (ha 0),hv.head]
  obtain ⟨z,hz,hh,ho⟩ := iter_loop hb (hv.tail.keep hb hx) hq hr hw (here _ _ _)
  exact ⟨z,ht.seq (hu.seq ((reset u (r+2)).seq hz)),hx.trans hh,
    ho.trans (recursion_nat _ _ _ _)⟩

end BoundaryDomains.Counter
