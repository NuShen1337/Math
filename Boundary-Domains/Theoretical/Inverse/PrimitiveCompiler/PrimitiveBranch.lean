import Theoretical.Inverse.PrimitiveCompiler.VectorPorts

/-! # The index, accumulator and remaining count after one iteration -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ} {g : Args (n+2) → ℕ}

theorem iter_step (hs : Loaded σ s x)
    (hg : ComputesAt q (recursiveInputs r σ) (r+3) g) :
    ∃ t, Does (updateValue r q) s t ∧ Keeps r s t ∧
      t r=g (s (r+2) ::ᵥ s r ::ᵥ x) ∧ t (r+1)=s (r+1)-1 ∧ t (r+2)=s (r+2)+1 := by
  obtain ⟨u,hu,hk,he⟩ := hg _ _ (load_rec (r:=r) hs rfl rfl)
  obtain ⟨v,hv,hv',hv₀,hv₁,hv₂⟩ := send_back r u
  let w := write v (r+2) (v (r+2)+1)
  refine ⟨_,hu.seq (hv.seq ((up v (r+2)).seq (down w (r+1)))),?_,?_,?_,?_⟩
  · exact (((hk.weaken (by omega : r ≤ r+3)).trans hv').written (by omega) _).written
      (by omega) _
  · unfold w
    rw [away (by omega : r ≠ r+1),away (by omega : r≠r+2),hv₀,he]
  · unfold w
    rw [here,away (by omega : r+1≠r+2),hv₁,hk (r+1) (by omega)]
  · rw [away (by omega : r+2≠r+1),show w (r+2)=v (r+2)+1 from here _ _ _,
      hv₂,hk (r+2) (by omega)]

theorem recursion_nat (f : Args n → ℕ) (g : Args (n+2) → ℕ) (x : Args n) (i : ℕ) :
    recursion f g x i = i.rec (f x) (fun j acc => g (j ::ᵥ acc ::ᵥ x)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [recursion,ih]

end BoundaryDomains.Counter
