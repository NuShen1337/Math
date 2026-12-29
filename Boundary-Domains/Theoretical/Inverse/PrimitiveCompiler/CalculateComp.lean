import Theoretical.Inverse.PrimitiveCompiler.LiftArguments

/-! # Composition via a fresh interval of registers -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}

theorem implements_comp {g : Fin m → Args n → ℕ} {f : Args m → ℕ}
    (hf : Implements f) (hg : ∀ i, Implements (g i)) :
    Implements (fun v => f (ofFn fun i => g i v)) := by
  intro r a ha
  obtain ⟨p,hp⟩ := calculate_list hg ha m le_rfl
  have hb : Below (inputs (n:=m) r) (r+1+m) := fun i => Nat.add_lt_add_left i.isLt _
  obtain ⟨q,hq⟩ := hf _ _ hb
  refine ⟨.seq p (.seq q (returnTo (r+1+m) r)),fun s x hx => ?_⟩
  obtain ⟨t,ht,hk,he⟩ := hp s x hx
  have hu : Loaded (inputs r) t (ofFn fun i => g i x) := by
    intro i
    rw [get_ofFn]
    exact he i i.isLt
  obtain ⟨u,hv,hi,hy⟩ := hq _ _ hu
  obtain ⟨v,hw,ho,hr⟩ := returning u (show r < r+1+m by omega)
  exact ⟨v,ht.seq (hv.seq hw),(hk.trans (hi.weaken (by omega))).trans ho,hr.trans hy⟩

end BoundaryDomains.Counter
