import Theoretical.Inverse.Joining.SocketDegree

/-! # Cubic degree on both sides of every bridge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V] [Fintype W]

theorem joined_degree [DecidableEq W] (J : SimpleGraph W) (p : W) (hg : ∀ x, G.degree x ≤ 3)
    (hj : ∀ y, J.degree y = if y = p then 2 else 3) :
    (joinPorts G J p).IsRegularOfDegree 3 := by
  rintro (x|⟨s,i⟩)
  · exact socket_degree G J p x (hg x)
  let f : W → Completion G W := fun j => .inr (s,j)
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj h)
  have eq : (joinPorts G J p).neighborFinset (.inr (s,i)) =
      if i = p then insert (.inl s.1) ((J.neighborFinset i).image f)
      else (J.neighborFinset i).image f := by
    ext y
    rw [mem_neighborFinset]
    split <;> rename_i h <;> rcases y with v|⟨t,j⟩ <;>
      simp [joinPorts,layers,f,h,eq_comm,and_comm]
    exact fun _ => Ne.symm h
  rw [← card_neighborFinset_eq_degree,eq]
  have hn : (Sum.inl s.1) ∉ (J.neighborFinset i).image f := by simp [f]
  by_cases h : i = p
  · rw [ite_eq_left h,card_insert_of_notMem hn,card_image_of_injective _ hf,
      card_neighborFinset_eq_degree,hj,ite_eq_left h]
  rw [ite_eq_right h,card_image_of_injective _ hf,card_neighborFinset_eq_degree,hj,ite_eq_right h]

end BoundaryDomains.Cubic
