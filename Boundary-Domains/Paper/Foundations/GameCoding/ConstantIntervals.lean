import Paper.Foundations.GameCoding.HaltingGraphs
import Paper.Foundations.Padded.ConstantWindow

/-! # The constant interval and a strict hitting order on every permitted size -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem MIPHalting.constant_intervals (h : MIPHalting) :
    ∃ F : Samples, Uniform F ∧ ∀ e n, F.N e ≤ n →
      let m := F.m e
      let G := padded (F.table e).G m (n-F.N e)
      Fintype.card (((Fin 8 × Fin (F.table e).n) ⊕ Fin (8*m-3)) ⊕ Fin (n-F.N e)) = n ∧
      G.Connected ∧
      (∀ z : ℝ, 0 ≤ z → z ≤ 1/(4*(n:ℝ)) →
        envelope .complex G.Adj z = if Halt e then 8*(m:ℝ) else 8*(m:ℝ)-3) ∧
      (∃ d, 0 < d ∧ optimum .complex G.Adj d 0 = strict .complex G.Adj) := by
  obtain ⟨F,hF⟩ := h.separated
  refine ⟨F,hF.toUniform,fun e n hn => ?_⟩
  have c := hF.witness e
  let p := n-F.N e
  have hs : baseSize (F.table e).G (F.m e) + p = n := Nat.add_sub_of_le hn
  have hn' : 0 < n := lt_of_lt_of_le c.base_pos hn
  let _ : Nonempty (Fin (F.table e).n) := Fintype.card_pos_iff.mp c.size_pos
  refine ⟨(padded_card (F.table e).G (F.m e) p).trans hs,
    padded_connected _ c.cap_pos p,?_,?_⟩
  · intro z hz hw
    have ht : 4*((baseSize (F.table e).G (F.m e):ℝ)+p)*z ≤ 1 := by
      rw [← Nat.cast_add,hs,mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 4*(n:ℝ))).mp hw
    exact (c.window p hz ht).1
  · obtain ⟨d,hd,he⟩ := c.base_hit
    exact ⟨d,hd,(c.extend_hit p hd he).trans (c.endpoints p).1.symm⟩

end BoundaryDomains.Effective
