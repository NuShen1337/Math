import Theoretical.Inverse.ArenaTransfer.ContestVerdict

/-! # Each rejected pair is billed in one direction -/

noncomputable section
namespace BoundaryDomains.Controller

open Finset Effective Saturation Payment
open scoped Classical Matrix

variable {m n : ℕ} {G : Arena m n}

theorem expanded_once (hs : separate G) (a b : Fin (m*n))
    (h : (a,b) ∈ (expandedGame G).cross) : (b,a) ∉ (expandedGame G).cross := by
  obtain ⟨left,hl⟩ := hs
  intro h'
  have ha := (hl _ _ (mem_filter.mp h).2.2.1).1
  have hb := (hl _ _ (mem_filter.mp h').2.2.1).2
  exact Bool.noConfusion (ha.symm.trans hb)

theorem expanded_disjoint (G : Arena m n) (a b : Fin (m*n))
    (h : (a,b) ∈ (expandedGame G).inner) :
    (b,a) ∉ (expandedGame G).inner ∧ (a,b) ∉ (expandedGame G).cross ∧
      (b,a) ∉ (expandedGame G).cross := by
  obtain ⟨_,hl,he⟩ := mem_filter.mp h
  exact ⟨fun hh => (not_lt_of_ge hl.le) (mem_filter.mp hh).2.1,
    fun hh => (expandedGame G).diff _ hh he,
    fun hh => (expandedGame G).diff _ hh he.symm⟩

end BoundaryDomains.Controller
