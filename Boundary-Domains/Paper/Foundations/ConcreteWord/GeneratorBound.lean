import Theoretical.Foundations.GroupTables.UniformRepair
import Mathlib.GroupTheory.OrderOfElement

/-! # Uniform repair from a generating subset of size at most ν -/

noncomputable section
namespace BoundaryDomains.LocalRepair

open RankCost Matrix Finset

variable {d ν : ℕ} {G : Type*} [Group G] [Fintype G]

theorem finite_generators (s : Finset G) (hs : Subgroup.closure (↑s : Set G) = ⊤) :
    Generates (fun a : s => (a:G)) := by
  intro g
  have hw : g ∈ Submonoid.closure (↑s : Set G) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,hs]
    exact Subgroup.mem_top g
  refine Submonoid.closure_induction
    (motive := fun g _ => ∃ w : List s, (w.map (fun a : s => (a:G))).prod = g) ?_ ?_ ?_ hw
  · intro a ha
    exact ⟨[⟨a,ha⟩],by simp⟩
  · exact ⟨[],rfl⟩
  · rintro x y _ _ ⟨w,rfl⟩ ⟨v,rfl⟩
    exact ⟨w ++ v,by rw [List.map_append,List.prod_append]⟩

theorem generator_bound (s : Finset G) (hs : Subgroup.closure (↑s : Set G) = ⊤)
    (hc : s.card ≤ ν) (hn : 2 ≤ Fintype.card G) (T : G → (Sq d)ˣ) :
    ∃ ρ : G →* (Sq d)ˣ, ∀ g,
      (((ρ g).val - (T g).val).rank:ℝ) ≤ (6*(ν:ℝ)+2)*mass T/Fintype.card G := by
  obtain ⟨ρ,hρ⟩ := uniform_matrix _ (finite_generators s hs) hn T
  refine ⟨ρ.toHomUnits,fun g => ?_⟩
  rw [MonoidHom.coe_toHomUnits,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card G),mul_comm]
  have ht := hρ g
  rw [Fintype.card_coe] at ht
  have hl : Fintype.card G * (ρ g - (T g).val).rank ≤ (6*ν + 2)*mass T :=
    ht.trans (Nat.mul_le_mul_right _ (by omega))
  exact_mod_cast hl

end BoundaryDomains.LocalRepair
