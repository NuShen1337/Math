import Theoretical.Foundations.GroupTables.RootLaws

/-! # Forty basis labels generate the tensor-centre group by positive words -/

noncomputable section
namespace BoundaryDomains.RootTable

open Finset
open Forms LocalRepair RankCost

variable {p : ℕ}

variable {G S : Type} [Group G] {b : S → G}

theorem written_one (b : S → G) : written b 1 := by
  exact ⟨[],rfl⟩

theorem written_letter (b : S → G) (s : S) : written b (b s) := by
  exact ⟨[s],by simp⟩

theorem written.mul {u v : G} (hu : written b u) (hv : written b v) : written b (u*v) := by
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨z,rfl⟩ := hv
  exact ⟨w++z,by rw [List.map_append,List.prod_append]⟩

theorem written.pow {u : G} (hu : written b u) (k : ℕ) : written b (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact written_one _
  | succ k h => rw [pow_succ]; exact h.mul hu

theorem sum_from_entries {J : Type} [DecidableEq J] [Fintype J]
    (f : (J → ZMod p) → G) (h0 : f 0 = 1) (hm : ∀ a c, f (a+c) = f a*f c)
    (hh : ∀ j t, written b (f (Pi.single j t))) (v : J → ZMod p) :
    written b (f v) := by
  have hu (s : Finset J) : written b (f (∑ j ∈ s, (Pi.single j (v j) : J → ZMod p))) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,h0]; exact written_one _
    | @insert j s hj ih => rw [Finset.sum_insert hj,hm]; exact (hh _ _).mul ih
  have he : (∑ j : J, (Pi.single j (v j) : J → ZMod p)) = v := by
    ext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i v
  simpa only [he] using hu univ

variable [NeZero p]

theorem root_from_basis (f : Root p →* LocalTable p)
    (hf : ∀ j, written (letter p) (f (Multiplicative.ofAdd (Pi.single j 1))))
    (v : Slot p) : written (letter p) (f (Multiplicative.ofAdd v)) := by
  refine sum_from_entries (fun u => f (Multiplicative.ofAdd u))
    (by rw [ofAdd_zero,map_one]) (fun a c => by rw [ofAdd_add,map_mul]) ?_ v
  intro j t
  have he : (Pi.single j t : Slot p) = t.val • (Pi.single j (1:ZMod p) : Slot p) := by
    funext k
    simp only [Pi.single_apply,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val]
    split <;> simp
  rw [he,ofAdd_nsmul,map_pow]
  exact (hf j).pow t.val

theorem written_left (v : Slot p) : written (letter p) (left p (Multiplicative.ofAdd v)) := by
  exact root_from_basis _ (fun j => written_letter (letter p) (true,j)) v

theorem written_right (v : Slot p) : written (letter p) (right p (Multiplicative.ofAdd v)) := by
  exact root_from_basis _ (fun j => written_letter (letter p) (false,j)) v

theorem written_centre (z : Centre p) : written (letter p) (central z) := by
  refine sum_from_entries central rfl central_add ?_ z
  rintro ⟨a,b,r,s⟩ t
  rw [← single_entry,← commute_pair]
  exact (((written_left _).mul (written_right _)).mul (written_left _)).mul (written_right _)

theorem forty_generators : Generates (letter p) := by
  intro g
  rw [← decompose_table g]
  exact ((written_right _).mul (written_left _)).mul (written_centre _)

theorem both_roots_generate :
    Subgroup.closure (Set.range (left p) ∪ Set.range (right p)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨w,rfl⟩ := forty_generators g
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons h w ih =>
    rw [List.map_cons,List.prod_cons]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) ih
    rcases h with ⟨b,t⟩
    cases b
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl ⟨_,rfl⟩

theorem central_pair : CentralPair (left p) (right p) (switchMap p) := by
  refine ⟨both_roots_generate,fun _ _ g => central_comm _ g,fun y x => switch_pair x y,?_⟩
  intro y z x
  change central (-bracket x.toAdd (y*z).toAdd) =
    central (-bracket x.toAdd y.toAdd) * central (-bracket x.toAdd z.toAdd)
  rw [toAdd_mul,bracket_add,neg_add,central_add]

end BoundaryDomains.RootTable
