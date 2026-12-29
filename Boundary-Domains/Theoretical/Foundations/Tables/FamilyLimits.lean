import Statement.Foundations.Experiments.FamilyData

/-! # Interchanging a cap and a window for an arbitrary bounded family -/

noncomputable section
namespace BoundaryDomains.Family

variable (A : Family) {z w t : ℝ}

theorem cap_bdd (hz : 0 ≤ z) : BddAbove (Set.range fun d => A.f d z) :=
  ⟨A.upper,Set.forall_mem_range.mpr fun d => (A.bounds d z hz).2⟩

theorem window_bdd (d : ℕ) : BddBelow (Set.range fun z : PositiveWindow => A.f d z) :=
  ⟨A.lower,Set.forall_mem_range.mpr fun z => (A.bounds d z z.property.le).1⟩

theorem le_allOrders (d : ℕ) (hz : 0 ≤ z) : A.f d z ≤ A.allOrders z :=
  le_ciSup (A.cap_bdd hz) d

theorem local_le (d : ℕ) (hz : 0 < z) : A.localLimit d ≤ A.f d z :=
  ciInf_le (A.window_bdd d) (⟨z,hz⟩ : PositiveWindow)

theorem base_le_local (d : ℕ) : A.base d ≤ A.localLimit d :=
  le_ciInf fun z => A.window d (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (Set.mem_Ioi.mp z.property).le) (Set.mem_Ioi.mp z.property).le

theorem local_mono : Monotone A.localLimit := by
  intro d m h
  exact le_ciInf fun z => (A.local_le d z.property).trans (A.cap _ z.property.le h)

theorem allOrders_mono (hz : 0 ≤ z) (h : z ≤ w) : A.allOrders z ≤ A.allOrders w :=
  ciSup_le fun d => (A.window d hz (hz.trans h) h).trans (A.le_allOrders d (hz.trans h))

theorem local_bdd : BddAbove (Set.range A.localLimit) := by
  refine ⟨A.upper, Set.forall_mem_range.mpr fun d => ?_⟩
  exact (A.local_le d zero_lt_one).trans (A.bounds d 1 zero_le_one).2

theorem local_le_bounded (d : ℕ) : A.localLimit d ≤ A.boundedValue :=
  le_ciSup A.local_bdd d

theorem limit_le (hz : 0 < z) : A.limitValue ≤ A.allOrders z := by
  apply ciInf_le _ (⟨z,hz⟩ : PositiveWindow)
  refine ⟨A.lower,Set.forall_mem_range.mpr fun w => ?_⟩
  exact (A.bounds 0 _ w.property.le).1.trans (A.le_allOrders 0 w.property.le)

theorem three_values : A.exactValue ≤ A.boundedValue ∧ A.boundedValue ≤ A.limitValue := by
  refine ⟨ciSup_le fun d => (A.base_le_local d).trans (A.local_le_bounded d),?_⟩
  exact ciSup_le fun d => le_ciInf fun z =>
    (A.local_le d z.property).trans (A.le_allOrders d z.property.le)

theorem local_window {d : ℕ} (h : A.localLimit d < t) :
    ∃ z : ℝ, 0 < z ∧ A.f d z < t := by
  obtain ⟨z,hz⟩ := exists_lt_of_ciInf_lt h
  exact ⟨z,z.property,hz⟩

theorem global_window (h : A.limitValue < t) : ∃ z : ℝ, 0 < z ∧ A.allOrders z < t := by
  obtain ⟨z,hz⟩ := exists_lt_of_ciInf_lt h
  exact ⟨z,z.property,hz⟩

theorem below_allOrders (h : t < A.allOrders z) : ∃ d, t < A.f d z :=
  exists_lt_of_lt_ciSup h

theorem below_bounded (h : t < A.boundedValue) : ∃ d, t < A.localLimit d :=
  exists_lt_of_lt_ciSup h

end BoundaryDomains.Family
