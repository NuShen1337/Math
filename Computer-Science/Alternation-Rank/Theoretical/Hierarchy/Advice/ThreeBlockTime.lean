import Theoretical.Hierarchy.Advice.ThreeBlockVerifier

namespace NPOracle.ThreeBlockTime

open SATUniformMatrixTM AdaptiveSATBlocks

/-- Uniform three-block upper bound for the generator model of adaptive
SAT. The verifier gets four raw strings and must halt for every combination
of block values. Its clock and the three lengths depend only on input size. -/
theorem generated_containment (L : List Bool → Bool) (h : GeneratedAdaptiveSAT L) :
    Defines true L ∧ Defines false L := by
  obtain ⟨G,R,coins,calls,algorithm⟩ := h
  obtain ⟨p,q,r,lengths⟩ := uniform_block_sizes G coins calls
  obtain ⟨N,negative,decision⟩ := dual_machines R
  constructor
  · refine ⟨verifier G R coins calls, timeBound G R coins calls,p,q,r,true,fun w => ?_⟩
    obtain ⟨l,m,n⟩ := lengths w.length
    obtain ⟨out,correct,error⟩ := algorithm w
    dsimp only
    rw [← l, ← m, ← n]
    constructor
    · intro a b c
      exact ⟨_,(returns_iff G R coins calls w out correct a b c _).mpr rfl⟩
    · exact (decision G coins calls w out (L w) correct error).1.symm
  · refine ⟨verifier G N coins calls, timeBound G N coins calls,p,q,r,false,fun w => ?_⟩
    obtain ⟨l,m,n⟩ := lengths w.length
    obtain ⟨out,correct,error⟩ := algorithm w
    dsimp only
    rw [← l, ← m, ← n]
    constructor
    · intro a b c
      have result := returns_iff G N coins calls w (fun tape z => !(out tape z))
        (fun tape z => negative _ _ (correct tape z)) a b c
      exact ⟨_,(result _).mpr rfl⟩
    · exact (decision G coins calls w out (L w) correct error).2.symm

end NPOracle.ThreeBlockTime
