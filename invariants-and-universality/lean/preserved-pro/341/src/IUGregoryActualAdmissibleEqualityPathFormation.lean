import IUGregoryActualAdmissibleEqualityPathRule

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- A finite path in the external logical branch becomes a physical
numeral-indexed chain and one actual finite bank of certified
positive edges. This includes the zero-edge reflexivity clash. -/
theorem actual_namedEqualityPath_formation
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes ctx n : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (ins : HasInternalInsert (rawMem E))
    (names : Fin (n+1)→ℕ)
    (edges : ∀ i : Fin n,∃ cert,
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (names i.castSucc)) (nums (names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)) ∨
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)) (nums (names i.castSucc))) :
    ∃ roster bank,RawNamedEqualityPath (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx
      (nums n) (nums (n+1)) roster bank (nums (names 0)) (nums (names (Fin.last n))) := by
  let R := rawMem E
  obtain ⟨roster,read,valid⟩ := H.actual_namedAssignmentGraph_exists pair ins names
  choose cert edge using edges
  have empty : ∀ x,¬R x (nums 0) := fun x h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨bank,stored⟩ := actual_finite_member_set R (nums 0) empty ins cert
  have inside (i : ℕ) : R (nums i) omega := (H.2.2 _).mpr ⟨i,rfl⟩
  refine ⟨roster,bank,inside n,H.2.1 n,valid,read.1 0,read.1 (Fin.last n),?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp ha
  let j : Fin n := ⟨i,hi⟩
  let next : Fin (n+1) := ⟨i+1,Nat.succ_lt_succ hi⟩
  refine ⟨nums (i+1),H.member_nat_iff.mpr ⟨i+1,next.isLt,rfl⟩,H.2.1 i,
    nums (names j.castSucc),nums (names next),inside _,inside _,
    read.1 j.castSucc,read.1 next,cert j,(stored _).mpr ⟨j,rfl⟩,edge j⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_namedEqualityPath_formation
