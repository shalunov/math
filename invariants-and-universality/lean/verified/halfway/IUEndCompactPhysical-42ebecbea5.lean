import IUEndCompactThreshold

open Set Function Ordinal Order MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u

def endCompactStrictTag : Option (Set.univ : Set (Set EndNumberTree)) :=
  some ⟨∅,mem_univ _⟩

abbrev EndCompactStrictSpace (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u}) : Type :=
  EndNumberBoundType L ell r endCompactStrictTag

def endCompactRuleS {A : Set EndCompactBankSpace} (_ : A) : Set EndCompactNode := ∅
def endCompactRuleT {A : Set EndCompactBankSpace} (i : A) : Set EndCompactNode :=
  endCompactReadBank i.val

def endCompactRuleQ (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {A : Set EndCompactBankSpace} (_ : A) : Chapter1.Relation (EndCompactStrictSpace L ell r) :=
  endNumberBoundQ L ell r endCompactStrictTag

theorem endCompactRuleQ_standard (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u}) :
    StandardBorelSpace (EndCompactStrictSpace L ell r) :=
  endNumberBoundStandard L ell r endCompactStrictTag

theorem endCompactRuleQ_nonempty (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u}) :
    Nonempty (EndCompactStrictSpace L ell r) :=
  endNumberBoundNonempty L ell r endCompactStrictTag

theorem endCompactRuleQ_equiv (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {A : Set EndCompactBankSpace} (i : A) :
    Equivalence (endCompactRuleQ L ell r i) :=
  endNumberBoundEquivalence L ell r endCompactStrictTag

theorem endCompactRuleQ_borel (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {A : Set EndCompactBankSpace} (i : A) :
    MeasurableSet {b : EndCompactStrictSpace L ell r × EndCompactStrictSpace L ell r |
      endCompactRuleQ L ell r i b.1 b.2} :=
  endNumberBoundBorel L ell r endCompactStrictTag

/-- Literal representation of the common strict H_ell in every rule. -/
theorem endCompact_admissible_physical
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b≤r n) (A : Set EndCompactBankSpace) (j : EndCompactNode→Ordinal.{u}) :
    CutAdmissible (a:=a) L (endCompactRuleS (A:=A)) endCompactRuleT (endCompactRuleQ L ell r) j ↔
      EndCompactAdmissible a ell A j := by
  constructor
  · intro h
    refine ⟨h.1,fun U hU=>?_⟩
    let i : A := ⟨U,hU⟩
    have test := h.2 i
    change Chapter1.Reduces (IntervalCode L (tail (cut j (endCompactReadBank U)) (cut j ∅))).rel _ at test
    rw [cut_empty,tail,Ordinal.sub_zero] at test
    exact (endNumber_strictSum_allowed hc le pos L r hr cof _).1
      ⟨cut_le_height h.1 _,test⟩
  · intro h
    refine ⟨h.1,fun i=>?_⟩
    change Chapter1.Reduces (IntervalCode L (tail (cut j (endCompactReadBank i.val)) (cut j ∅))).rel _
    rw [cut_empty,tail,Ordinal.sub_zero]
    exact ((endNumber_strictSum_allowed hc le pos L r hr cof _).2 (h.2 i.val i.property)).2

def endCompactResidual (a : Ordinal.{u}) (L : LadderSystem.{u}) (ell : Ordinal.{u})
    (r : ℕ→Ordinal.{u}) (A : Set EndCompactBankSpace) (U : EndCompactBankSpace) : Ordinal.{u} :=
  ResidualCut a L (endCompactRuleS (A:=A)) endCompactRuleT (endCompactRuleQ L ell r) (endCompactReadBank U)

theorem endCompact_residual_full_iff
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b≤r n) (A : Set EndCompactBankSpace) (U : EndCompactBankSpace) :
    endCompactResidual a L ell r A U=a ↔
      ¬∃ j,EndCompactAdmissible a ell A j ∧ ell≤cut j (endCompactReadBank U) := by
  let S := endCompactRuleS (A:=A)
  let T := endCompactRuleT (A:=A)
  let Q := endCompactRuleQ L ell r (A:=A)
  let u := endCompactReadBank U
  have fe := endCompact_admissible_physical hc le pos L r hr cof A
  constructor
  · rintro he ⟨j,hj,high⟩
    have low : ResidualCut a L S T Q u≤tail a (cut j u) := minResidual_le ((fe j).2 hj) a u
    change ResidualCut a L S T Q u=a at he
    rw [he] at low
    exact ((tail_antitone a high).trans_lt drop).not_ge low
  · intro no
    have zero : EndCompactAdmissible a ell A (fun _=>0) := by
      exact ⟨fun _=>zero_le,fun _ _=>by rwa [cut_zero]⟩
    obtain ⟨j,hj,d⟩ := minResidual_attained
      (show ∃ j,CutAdmissible (a:=a) L S T Q j from ⟨_,(fe _).2 zero⟩) a u
    have lt : cut j u<ell := lt_of_not_ge (fun high=>no ⟨j,(fe j).1 hj,high⟩)
    exact d.symm.trans (first _ lt)

theorem endCompact_physical_branch_equivalence
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (inf : ω≤a) (L : LadderSystem.{u})
    {Q : Set (EndCompactBranch×(ℕ→ℕ))} (hQ : IsClosed Q) :
    ∃ r : ℕ→Ordinal.{u},∀ U : EndCompactBankSpace,
      endCompactResidual a L (endNumberFirstBlock a) r (endCompactFullBank Q) U=a ↔
      ¬∃ p∈EndCompactLiveBranches Q,(endCompactReadBank U∩endCompactBranchNodes p).Infinite := by
  let ell := endNumberFirstBlock a
  obtain ⟨le,pos,drop,first,r,hr,mono,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  have wc (b : Ordinal.{u}) (hb : b<ell) : ∃ n,b≤r n := by
    obtain ⟨n,hn⟩ := cof b hb
    exact ⟨n,hn.le⟩
  refine ⟨r,fun U=>?_⟩
  exact (endCompact_residual_full_iff hc le pos drop first L r hr wc _ _).trans
    (not_congr (endCompact_bank_threshold hQ le pos r hr mono cof _))

#print axioms endCompact_admissible_physical
#print axioms endCompact_physical_branch_equivalence
end
end InvariantsUniversality.Chapter18
