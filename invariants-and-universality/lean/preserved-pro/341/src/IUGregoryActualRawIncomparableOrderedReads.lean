import IUGregoryActualCanonicalThreeColumnCopy
import IUGregoryActualFirstJumpOrderedBorelEnlargement

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryPairs
open scoped Classical Topology
universe x w

/-- Test the countable separating Bool coordinates of every actual
ordered readout; the original value then agrees on the single
comeager three-column pattern simultaneously. -/
theorem actual_ordered_reads_common_three_column_residual
    {I : Type*} [Countable I] {W : I→Type w}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart rawRangeSetoid→W i) (mRead : ∀ i,Measurable (read i))
    (inv : ∀ i (p q : PairApart rawRangeSetoid),
      rawRangeSetoid.r p.val.1 q.val.1 → rawRangeSetoid.r p.val.2 q.val.2 → read i p=read i q) :
    ∃ G : Set ValueList,G∈residual ValueList ∧
      ∀ z∈G,∀ y∈G,∀ (iz : Injective z) (iy : Injective y),∀ i,
        read i (actualApartColumnPair ⟨z,iz⟩) = read i (actualApartColumnPair ⟨y,iy⟩) := by
  have codeExists (i : I) : ∃ f : W i→ℕ→Bool,Measurable f ∧ Injective f := by
    let := upgradeStandardBorel (W i)
    exact MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (W i)
  choose code mCode iCode using codeExists
  let bit (j : I × ℕ) (p : PairApart rawRangeSetoid) := code j.1 (read j.1 p) j.2
  have mBit (j : I × ℕ) : Measurable (bit j) :=
    (measurable_pi_apply j.2).comp ((mCode j.1).comp (mRead j.1))
  have iBit (j : I × ℕ) (p q : PairApart rawRangeSetoid)
      (h₁ : rawRangeSetoid.r p.val.1 q.val.1) (h₂ : rawRangeSetoid.r p.val.2 q.val.2) :
      bit j p=bit j q := congrArg (fun a=>code j.1 a j.2) (inv j.1 p q h₁ h₂)
  choose k hk using fun j => actual_residual_bool_of_ordered_incomparable_read
    (bit j) (mBit j) (iBit j)
  let G := ⋂ j : I × ℕ,{z : ValueList |
    ∀ h : Injective z,bit j (actualApartColumnPair ⟨z,h⟩)=k j}
  refine ⟨G,countable_iInter_mem.mpr hk,?_⟩
  intro z hz y hy iz iy i
  apply iCode i
  funext n
  exact ((mem_iInter.mp hz (i,n)) iz).trans (((mem_iInter.mp hy (i,n)) iy).symm)

/-- The printed incomparable pair step at the exact raw first-jump
scope. It is the binary ordered-reading specialization of the
printed word-bank proof, the same analytic image enlargement, and
neither a relative Γ input nor a conditional Ramsey black box. -/
theorem orderedIncomparableReduction_gives_borel_homogeneous_standard_reads
    {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (q : X→ValueList) (mq : Measurable q)
    (red : ∀ a b,F.r a b ↔ range (q a) = range (q b))
    (anti : ∀ a b,¬F.r a b → ¬ range (q a) ⊆ range (q b))
    {I : Type*} [Countable I] {W : I→Type w}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart rawRangeSetoid→W i) (mRead : ∀ i,Measurable (read i))
    (inv : ∀ i (p q : PairApart rawRangeSetoid),
      rawRangeSetoid.r p.val.1 q.val.1 → rawRangeSetoid.r p.val.2 q.val.2 → read i p=read i q) :
    ∃ (H : Set ValueList) (g : X→H),
      MeasurableSet H ∧ (∀ p∈H,∀ r,rawRangeSetoid.r p r → r∈H) ∧ Measurable g ∧
      (∀ a b,F.r a b↔rawRangeSetoid.r (g a).val (g b).val) ∧
      ∀ i (a b c d : H) (ab : ¬rawRangeSetoid.r a.val b.val)
        (cd : ¬rawRangeSetoid.r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩=read i ⟨(c.val,d.val),cd⟩ := by
  obtain ⟨G,hG,constant⟩ := actual_ordered_reads_common_three_column_residual read mRead inv
  obtain ⟨V,hVG,hδ,hDense⟩ := mem_residual.mp hG
  obtain ⟨U,hOpen,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hδ
  obtain ⟨B⟩ := actual_threeColumn_bank_exists U
    (fun n => ⟨hOpen n,hDense.mono (iInter_subset _ n)⟩)
  let q0 : ValueList := fun _ _ => false
  let q1 : ValueList := fun _ _ => true
  have diff01 : ¬ range q0 ⊆ range q1 := by
    intro h
    obtain ⟨k,e⟩ := h (mem_range_self 0)
    exact Bool.false_ne_true (congrFun e 0).symm
  have diff10 : ¬ range q1 ⊆ range q0 := by
    intro h
    obtain ⟨k,e⟩ := h (mem_range_self 0)
    exact Bool.false_ne_true (congrFun e 0)
  obtain ⟨z0,iz0,u0,_,_⟩ := actualFairCopy_realizes_incomparable_array B q0 q1 diff01 diff10
  have g0 : z0∈G := hVG (mem_iInter.mpr u0)
  let k (i : I) := read i (actualApartColumnPair ⟨z0,iz0⟩)
  let g := actualFairCopy B ∘ q
  have mg : Measurable g := (actualFairCopy_measurable B).comp mq
  have rg (a b : X) : F.r a b ↔ rawRangeSetoid.r (g a) (g b) :=
    (red a b).trans (actualFairCopy_range_eq_iff B _ _).symm
  refine actual_rawFirstJump_extend_ordered_reads F g mg rg read mRead inv k ?_
  intro i a b hab
  have ne : ¬ F.r a b := fun f => hab ((rg a b).mp f)
  have rev : ¬ F.r b a := fun f => ne (F.symm f)
  obtain ⟨z,iz,uz,lz,rz⟩ :=
    actualFairCopy_realizes_incomparable_array B (q a) (q b) (anti a b ne) (anti b a rev)
  have inG : z∈G := hVG (mem_iInter.mpr uz)
  have eql := inv i (actualApartColumnPair ⟨z,iz⟩) ⟨(g a,g b),hab⟩ lz rz
  exact eql.symm.trans (constant z inG z0 g0 iz iz0 i)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.orderedIncomparableReduction_gives_borel_homogeneous_standard_reads
