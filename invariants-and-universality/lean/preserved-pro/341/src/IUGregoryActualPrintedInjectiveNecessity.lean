import IUGregoryActualRawFirstJumpComparability

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryPairs
open scoped Classical
universe printedInjectiveX printedInjectiveB printedInjectiveQ

/-- The actual printed host consists of injective enumerations,
not an arbitrary map into the ambient array space. -/
abbrev InjectiveFirstJumpList := {q : ValueList // Injective q}

def injectiveFirstJumpSetoid : Setoid InjectiveFirstJumpList where
  r x y := rawRangeSetoid.r x.val y.val
  iseqv := ⟨fun x=>rawRangeSetoid.refl x.val,
    fun h=>rawRangeSetoid.symm h,fun h k=>rawRangeSetoid.trans h k⟩

theorem firstJump_injectiveLists_borel : MeasurableSet {q : ValueList | Injective q} := by
  have eq : {q : ValueList | Injective q}=
      ⋂ i : ℕ,⋂ j : ℕ,{q : ValueList | q i≠q j ∨ i=j} := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter,Injective]
    constructor
    · intro h i j
      by_cases e : q i=q j
      · exact Or.inr (h e)
      · exact Or.inl e
    · intro h i j equal
      exact (h i j).resolve_left (fun ne=>ne equal)
  rw [eq]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>
    ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).union
      (MeasurableSet.const (i=j))

/-- Push just the actual homogeneous subtype to the ambient raw
code space. Borelness comes from the fixed injective-enumeration
subtype, not from assuming an arbitrary image Borel. -/
theorem actual_printedInjective_firstJump_arrow_necessity
    {X : Type printedInjectiveX} [MeasurableSpace X]
    {B : Type printedInjectiveB} {Q : Type printedInjectiveQ}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
    (CJ : HostBorelCoding ValueList) (CX : HostBorelCoding X)
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (arrow : BorelHostArrow injectiveFirstJumpSetoid F) (P : IndependentBooleanProduct B B Q) :
    (∃ f : X→InjectiveFirstJumpList,Measurable f ∧
      ∀ x y,F.r x y↔range (f x).val=range (f y).val) ∧
      HostBooleanPinnedOn CX P F.r univ := by
  let col (x y : InjectiveFirstJumpList) := firstJumpComparable x.val y.val
  have bcol : MeasurableSet {p : InjectiveFirstJumpList×InjectiveFirstJumpList | col p.1 p.2} :=
    firstJump_comparable_borel.preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd))
  obtain ⟨H,mH,hom,f,mf,into,red⟩ := arrow col bcol
    (fun _ _=>or_comm) (fun x x' y y' a b=>firstJump_comparable_invariant x.val x'.val y.val y'.val a b)
  let T := (Subtype.val : InjectiveFirstJumpList→ValueList) '' H
  have bT : MeasurableSet T :=
    (MeasurableEmbedding.subtype_coe firstJump_injectiveLists_borel).measurableSet_image.mpr mH
  have hh : HomogeneousOn rawRangeSetoid.r firstJumpComparable T := by
    rcases hom with h|h
    · left
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ xy
      exact h x hx y hy xy
    · right
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ xy
      exact h x hx y hy xy
  let g := (Subtype.val : InjectiveFirstJumpList→ValueList) ∘ f
  have mg : Measurable g := measurable_subtype_coe.comp mf
  have gT : ∀ x,g x∈T := fun x=>⟨f x,into x,rfl⟩
  have redg (x y : X) : F.r x y↔rawRangeSetoid.r (g x) (g y) := red x y
  exact ⟨⟨f,mf,red⟩,(firstJump_homogeneous_range_restriction_pinned CJ P T hh).pull_reduction
    CJ CX P rawRangeSetoid F measurable_rawRangeSetoid mF bT g mg gT redg⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.firstJump_injectiveLists_borel
#print axioms InvariantsUniversality.GregoryFragment.actual_printedInjective_firstJump_arrow_necessity
