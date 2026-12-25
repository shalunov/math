import IUGregoryActualRawIncomparableOrderedReads
import IUGregoryActualFixedClassifierAndGammaInputs

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open InvariantsUniversality.GregoryCollapse EastonGround
open scoped Classical
universe printedFirstEndX printedFirstEndW

/-- The exact printed (3)→(1) domain lives on injective
enumerations. The earlier raw theorem is used once; the Borel
normalization retraction transports its entire saturated domain
and every actual ordered test. -/
theorem actual_printedFirstJump_injective_reads_from_antichain
    {X : Type printedFirstEndX} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (q : X→ValueList) (mq : Measurable q)
    (red : ∀ x y,F.r x y↔range (q x)=range (q y))
    (anti : ∀ x y,range (q x)⊆range (q y)→F.r x y)
    {I : Type*} [Countable I] {W : I→Type printedFirstEndW}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart injectiveFirstJumpSetoid→W i)
    (mRead : ∀ i,Measurable (read i))
    (inv : ∀ i (p r : PairApart injectiveFirstJumpSetoid),
      injectiveFirstJumpSetoid.r p.val.1 r.val.1 →
      injectiveFirstJumpSetoid.r p.val.2 r.val.2 → read i p=read i r) :
    ∃ (K : Set InjectiveFirstJumpList) (g : X→K),
      MeasurableSet K ∧ (∀ x∈K,∀ y,injectiveFirstJumpSetoid.r x y→y∈K) ∧ Measurable g ∧
      (∀ x y,F.r x y↔injectiveFirstJumpSetoid.r (g x).val (g y).val) ∧
      ∀ i (x y u v : K) (h : ¬injectiveFirstJumpSetoid.r x.val y.val)
        (k : ¬injectiveFirstJumpSetoid.r u.val v.val),
        read i ⟨(x.val,y.val),h⟩=read i ⟨(u.val,v.val),k⟩ := by
  let raw (i : I) := read i ∘ encodeFirstJumpApartPair
  have mr (i : I) : Measurable (raw i) :=
    (mRead i).comp encodeFirstJumpApartPair_measurable
  have ir (i : I) (p r : PairApart rawRangeSetoid)
      (h₁ : rawRangeSetoid.r p.val.1 r.val.1)
      (h₂ : rawRangeSetoid.r p.val.2 r.val.2) : raw i p=raw i r :=
    inv i (encodeFirstJumpApartPair p) (encodeFirstJumpApartPair r)
      ((firstJumpEncode_exact _ _).mpr h₁) ((firstJumpEncode_exact _ _).mpr h₂)
  obtain ⟨H,f,mH,sH,mf,rf,reads⟩ :=
    orderedIncomparableReduction_gives_borel_homogeneous_standard_reads
      F q mq red (fun x y ne h=>ne (anti x y h)) raw mr ir
  exact actual_injectiveFirstJump_reads_from_raw_solution F read inv H mH sH f mf rf reads

/-- The fixed original (2)→(3) consumer and the checked earlier
homogeneous step now return the actual printed injective host.
Both Gregory-producing inputs remain explicit. -/
theorem actual_printedFirstJump_pinned_to_injective_reads_of_fixed_Gamma
    {X : Type printedFirstEndX} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (q : X→ValueList) (mq : Measurable q)
    (red : ∀ x y,F.r x y↔range (q x)=range (q y))
    (pin : ∀ (C : HostBorelCoding X) (S : Set Cantor) [Infinite S],
      HostBooleanPinnedOn C
        (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S)) F.r univ)
    (gamma : Nonempty X → ∃ C : HostBorelCoding X,
      ∃ bank : FixedOriginalClassifierBank C q,FixedComparisonGammaCertificate bank.cH bank.L)
    (proper : FixedHullProperGamma)
    {I : Type*} [Countable I] {W : I→Type printedFirstEndW}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart injectiveFirstJumpSetoid→W i)
    (mRead : ∀ i,Measurable (read i))
    (inv : ∀ i (p r : PairApart injectiveFirstJumpSetoid),
      injectiveFirstJumpSetoid.r p.val.1 r.val.1 →
      injectiveFirstJumpSetoid.r p.val.2 r.val.2 → read i p=read i r) :
    ∃ (K : Set InjectiveFirstJumpList) (g : X→K),
      MeasurableSet K ∧ (∀ x∈K,∀ y,injectiveFirstJumpSetoid.r x y→y∈K) ∧ Measurable g ∧
      (∀ x y,F.r x y↔injectiveFirstJumpSetoid.r (g x).val (g y).val) ∧
      ∀ i (x y u v : K) (h : ¬injectiveFirstJumpSetoid.r x.val y.val)
        (k : ¬injectiveFirstJumpSetoid.r u.val v.val),
        read i ⟨(x.val,y.val),h⟩=read i ⟨(u.val,v.val),k⟩ := by
  obtain ⟨a,ma,_analytic,r,h⟩ :=
    actual_rawFirstJump_pin_to_antichain_of_fixed_Gamma F q mq red pin gamma proper
  exact actual_printedFirstJump_injective_reads_from_antichain F a ma r h read mRead inv

/-- The one ordered Bool read is the literal symmetric-color arrow
statement, including restrictions with no apart pairs. The preceding
theorem retains the entire simultaneous arbitrary-value variant. -/
theorem actual_printedFirstJump_injective_arrow_from_antichain
    {X : Type printedFirstEndX} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (q : X→ValueList) (mq : Measurable q)
    (red : ∀ x y,F.r x y↔range (q x)=range (q y))
    (anti : ∀ x y,range (q x)⊆range (q y)→F.r x y) :
    BorelHostArrow injectiveFirstJumpSetoid F := by
  intro col mCol _sCol inv
  let read (_ : Unit) (p : PairApart injectiveFirstJumpSetoid) : Bool :=
    decide (col p.val.1 p.val.2)
  have mr (i : Unit) : Measurable (read i) := by
    have m : MeasurableSet {p : PairApart injectiveFirstJumpSetoid | col p.val.1 p.val.2} :=
      mCol.preimage measurable_subtype_coe
    refine measurable_to_countable' fun b => ?_
    change MeasurableSet {p | read i p = b}
    cases b with
    | false =>
      simp only [read, decide_eq_false_iff_not]
      exact m.compl
    | true =>
      simp only [read, decide_eq_true_eq]
      exact m
  have mi (i : Unit) (p r : PairApart injectiveFirstJumpSetoid)
      (h₁ : injectiveFirstJumpSetoid.r p.val.1 r.val.1)
      (h₂ : injectiveFirstJumpSetoid.r p.val.2 r.val.2) : read i p = read i r :=
    congrArg (fun s : Prop => decide s) (propext (inv _ _ _ _ h₁ h₂))
  obtain ⟨K,g,mK,_sat,mg,rg,all⟩ :=
    actual_printedFirstJump_injective_reads_from_antichain F q mq red anti read mr mi
  refine ⟨K,mK,?_,Subtype.val∘g,measurable_subtype_coe.comp mg,fun x=>(g x).property,rg⟩
  by_cases yes : ∃ a∈K,∃ b∈K,¬ injectiveFirstJumpSetoid.r a b ∧ col a b
  · right
    obtain ⟨a,ha,b,hb,ne,hit⟩ := yes
    intro x hx y hy nxy
    have eq := all () ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨b,hb⟩ nxy ne
    exact of_decide_eq_true (eq.trans (decide_eq_true hit))
  · left
    intro x hx y hy nxy cxy
    exact yes ⟨x,hx,y,hy,nxy,cxy⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_injective_reads_from_antichain
#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_pinned_to_injective_reads_of_fixed_Gamma
#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_injective_arrow_from_antichain
