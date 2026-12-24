import IUPrintedPairCanonicalTypeBorelStock
import IUPrintedAnalyticIndependentHullStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Filter
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2750000

variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D
variable {X : Type v} [MeasurableSpace X] (F : X→X→Prop)

def printedReductionPair (f : X→ActualDiagram M)
    (red : ∀ x y,F x y ↔ ActualPrefix M a (f x) (f y))
    (p : {p : X×X // ¬F p.1 p.2}) : Pair :=
  ⟨(f p.1.1,f p.1.2),fun h=>p.2 ((red _ _).mpr h)⟩

/-- The printed P_a(F): take exactly the type set of each possible
Borel reduction, not all subsets of that set or a generic range. -/
def PrintedPairSpectra : Set (Set (PrintedPairSymbols a)) :=
  { A | ∃ (f : X→ActualDiagram M),Measurable f ∧
      ∃ (red : ∀ x y,F x y↔ActualPrefix M a (f x) (f y)),
      A = range (printedPairSymbol M.schedule ∘ printedReductionPair M F f red) }

def PrintedPairColoringValid {C : Type w} [MeasurableSpace C] (c : Pair→C) : Prop :=
  Measurable c ∧
    (∀ (p q : Pair),ActualPrefix M a p.1.1 q.1.1→ActualPrefix M a p.1.2 q.1.2→c p=c q) ∧
    ∀ (p q : Pair),p.1.1=q.1.2→p.1.2=q.1.1→c p=c q

def PrintedAtMost {C : Type w} (d : ℕ) (A : Set C) : Prop :=
  ∃ v : Finset C,v.card≤d ∧ A⊆↑v

def PrintedPairRestrictionFor {C : Type w} (d : ℕ) (c : Pair→C) : Prop :=
  ∃ (B : Set (ActualDiagram M)),MeasurableSet B ∧
    (∃ (f : X→ActualDiagram M),Measurable f ∧ range f⊆B ∧
      ∀ x y,F x y↔ActualPrefix M a (f x) (f y)) ∧
    ∃ t : Finset C,t.card≤d ∧ ∀ p : Pair,p.1.1∈B→p.1.2∈B→c p∈t

private theorem printedPairColor_bad_measurable {C : Type w} [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (hc : Countable (Rank a)) (c : Pair→C) (hC : Measurable c) (t : Finset C) :
    MeasurableSet {p : ActualDiagram M×ActualDiagram M |
      ∃ he : ¬ActualPrefix M a p.1 p.2,c ⟨p,he⟩∉t} := by
  have E : {p : ActualDiagram M×ActualDiagram M |
      ∃ he : ¬ActualPrefix M a p.1 p.2,c ⟨p,he⟩∉t} = Subtype.val '' (c ⁻¹' (↑t)ᶜ) := by
    ext p
    constructor
    · rintro ⟨he,ht⟩
      exact ⟨⟨p,he⟩,ht,rfl⟩
    · rintro ⟨⟨q,he⟩,ht,rfl⟩
      exact ⟨he,ht⟩
  rw [E]
  exact (prefixBorel M.L hc D a).compl.subtype_image (hC MeasurableSet.of_discrete)

private theorem printedPairColor_restriction_from_reduction {C : Type w} [MeasurableSpace C]
    [DiscreteMeasurableSpace C] [StandardBorelSpace X]
    (hc : Countable (Rank a)) (c : Pair→C) (hcColor : PrintedPairColoringValid M c)
    (d : ℕ) (t : Finset C) (ht : t.card≤d) (f : X→ActualDiagram M) (mf : Measurable f)
    (red : ∀ x y,F x y ↔ ActualPrefix M a (f x) (f y))
    (colors : ∀ p : {p : X×X // ¬F p.1 p.2},c (printedReductionPair M F f red p)∈t) :
    PrintedPairRestrictionFor M F d c := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let Bad (x y : ActualDiagram M) := ∃ he : ¬ActualPrefix M a x y,c ⟨(x,y),he⟩∉t
  have hB : MeasurableSet {p : ActualDiagram M×ActualDiagram M | Bad p.1 p.2} :=
    printedPairColor_bad_measurable M hc c hcColor.1 t
  have hS {x y : ActualDiagram M} : Bad x y→Bad y x := by
    rintro ⟨he,ht'⟩
    let hr : ¬ActualPrefix M a y x := fun h=>he ((prefixEquivalence M.L hc D a).symm h)
    exact ⟨hr,fun hm=>ht' ((hcColor.2.2 ⟨(x,y),he⟩ ⟨(y,x),hr⟩ rfl rfl).symm ▸ hm)⟩
  have hAnalytic : AnalyticSet (range f) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mf
  have ind : ∀ x∈range f,∀ y∈range f,¬Bad x y := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ⟨hR,hT⟩
    exact hT (colors ⟨(x,y),fun h=>hR ((red x y).mp h)⟩)
  obtain ⟨B,mB,sB,hInd⟩ := printedAnalytic_independent_borel_hull hB hS hAnalytic ind
  exact ⟨B,mB,⟨f,mf,sB,red⟩,⟨t,ht,fun p hx hy=>by
    by_contra e
    exact hInd p.1.1 hx p.1.2 hy ⟨p.2,e⟩⟩⟩

/-- Corollary 4.5.2, the two quantified assertions, on the printed actual
diagram tower and any nonempty standard Borel target space. -/
theorem printed_pair_test_4_5_2 [Nonempty X] [StandardBorelSpace X]
    (_hF : Equivalence F) (_bF : MeasurableSet {p : X×X | F p.1 p.2})
    (hc : Countable (Rank a)) (ha : 0<a)
    {C : Type w} [Countable C] [Nonempty C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (d : ℕ) (_hd : 1≤d) :
    (∀ c : Pair→C,PrintedPairColoringValid M c→PrintedPairRestrictionFor M F d c) ↔
    ∀ q : PrintedPairSymbols a→C,∃ A∈PrintedPairSpectra M F,PrintedAtMost d (q '' A) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  constructor
  · intro H q
    let c : Pair→C := q ∘ printedPairSymbol M.schedule
    have hC : PrintedPairColoringValid M c := by
      refine ⟨(Measurable.of_discrete (f:=q)).comp (printedPairSymbol_measurable M.schedule hc),?_,?_⟩
      · intro p p' h₁ h₂
        exact congrArg q (printedPairSymbol_invariance M.schedule hc p p' h₁ h₂)
      · intro p p' h₁ h₂
        exact congrArg q (printedPairSymbol_symm M.schedule hc p p' h₁ h₂)
    obtain ⟨_,_,⟨f,mf,hIn,red⟩,t,ht,hC'⟩ := H c hC
    refine ⟨_,⟨f,mf,red,rfl⟩,t,ht,?_⟩
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact hC' (printedReductionPair M F f red p) (hIn (mem_range_self _)) (hIn (mem_range_self _))
  · intro Q c hC
    have hUniv : BaireMeasurableSet (univ : Set (ActualDiagram M)) := isOpen_univ.baireMeasurableSet
    have hn : (univ : Set (ActualDiagram M))ᶜ∉residual _ := by
      intro h
      let _ : Nonempty (ActualDiagram M) := ⟨(Classical.choice (printedInequivalentPair_nonempty M hc ha)).1.1⟩
      obtain ⟨x,hx⟩ := (dense_of_mem_residual h).nonempty
      exact hx (mem_univ x)
    obtain ⟨_,q,H,_,mH,_,_,_,hP,_,factor⟩ := printed_theorem_4_5_1 M hc ha
      (I:=Empty) (J:=Unit) (Y:=fun _=>C)
      (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
      univ hUniv hn (fun _=>c) (fun _=>hC.1) (fun _=>hC.2.1) (fun _=>hC.2.2)
    let qr (p : PrintedPairSymbols a) := q () p.1.1 p.1.2
    obtain ⟨_,⟨f,mf,red,rfl⟩,t,ht,Ht⟩ := Q qr
    let port (x : X) : ActualDiagram M×PrintedCantor := (f x,fun _=>false)
    let g := H ∘ port
    have mg : Measurable g := mH.comp (mf.prodMk measurable_const)
    have rg (x y : X) : F x y ↔ ActualPrefix M a (g x) (g y) :=
      (red x y).trans (hP a le_rfl (port x) (port y)).symm
    refine printedPairColor_restriction_from_reduction M F hc c hC d t ht g mg rg ?_
    intro p
    let e := printedReductionPair M F f red p
    let r := printedPairFirstDifference M.schedule e
    obtain ⟨hpr,hr⟩ := printedPairFirstDifference_spec M.schedule e
    have hEq : c (printedReductionPair M F g rg p) = qr (printedPairSymbol M.schedule e) :=
      factor () r (port p.1.1) (port p.1.2) hpr hr (printedReductionPair M F g rg p).2
    rw [hEq]
    exact Ht ⟨_,mem_range_self p,rfl⟩


/-- The displayed two-color form includes the empty type set (one
target class) and never treats a nonexistent terminal B as a test. -/
theorem printed_pair_test_binary_4_5_2 [Nonempty X] [StandardBorelSpace X]
    (hF : Equivalence F) (bF : MeasurableSet {p : X×X | F p.1 p.2})
    (hc : Countable (Rank a)) (ha : 0<a) :
    (∀ c : Pair→Bool,PrintedPairColoringValid M c→PrintedPairRestrictionFor M F 1 c) ↔
    ∀ T : Set (PrintedPairSymbols a),∃ A∈PrintedPairSpectra M F,A⊆T ∨ A⊆Tᶜ := by
  rw [printed_pair_test_4_5_2 M F hF bF hc ha 1 le_rfl]
  constructor
  · intro H T
    let q (v : PrintedPairSymbols a) := if v∈T then true else false
    obtain ⟨A,hA,t,ht,h⟩ := H q
    obtain ⟨b,hb⟩ := Finset.card_le_one_iff_subset_singleton.mp ht
    have e (v : PrintedPairSymbols a) (hv : v∈A) : q v=b :=
      Finset.mem_singleton.mp (hb (h ⟨v,hv,rfl⟩))
    refine ⟨A,hA,?_⟩
    cases b with
    | false => exact Or.inr (fun v hv hV=>by simpa [q,hV] using e v hv)
    | true => exact Or.inl (fun v hv=>by
        by_contra hV
        simpa [q,hV] using e v hv)
  · intro H q
    obtain ⟨A,hA,h⟩ := H {v | q v=true}
    refine ⟨A,hA,?_⟩
    rcases h with h|h
    · exact ⟨{true},by simp,by rintro _ ⟨v,hv,rfl⟩; exact Finset.mem_singleton.mpr (h hv)⟩
    · refine ⟨{false},by simp,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact Finset.mem_singleton.mpr (Bool.eq_false_of_not_eq_true (h hv))

/-- Canonical first symbol at finite nonzero height, for quotienting the
Boolean tests by simultaneous color interchange. -/
def printedFinitePairTestAnchor (n : ℕ) (hn : 0<n) : PrintedPairSymbols (n : Ordinal.{u}) :=
  ⟨(⟨0,by
    change (0 : Ordinal.{u}) < (n : Ordinal.{u})
    exact_mod_cast hn⟩,.incomparable),Or.inl (by intro h; cases h)⟩

private noncomputable def printedFinitePairRank (n : ℕ) (r : Rank (n : Ordinal.{u})) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp (r.2.trans (Ordinal.natCast_lt_omega0 n)))

private theorem printedFinitePairRank_cast (n : ℕ) (r : Rank (n : Ordinal.{u})) :
    r.1=(printedFinitePairRank n r : Ordinal.{u}) :=
  Classical.choose_spec (Ordinal.lt_omega0.mp (r.2.trans (Ordinal.natCast_lt_omega0 n)))

theorem printedFinitePairRank_lt (n : ℕ) (r : Rank (n : Ordinal.{u})) : printedFinitePairRank n r<n :=
  by
  have h : r.1 < (n : Ordinal.{u}) := r.2
  rw [printedFinitePairRank_cast n r] at h
  exact Nat.cast_lt.mp h

def printedFinitePairDigit (n : ℕ) (p : PrintedPairSymbols (n : Ordinal.{u})) : ℕ :=
  3*printedFinitePairRank n p.1.1 + (printedPairKindIndex p.1.2).1

theorem printedFinitePairDigit_lt (n : ℕ) (p : PrintedPairSymbols (n : Ordinal.{u})) :
    printedFinitePairDigit n p<3*n-1 := by
  have hr := printedFinitePairRank_lt n p.1.1
  have hi := (printedPairKindIndex p.1.2).2
  have last : (printedPairKindIndex p.1.2).1=2→printedFinitePairRank n p.1.1+1<n := by
    intro h
    have b : p.1.2=.bad := printedPairKindIndex_injective (Fin.ext h)
    have u := p.2.resolve_left (fun z=>z b)
    change p.1.1.1+1<(n : Ordinal) at u
    rw [printedFinitePairRank_cast n p.1.1] at u
    exact Nat.cast_lt.mp (by simpa only [Nat.cast_add,Nat.cast_one] using u)
  unfold printedFinitePairDigit
  omega

theorem printedFinitePairDigit_injective (n : ℕ) :
    Injective (printedFinitePairDigit.{u} n) := by
  intro p q h
  have hp := (printedPairKindIndex p.1.2).2
  have hq := (printedPairKindIndex q.1.2).2
  unfold printedFinitePairDigit at h
  have r : printedFinitePairRank n p.1.1=printedFinitePairRank n q.1.1 := by omega
  have t : (printedPairKindIndex p.1.2).1=(printedPairKindIndex q.1.2).1 := by omega
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (printedPairKindIndex_injective (Fin.ext t))
  rw [printedFinitePairRank_cast n p.1.1,printedFinitePairRank_cast n q.1.1,r]

theorem printedFinitePairDigit_anchor (n : ℕ) (hn : 0<n) :
    printedFinitePairDigit n (printedFinitePairTestAnchor.{u} n hn)=0 := by
  have h := printedFinitePairRank_cast n (printedFinitePairTestAnchor.{u} n hn).1.1
  change (0 : Ordinal.{u})=(printedFinitePairRank n (printedFinitePairTestAnchor.{u} n hn).1.1 : Ordinal.{u}) at h
  have z : printedFinitePairRank n (printedFinitePairTestAnchor.{u} n hn).1.1=0 :=
    Nat.cast_inj.mp (h.symm.trans Nat.cast_zero.symm)
  change 3*printedFinitePairRank n (printedFinitePairTestAnchor.{u} n hn).1.1+0=0
  simp only [z,Nat.mul_zero,Nat.add_zero]

/-- Fixing the anchor to false loses no test: interchange both colors.
The actual normalized tests inject into the announced number of bits. -/
theorem printed_finite_pair_test_count (n : ℕ) (hn : 0<n) :
    Finite {q : PrintedPairSymbols (n : Ordinal.{u})→Bool // q (printedFinitePairTestAnchor n hn)=false} ∧
    Nat.card {q : PrintedPairSymbols (n : Ordinal.{u})→Bool // q (printedFinitePairTestAnchor n hn)=false}
      ≤ 2^(3*n-2) := by
  let V := {q : PrintedPairSymbols (n : Ordinal.{u})→Bool // q (printedFinitePairTestAnchor n hn)=false}
  let read (q : V) (j : Fin (3*n-2)) : Bool :=
    if h : ∃ p : PrintedPairSymbols (n : Ordinal.{u}),printedFinitePairDigit n p=j.1+1
    then q.1 (Classical.choose h) else false
  have inj : Injective read := by
    intro q q' h
    apply Subtype.ext
    funext p
    by_cases z : printedFinitePairDigit n p=0
    · have e := printedFinitePairDigit_injective n (z.trans (printedFinitePairDigit_anchor n hn).symm)
      rw [e,q.2,q'.2]
    · have ht := printedFinitePairDigit_lt n p
      let j : Fin (3*n-2) := ⟨printedFinitePairDigit n p-1,by omega⟩
      have jv : printedFinitePairDigit n p=j.1+1 := by dsimp [j]; omega
      have ex : ∃ t : PrintedPairSymbols (n : Ordinal.{u}),printedFinitePairDigit n t=j.1+1 := ⟨p,jv⟩
      have e := printedFinitePairDigit_injective n ((Classical.choose_spec ex).trans jv.symm)
      simpa only [read,dite_eq_left ex,e] using congrFun h j
  refine ⟨Finite.of_injective read inj,?_⟩
  calc
    Nat.card V ≤ Nat.card (Fin (3*n-2)→Bool) := Nat.card_le_card_of_injective read inj
    _ = 2^(3*n-2) := by simp [Nat.card_eq_fintype_card]

/-- A normalized test stands for both assignments in its color-swap
orbit, with no requirement that both colors be attained. -/
theorem printed_finite_pair_test_normalization (n : ℕ) (hn : 0<n)
    (q : PrintedPairSymbols (n : Ordinal.{u})→Bool) :
    ∃ f : PrintedPairSymbols (n : Ordinal.{u})→Bool,
      f (printedFinitePairTestAnchor n hn)=false ∧ (f=q ∨ f=fun p=>!(q p)) := by
  by_cases h : q (printedFinitePairTestAnchor n hn)=false
  · exact ⟨q,h,Or.inl rfl⟩
  · exact ⟨fun p=>!(q p),by simp [Bool.eq_true_of_not_eq_false h],Or.inr rfl⟩


private theorem printedAtMost_not_invariant {A : Type*} (q : A→Bool) (B : Set A)
    (d : ℕ) (h : PrintedAtMost d ((fun v=>!(q v)) '' B)) :
    PrintedAtMost d (q '' B) := by
  obtain ⟨t,ht,h⟩ := h
  refine ⟨t.image Bool.not,Finset.card_image_le.trans ht,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact Finset.mem_image.mpr ⟨!(q v),h ⟨v,hv,rfl⟩,Bool.not_not _⟩

/-- Testing those finitely many assignments is equivalent to testing
all Boolean assignments, for any spectrum. -/
theorem printed_finite_pair_test_only_normalized
    (n : ℕ) (hn : 0<n) (P : Set (Set (PrintedPairSymbols (n : Ordinal.{u})))) :
    (∀ q : PrintedPairSymbols (n : Ordinal.{u})→Bool,∃ A∈P,PrintedAtMost 1 (q '' A)) ↔
    ∀ q : PrintedPairSymbols (n : Ordinal.{u})→Bool,
      q (printedFinitePairTestAnchor n hn)=false→∃ A∈P,PrintedAtMost 1 (q '' A) := by
  constructor
  · exact fun H q _=>H q
  · intro H q
    obtain ⟨f,hf,e⟩ := printed_finite_pair_test_normalization n hn q
    obtain ⟨A,hA,ht⟩ := H f hf
    refine ⟨A,hA,?_⟩
    rcases e with e|e
    · exact e ▸ ht
    · rw [e] at ht
      exact printedAtMost_not_invariant q A 1 ht

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_test_4_5_2

#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_test_binary_4_5_2
#print axioms InvariantsUniversality.Chapter4.Interval.printed_finite_pair_test_count
#print axioms InvariantsUniversality.Chapter4.Interval.printed_finite_pair_test_normalization

#print axioms InvariantsUniversality.Chapter4.Interval.printed_finite_pair_test_only_normalized
