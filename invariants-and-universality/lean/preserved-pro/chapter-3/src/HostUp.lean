import IUGregoryActualPrintedFirstJumpLiteralScope

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs
open scoped Classical
noncomputable section

universe x g r w y
variable {X : Type x} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]

/-- All of the ordered maps must be constant on the same saturated Borel
domain. The value spaces can differ from one map to the next. -/
def OrderedHostArrow (E : Setoid X) (F : Setoid Z) : Prop :=
  ∀ {I : Type r} [Countable I] {W : I → Type w}
    [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)]
    (read : ∀ i, PairApart E → W i),
    (∀ i, Measurable (read i)) →
    (∀ i (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 → read i p = read i q) →
    ∃ (H : Set X) (f : Z → H), MeasurableSet H ∧
      (∀ a ∈ H, ∀ b, E.r a b → b ∈ H) ∧ Measurable f ∧
      (∀ a b, F.r a b ↔ E.r (f a).val (f b).val) ∧
      ∀ i (a b c d : H) (ab : ¬E.r a.val b.val) (cd : ¬E.r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩ = read i ⟨(c.val,d.val),cd⟩

def hostPairMap (E : Setoid X) (F : Setoid Z) (f : Z → X)
    (red : ∀ a b, F.r a b ↔ E.r (f a) (f b)) (p : PairApart F) : PairApart E :=
  ⟨(f p.val.1, f p.val.2), fun h => p.property ((red _ _).mpr h)⟩

theorem measurable_hostPairMap (E : Setoid X) (F : Setoid Z) {f : Z → X}
    (mf : Measurable f) (red : ∀ a b, F.r a b ↔ E.r (f a) (f b)) :
    Measurable (hostPairMap E F f red) :=
  (((mf.comp measurable_fst).prodMk (mf.comp measurable_snd)).comp measurable_subtype_coe).subtype_mk

/-- Enlarge the analytic image of a reduction. Each set of observed answers
is a subsingleton, possibly empty when the image has no inequivalent pair.
Only the forbidden relation is symmetrized. -/
theorem host_extend_ordered_copy [StandardBorelSpace X] [StandardBorelSpace Z]
    (E : Setoid X) (F : Setoid Z) (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (b : Z → X) (mb : Measurable b) (red : ∀ a c, F.r a c ↔ E.r (b a) (b c))
    {I : Type r} [Countable I] {W : I → Type w}
    [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)]
    (read : ∀ i, PairApart E → W i) (mr : ∀ i, Measurable (read i))
    (inv : ∀ i (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 → read i p = read i q)
    (mono : ∀ i (p q : PairApart F),
      read i (hostPairMap E F b red p) = read i (hostPairMap E F b red q)) :
    ∃ (H : Set X) (f : Z → H), MeasurableSet H ∧
      (∀ a ∈ H, ∀ b, E.r a b → b ∈ H) ∧ Measurable f ∧
      (∀ a b, F.r a b ↔ E.r (f a).val (f b).val) ∧
      ∀ i (a b c d : H) (ab : ¬E.r a.val b.val) (cd : ¬E.r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩ = read i ⟨(c.val,d.val),cd⟩ := by
  let _ := upgradeStandardBorel X
  let S (i : I) := range (read i ∘ hostPairMap E F b red)
  have ss (i : I) : (S i).Subsingleton := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact mono i p q
  let Dir (x y : X) := ∃ h : ¬E.r x y, ∃ i, read i ⟨(x,y),h⟩ ∉ S i
  let Bad (x y : X) := Dir x y ∨ Dir y x
  have mDir : MeasurableSet {p : X × X | Dir p.1 p.2} := by
    let U : Set (PairApart E) := {p | ∃ i, read i p ∉ S i}
    have hU : MeasurableSet U := by
      have eq : U = ⋃ i, {p : PairApart E | read i p ∉ S i} := by
        ext p
        simp only [U, mem_ofPred_eq, mem_iUnion]
      rw [eq]
      exact MeasurableSet.iUnion fun i => ((mr i) (ss i).countable.measurableSet).compl
    have m := (MeasurableEmbedding.subtype_coe mE.compl).measurableSet_image.mpr hU
    have eq : (Subtype.val : PairApart E → X × X) '' U = {p | Dir p.1 p.2} := by
      ext p
      constructor
      · rintro ⟨⟨q,h⟩,hq,rfl⟩
        exact ⟨h,hq⟩
      · rintro ⟨h,i,hi⟩
        exact ⟨⟨p,h⟩,⟨i,hi⟩,rfl⟩
    exact eq ▸ m
  have mBad : MeasurableSet {p : X × X | Bad p.1 p.2} :=
    mDir.union (mDir.preimage measurable_swap)
  have move (x x' y y' : X) (h : E.r x x') (k : E.r y y') (d : Dir x y) : Dir x' y' := by
    obtain ⟨ne,i,hi⟩ := d
    have ne' : ¬E.r x' y' := fun q => ne (E.trans h (E.trans q (E.symm k)))
    refine ⟨ne',i,fun hit => hi ?_⟩
    rw [inv i ⟨(x,y),ne⟩ ⟨(x',y'),ne'⟩ h k]
    exact hit
  have dirInv (x x' y y' : X) (h : E.r x x') (k : E.r y y') : Dir x y ↔ Dir x' y' :=
    ⟨move _ _ _ _ h k, move _ _ _ _ (E.symm h) (E.symm k)⟩
  have hA : AnalyticSet (range b) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mb
  have freeDir (s t : Z) : ¬Dir (b s) (b t) := by
    rintro ⟨h,i,hi⟩
    exact hi ⟨⟨(s,t), fun e => h ((red _ _).mp e)⟩, rfl⟩
  have free : ∀ a ∈ range b, ∀ c ∈ range b, ¬Bad a c := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ (h | h)
    · exact freeDir s t h
    · exact freeDir t s h
  obtain ⟨H,mH,contains,sat,noBad⟩ := actual_invariantAnalytic_pairAvoidance_borel_hull
    E mE Bad mBad Or.symm
    (fun x x' y y' h k => or_congr (dirInv x x' y y' h k) (dirInv y y' x x' k h))
    (range b) hA free
  let f (z : Z) : H := ⟨b z, contains (mem_range_self _)⟩
  refine ⟨H,f,mH,sat,mb.subtype_mk,red,?_⟩
  intro i a c d e ac de
  have member (p q : H) (h : ¬E.r p.val q.val) : read i ⟨(p.val,q.val),h⟩ ∈ S i := by
    by_contra outside
    exact noBad _ p.property _ q.property (Or.inl ⟨h,i,outside⟩)
  exact ss i (member _ _ ac) (member _ _ de)

/-- Upward preservation in the host for the simultaneous ordered assertion. -/
theorem OrderedHostArrow.up [StandardBorelSpace X] [StandardBorelSpace Z]
    {Y : Type y} [MeasurableSpace Y] (E : Setoid X) (D : Setoid Y) (F : Setoid Z)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (j : Y → X) (mj : Measurable j) (hj : ∀ a b, D.r a b ↔ E.r (j a) (j b))
    (h : OrderedHostArrow.{y,g,r,w} D F) : OrderedHostArrow.{x,g,r,w} E F := by
  intro I _ W _ _ read mr inv
  let lift := hostPairMap E D j hj
  have ml : Measurable lift := measurable_hostPairMap E D mj hj
  obtain ⟨K, g, _, _, mg, rg, mono⟩ := h (fun i => read i ∘ lift) (fun i => (mr i).comp ml)
    (fun i p q a b => inv i (lift p) (lift q) ((hj _ _).mp a) ((hj _ _).mp b))
  refine host_extend_ordered_copy E F mE (fun z => j (g z).val)
    (mj.comp (measurable_subtype_coe.comp mg)) (fun s t => (rg s t).trans (hj _ _)) read mr inv ?_
  intro i p q
  exact mono i (g p.val.1) (g p.val.2) (g q.val.1) (g q.val.2)
    (fun h => p.property ((rg _ _).mpr h)) (fun h => q.property ((rg _ _).mpr h))

/-- Downward preservation in the target keeps the same homogeneous domain. -/
theorem OrderedHostArrow.down {Y : Type y} [MeasurableSpace Y]
    (E : Setoid X) (D : Setoid Y) (F : Setoid Z)
    (j : Z → Y) (mj : Measurable j) (hj : ∀ a b, F.r a b ↔ D.r (j a) (j b))
    (h : OrderedHostArrow.{x,y,r,w} E D) : OrderedHostArrow.{x,g,r,w} E F := by
  intro I _ W _ _ read mr inv
  obtain ⟨K, g, mK, sat, mg, rg, mono⟩ := h read mr inv
  exact ⟨K, g ∘ j, mK, sat, mg.comp mj, fun s t => (hj s t).trans (rg _ _), mono⟩

/-- A single binary read recovers the symmetric two-color arrow, including
the case that the homogeneous domain contains no pair of distinct classes. -/
theorem orderedHostArrow_to_arrow (E : Setoid X) (F : Setoid Z)
    (h : OrderedHostArrow.{x,g,r,w} E F) : BorelHostArrow E F := by
  intro col mCol _ inv
  let read (p : PairApart E) : Bool := decide (col p.val.1 p.val.2)
  have mr : Measurable read := by
    have m : MeasurableSet {p : PairApart E | col p.val.1 p.val.2} :=
      mCol.preimage measurable_subtype_coe
    refine measurable_to_countable' fun b => ?_
    change MeasurableSet {p | read p = b}
    cases b with
    | false =>
      simp only [read, decide_eq_false_iff_not]
      exact m.compl
    | true =>
      simp only [read, decide_eq_true_eq]
      exact m
  have mi (p q : PairApart E) (h₁ : E.r p.val.1 q.val.1)
      (h₂ : E.r p.val.2 q.val.2) : read p = read q :=
    congrArg (fun s : Prop => decide s) (propext (inv _ _ _ _ h₁ h₂))
  let _ : DiscreteMeasurableSpace (ULift.{w} Bool) :=
    ⟨fun s => (show MeasurableSet (ULift.up ⁻¹' s) from .of_discrete)⟩
  obtain ⟨K,g,mK,_,mg,rg,all⟩ := h (I:=PUnit.{r+1}) (W:=fun _ => ULift.{w} Bool)
    (fun _ => ULift.up ∘ read) (fun _ => measurable_up.comp mr)
    (fun _ p q h₁ h₂ => congrArg ULift.up (mi p q h₁ h₂))
  refine ⟨K,mK,?_,Subtype.val ∘ g,measurable_subtype_coe.comp mg,fun x => (g x).property,rg⟩
  by_cases yes : ∃ a ∈ K, ∃ b ∈ K, ¬E.r a b ∧ col a b
  · right
    obtain ⟨a,ha,b,hb,ne,hit⟩ := yes
    intro x hx y hy nxy
    have eq := congrArg ULift.down (all PUnit.unit ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨b,hb⟩ nxy ne)
    exact of_decide_eq_true (eq.trans (decide_eq_true hit))
  · left
    intro x hx y hy nxy cxy
    exact yes ⟨x,hx,y,hy,nxy,cxy⟩

section FirstJump
variable [StandardBorelSpace X] [StandardBorelSpace Z]
  (E : Setoid X) (F : Setoid Z)
  (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
  (mF : MeasurableSet {p : Z × Z | F.r p.1 p.2})
  (below : PrintedInjectiveFirstJumpReduction F) (pin : PrintedFirstJumpGroundPinned F)
  (j : InjectiveFirstJumpList → X) (mj : Measurable j)
  (hj : ∀ a b, injectiveFirstJumpSetoid.r a b ↔ E.r (j a) (j b))

include mE mF below pin mj hj

theorem host_up_ordered : OrderedHostArrow.{x,g,r,w} E F := by
  have arrow := (printed_firstJump_equivalences_actual F mF).1.mpr ⟨below, pin⟩
  apply OrderedHostArrow.up E injectiveFirstJumpSetoid F mE j mj hj
  intro I _ W _ _ read mr inv
  exact actual_printedFirstJump_arrow_to_all_ordered_reads F mF arrow read mr inv

theorem host_up_arrow : BorelHostArrow E F :=
  orderedHostArrow_to_arrow E F (host_up_ordered.{x,g,0,0} E F mE mF below pin j mj hj)

end FirstJump
end
end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.host_up_ordered
#print axioms InvariantsUniversality.HomogeneousHost.host_up_arrow
