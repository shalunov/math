import IUOrdinalConditionalSpine
import IUInstantiatedPrintedIntervalTheorem
import IUPrintedInjectivePrefixTail
import IUPrintedSimultaneousAttainment

universe u v w z

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Order Ordinal Filter Topology MeasureTheory Function
open Chapter4.Interval
noncomputable section
set_option linter.unusedSectionVars false

abbrev ActualDiagram {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) :=
  Diagram (printedDiagramSpec M.schedule)

abbrev ActualPrefix {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) :=
  Prefix (printedDiagramSpec M.schedule)

theorem actualPrefixChain {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) :
    Chapter1.PrefixChain a (ActualPrefix M) := by
  refine ⟨fun _ _ r hr => (not_lt_zero hr).elim,?_,?_⟩
  · intro s t hst _ x y h r hr
    exact h r (hr.trans_le hst)
  · intro t ht _ x y
    constructor
    · intro h s hs r hr
      exact h r (hr.trans hs)
    · intro h r hr
      exact h (Order.succ r.1) (ht.succ_lt hr) r (Order.lt_succ _)

theorem actualClassMaximum {a : Ordinal.{u}} (hc : Countable (Iio a))
    (M : InstantiatedPrintedIntervalTheorem a) (s t : Ordinal.{u}) (ht : t≤a) :
    Chapter1.ClassMaximum (ActualPrefix M s) (ActualPrefix M t)
      (IntervalCode M.L (Chapter1.tail t s)).rel := by
  let D := printedDiagramSpec M.schedule
  let b := prefixEquivalence M.L hc D s
  constructor
  · intro x
    obtain ⟨f,hf,he⟩ := M.upper s t ht x
    let e (y : Chapter1.pointClass (ActualPrefix M s) x) : PrefixClass D s x :=
      ⟨y.val,b.symm y.2⟩
    exact ⟨f ∘ e,hf.comp measurable_subtype_coe.subtype_mk,fun y z => he (e y) (e z)⟩
  · rcases lt_or_ge s t with hs | hs
    · let x := globallyDistinctDiagram D
      have hG : goodAnchoring D s x :=
        goodAnchoring_of_distinctRawPrefix M.L hc D x (fun r _ => distinctEntry_injective (D.shape r))
      have h := (M.interval s t x hG hs ht).1
      rw [Chapter1.tail,IntervalCode,ite_eq_right (Ordinal.sub_ne_zero_iff_lt.mpr hs)]
      obtain ⟨f,hf,he,_⟩ := h
      let e (y : PrefixClass D s x) : Chapter1.pointClass (ActualPrefix M s) x := ⟨y.val,b.symm y.2⟩
      exact ⟨x,e ∘ f,measurable_subtype_coe.subtype_mk.comp hf,fun y z => he y z⟩
    · have he : Chapter1.tail t s = 0 := Ordinal.sub_eq_zero_iff_le.mpr hs
      rw [he,IntervalCode,ite_eq_left rfl]
      let x := diagramDefault D
      let e : Chapter1.pointClass (ActualPrefix M s) x :=
        ⟨x,(prefixEquivalence M.L hc D s).refl x⟩
      refine ⟨x,fun _ => e,measurable_const,fun _ _ => ?_⟩
      exact ⟨fun _ => (prefixEquivalence M.L hc D t).refl x,fun _ => trivial⟩

theorem actualDiagramBorel {a : Ordinal.{u}} (hc : Countable (Iio a))
    (M : InstantiatedPrintedIntervalTheorem a) : BorelSpace (ActualDiagram M) := by
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec M.schedule
  let _ (r : Rank a) : BorelSpace (D.shape r).Entry := by
    cases h : D.shape r <;> infer_instance
  let _ (r : Rank a) : PolishSpace (D.shape r).Entry := shapeEntryPolish (D.shape r)
  exact inferInstanceAs (BorelSpace (∀ r : Rank a, ℕ→(D.shape r).Entry))

/-- Exactly the one paired-canonization consequence used downstream.
    This definition is an explicit pending interface, not an axiom. -/
def ActualAnalyticCanonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (ι : Type v) : Prop :=
  ∀ K : ι → Chapter1.Relation (ActualDiagram M),
    Chapter1.AnalyticCoarsenings (ActualPrefix M a) K →
    ∃ (g : ActualDiagram M → ActualDiagram M) (j : ι → Ordinal.{u}),
      Measurable g ∧ (∀ i,j i≤a) ∧
      (∀ x y,ActualPrefix M a x y ↔ ActualPrefix M a (g x) (g y)) ∧
      (∀ i x y,K i (g x) (g y) ↔ ActualPrefix M (j i) x y)

/-- Pending prior FS strictness, exactly at the countable positive heights
    needed here. The I₀ guard is separated below. -/
def FSStrictBelow {a : Ordinal.{u}} (L : LadderSystem.{u}) : Prop :=
  ∀ ⦃s t : Ordinal.{u}⦄, 0<s → s<t → t≤a →
    ¬ Chapter1.Reduces (FS L t).rel (FS L s).rel

/-- The printed admissibility includes every original rule with an independent
    target space and no cardinal restriction on the rule set. -/
def CutAdmissible {a : Ordinal.{u}} {ι : Type v} {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] (L : LadderSystem.{u})
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (j : ι → Ordinal.{u}) : Prop :=
  Chapter1.intervalAdmissible a S T (fun r h => Chapter1.Reduces (IntervalCode L h).rel (Q r)) j

def ResidualCut (a : Ordinal.{u}) {ι : Type v} {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] (L : LadderSystem.{u})
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (U : Set ι) : Ordinal.{u} :=
  Chapter1.minResidual (CutAdmissible (a:=a) L S T Q) a U

theorem trivialInterval_reduces {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (Q : ∀ r, Chapter1.Relation (Y r))
    (hQ : ∀ r y,Q r y y) (r : ρ) :
    Chapter1.Reduces (IntervalCode L 0).rel (Q r) := by
  let y := Classical.choice (inferInstance : Nonempty (Y r))
  rw [IntervalCode, ite_eq_left rfl]
  exact ⟨fun _ => y,measurable_const,fun _ _ => ⟨fun _ => hQ r y,fun _ => trivial⟩⟩

theorem cutAdmissible_zero {a : Ordinal.{u}} {ι : Type v} {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    (hQ : ∀ r y,Q r y y) :
    CutAdmissible (a:=a) L S T Q (fun _ => 0) := by
  refine ⟨fun _ => zero_le,fun r => ?_⟩
  change Chapter1.Reduces (IntervalCode L (Chapter1.tail
    (Chapter1.cut (fun _ : ι => 0) (T r)) (Chapter1.cut (fun _ : ι => 0) (S r)))).rel (Q r)
  rw [Chapter1.tail,show Chapter1.cut (fun _ : ι => (0 : Ordinal.{u})) (T r)=0 from Chapter1.cut_zero (T r),
    show Chapter1.cut (fun _ : ι => (0 : Ordinal.{u})) (S r)=0 from Chapter1.cut_zero (S r),Ordinal.sub_self]
  exact trivialInterval_reduces L Q hQ r

theorem residualCut_le_height {a : Ordinal.{u}} {ι : Type v} {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    (hQ : ∀ r y,Q r y y) (U : Set ι) : ResidualCut a L S T Q U≤a := by
  exact (Chapter1.minResidual_le (cutAdmissible_zero (a:=a) L S T Q hQ) a U).trans
    (Ordinal.sub_le_self _ _)
section Conditional
variable {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
variable {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type z}
variable [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
variable [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
variable (E : Chapter1.Relation X)
variable (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y,Q r y y)

include ha in
theorem fs_to_actual_prefix :
    Chapter1.Reduces (FS M.L a).rel (ActualPrefix M a) := (M.initial a ha le_rfl).1

include ha in
theorem actual_prefix_to_fs :
    Chapter1.Reduces (ActualPrefix M a) (FS M.L a).rel := (M.initial a ha le_rfl).2

theorem cutAdmissible_eq_bank :
    CutAdmissible (a:=a) M.L S T Q =
      Chapter1.intervalAdmissible a S T (BankSharpness.allowedLengths M.L a Q) := by
  funext j
  apply propext
  constructor
  · intro hj
    refine ⟨hj.1,fun r => ⟨?_,hj.2 r⟩⟩
    exact (Ordinal.sub_le_self _ _).trans (Chapter1.cut_le_height hj.1 (T r))
  · intro hj
    exact ⟨hj.1,fun r => (hj.2 r).2⟩

include hc ha hQ in
/-- Actual sharp Borel witness half, without paired canonization or FS strictness. -/
theorem actual_conditional_upper
    (hback : Chapter1.Reduces E (FS M.L a).rel) (U : Set ι) :
    ∃ K : ι → Chapter1.Relation X,
      Chapter1.AnalyticCoarsenings E K ∧
      (∀ i,MeasurableSet {p : X×X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ x, Chapter1.Reduces (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
        (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel := by
  let h := BankSharpness.conditionalRestrictionsBorelSharpness M.L a hc ha E S T Q hQ hback U
  obtain ⟨K,hK,hRule,hUpper⟩ := h
  have hb : ∀ i,MeasurableSet {p : X×X | K i p.1 p.2} := fun i => (hK i).2.2
  refine ⟨K,⟨fun i => (hb i).analyticSet,fun i => (hK i).1,fun i => (hK i).2.1⟩,hb,hRule,?_⟩
  unfold ResidualCut
  rw [cutAdmissible_eq_bank M S T Q]
  exact hUpper

include hc ha in
/-- The pointwise class lower conclusion uses the exact outstanding paired
    canonization consequence, but is independent of hierarchy strictness. -/
theorem actual_conditional_lower_of_canonization
    (hcan : ActualAnalyticCanonization M ι)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (U : Set ι)
    (K : ι → Chapter1.Relation X) (hK : Chapter1.AnalyticCoarsenings E K)
    (hRule : Chapter1.satisfiesKernelRules S T Q K) :
    ∃ x, Chapter1.Reduces (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel
      (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x)) := by
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec M.schedule
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let P := ActualPrefix M
  obtain ⟨r,hr,he⟩ := (actual_prefix_to_fs ha M).trans hfwd
  let L := M.L
  have hPulled := Chapter1.pull_analytic_coarsenings hK hr he
  obtain ⟨g,j,mg,hj,hg,heK⟩ := hcan _ hPulled
  let f : ActualDiagram M → X := r ∘ g
  have mf : Measurable f := hr.comp mg
  have fE : ∀ x y,P a x y ↔ E (f x) (f y) := fun x y => (hg x y).trans (he (g x) (g y))
  have fK : ∀ i x y,K i (f x) (f y) ↔ P (j i) x y := heK
  let I := fun k => IntervalCode L k
  have hA : CutAdmissible (a:=a) L S T Q j := by
    refine ⟨hj,fun r₀ => ?_⟩
    exact (Chapter1.restrictionToAClass (actualPrefixChain M) hj mf fE fK
      (S r₀) (T r₀) (I (Chapter1.tail (Chapter1.cut j (T r₀)) (Chapter1.cut j (S r₀)))).rel
      (I (Chapter1.tail a (Chapter1.cut j (S r₀)))).rel (Q r₀)
      (actualClassMaximum hc M _ _ (Chapter1.cut_le_height hj (T r₀)))
      (actualClassMaximum hc M _ _ le_rfl)).2.1 (hRule r₀)
  have mx := actualClassMaximum hc M (Chapter1.cut j U) a le_rfl
  obtain ⟨x,hx⟩ := (Chapter1.restrictionToAClass (actualPrefixChain M) hj mf fE fK U U
    (I (Chapter1.tail (Chapter1.cut j U) (Chapter1.cut j U))).rel
    (I (Chapter1.tail a (Chapter1.cut j U))).rel E
    (actualClassMaximum hc M _ _ (Chapter1.cut_le_height hj U)) mx).2.2.1
  have hD : ResidualCut a L S T Q U≤ Chapter1.tail a (Chapter1.cut j U) :=
    Chapter1.minResidual_le hA a U
  refine ⟨x,?_⟩
  have hm : Chapter1.Reduces (I (ResidualCut a L S T Q U)).rel
      (I (Chapter1.tail a (Chapter1.cut j U))).rel :=
    intervalCodeMono L (countableOrdinalDown hc (Ordinal.sub_le_self _ _)) hD
  exact hm.trans hx

include hc ha hQ in
theorem forced_in_conditional_class_iff_of_canonization
    {F : Type*} [MeasurableSpace F] (RF : Chapter1.Relation F)
    (hcan : ActualAnalyticCanonization M ι)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (hback : Chapter1.Reduces E (FS M.L a).rel)
    (U : Set ι) :
    (∀ K : ι → Chapter1.Relation X, Chapter1.AnalyticCoarsenings E K →
      Chapter1.satisfiesKernelRules S T Q K →
      ∃ x, Chapter1.Reduces RF (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))) ↔
    Chapter1.Reduces RF (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel := by
  apply Chapter1.forcing_from_sharp_bounds E RF _ S T Q (Chapter1.AnalyticCoarsenings E) U
  · exact actual_conditional_lower_of_canonization hc ha M E S T Q hcan hfwd U
  · obtain ⟨K,hK,_,hRule,hMax⟩ := actual_conditional_upper hc ha M E S T Q hQ hback U
    exact ⟨K,hK,hRule,hMax⟩

end Conditional

section Arithmetic
theorem positiveFS_not_reduces_trivial (L : LadderSystem.{u}) {t : Ordinal.{u}}
    (hc : Countable (Iio t)) :
    ¬ Chapter1.Reduces (FS L t).rel Trivial.rel := by
  intro h
  have h0 : Chapter1.Reduces (FS L 0).rel (FS L t).rel := fsMono L t hc 0 zero_le
  have h' := h0.trans h
  rw [fs_zero] at h'
  obtain ⟨f,_,h⟩ := h'
  have he : (fun _ : ℕ => false) = (fun _ : ℕ => true) :=
    (h (fun _ => false) (fun _ => true)).2 trivial
  exact Bool.false_ne_true (congrFun he 0)

theorem positiveFS_reduces_interval_iff {a b d : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (str : FSStrictBelow (a:=a) L)
    (hb₀ : 0<b) (hb : b≤a) (hd : d≤a) :
    Chapter1.Reduces (FS L b).rel (IntervalCode L d).rel ↔ b≤d := by
  constructor
  · intro h
    rcases le_or_gt b d with hd' | hd'
    · exact hd'
    by_cases hdz : d=0
    · rw [hdz,IntervalCode,ite_eq_left rfl] at h
      exact (positiveFS_not_reduces_trivial L (countableOrdinalDown hc hb) h).elim
    · rw [IntervalCode,ite_eq_right hdz] at h
      exact (str (pos_iff_ne_zero.mpr hdz) hd' hb h).elim
  · intro h
    have hdz := (ne_of_gt (hb₀.trans_le h))
    rw [IntervalCode,ite_eq_right hdz]
    exact fsMono L d (countableOrdinalDown hc hd) b h

def badCutThreshold (a b : Ordinal.{u}) : Ordinal.{u} :=
  sInf {j | j≤a ∧ a<j+b}

theorem badCutThreshold_mem {a b : Ordinal.{u}} (hb : 0<b) :
    badCutThreshold a b≤a ∧ a<badCutThreshold a b+b := by
  show badCutThreshold a b ∈ {j | j≤a ∧ a<j+b}
  exact csInf_mem ⟨a,le_rfl,by simpa only [add_zero] using add_lt_add_right hb a⟩

theorem badCutThreshold_iff {a b j : Ordinal.{u}} (hb : 0<b) (hj : j≤a) :
    badCutThreshold a b≤j ↔ a<j+b := by
  constructor
  · intro h
    exact (badCutThreshold_mem (a:=a) hb).2.trans_le (add_le_add_left h b)
  · intro h
    exact csInf_le (OrderBot.bddBelow _) ⟨hj,h⟩

theorem badCutThreshold_pos {a b : Ordinal.{u}} (hb : 0<b) (hba : b≤a) :
    0<badCutThreshold a b := by
  apply lt_of_le_of_ne zero_le
  intro h
  have h' := (badCutThreshold_mem (a:=a) hb).2
  rw [← h,zero_add] at h'
  exact h'.not_ge hba

theorem lastThreshold_is_leading_power {a : Ordinal.{u}} (ha : 0<a) :
    badCutThreshold a a = ω ^ Ordinal.log ω a := by
  let q := ω ^ Ordinal.log ω a
  have hq : q≤a := Ordinal.opow_log_le_self ω ha.ne'
  have hl := Ordinal.isLeast_sub_lt_omega0_opow_log ha.ne'
  apply le_antisymm
  · apply (badCutThreshold_iff ha hq).mpr
    exact lt_of_not_ge fun h => hl.1.not_ge ((Chapter1.tail_contains_iff hq).mpr h)
  · apply hl.2
    exact lt_of_not_ge fun h => (badCutThreshold_mem (a:=a) ha).2.not_ge
      ((Chapter1.tail_contains_iff (badCutThreshold_mem (a:=a) ha).1).mp h)

theorem conditional_positive_target_arithmetic
    {a : Ordinal.{u}} {ι : Type v} {ρ : Type w} {Y : ρ → Type z}
    [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (str : FSStrictBelow (a:=a) L)
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y,Q r y y)
    (U : Set ι) (b : Ordinal.{u}) (hb₀ : 0<b) (hb : b≤a) :
    Chapter1.Reduces (FS L b).rel (IntervalCode L (ResidualCut a L S T Q U)).rel ↔
      ∀ j, CutAdmissible (a:=a) L S T Q j → Chapter1.cut j U+b≤a := by
  rw [positiveFS_reduces_interval_iff L hc str hb₀ hb (residualCut_le_height L S T Q hQ U)]
  exact Chapter1.minResidual_threshold ⟨_,cutAdmissible_zero (a:=a) L S T Q hQ⟩
    (fun _ h => h.1) U
end Arithmetic

section OneTarget
variable {a : Ordinal.{u}} (L : LadderSystem.{u})
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (E : Chapter1.Relation X) (R : Chapter1.Relation Y)

def Homomorphism (f : X→Y) : Prop := Measurable f ∧ ∀ x y,E x y → R (f x) (f y)

def Kernel (f : X→Y) : Chapter1.Relation X := fun x y => R (f x) (f y)

def AllHomomorphismsForce {F : Type*} [MeasurableSpace F] (RF : Chapter1.Relation F) : Prop :=
  ∀ f : X→Y, Homomorphism E R f →
    ∃ x, Chapter1.Reduces RF (Chapter1.restrictRel E (Chapter1.pointClass (Kernel R f) x))

def TargetResidual (a : Ordinal.{u}) : Ordinal.{u} :=
  sInf (Chapter1.tail a '' {j | j≤a ∧ Chapter1.Reduces (IntervalCode L j).rel R})

def oneBefore (_ : Unit) : Set Unit := ∅
def oneAfter (_ : Unit) : Set Unit := univ

theorem singletonCut (j : Unit→Ordinal.{u}) : Chapter1.cut j univ = j () := by
  have he : j '' (univ : Set Unit)={j ()} := by
    ext t
    constructor
    · rintro ⟨x,_,rfl⟩
      cases x
      exact mem_singleton _
    · intro h
      rw [mem_singleton_iff] at h
      exact ⟨(),trivial,h.symm⟩
  rw [Chapter1.cut,he,csSup_singleton]

theorem one_target_residual_eq (a : Ordinal.{u}) :
    ResidualCut a L oneBefore oneAfter (fun _ => R) univ = TargetResidual L R a := by
  unfold ResidualCut TargetResidual Chapter1.minResidual
  congr 1
  ext d
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨j (),⟨hj.1 (),?_⟩,(congrArg (Chapter1.tail a) (singletonCut j)).symm⟩
    have he := hj.2 ()
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut j univ) (Chapter1.cut j ∅))).rel R at he
    rw [singletonCut,show Chapter1.cut j ∅=(0 : Ordinal.{u}) from Chapter1.cut_empty j,
      Chapter1.tail,Ordinal.sub_zero] at he
    exact he
  · rintro ⟨j,⟨hj,hR⟩,rfl⟩
    let k : Unit→Ordinal.{u} := fun _ => j
    refine ⟨k,⟨fun _ => hj,fun _ => ?_⟩,congrArg (Chapter1.tail a) (singletonCut k)⟩
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut k univ) (Chapter1.cut k ∅))).rel R
    rw [singletonCut,show Chapter1.cut k ∅=(0 : Ordinal.{u}) from Chapter1.cut_empty k,
      Chapter1.tail,Ordinal.sub_zero]
    exact hR

theorem singletonJoint (K : Unit→Chapter1.Relation X) :
    Chapter1.joint K univ = K () := by
  funext x y
  apply propext
  exact ⟨fun h => h () trivial,fun h i _ => by cases i; exact h⟩

theorem oneRule_of_global (K : Unit→Chapter1.Relation X)
    (h : Chapter1.Reduces (K ()) R) :
    Chapter1.satisfiesKernelRules oneBefore oneAfter (fun _ => R) K := by
  obtain ⟨f,hf,he⟩ := h
  intro r x
  change Chapter1.Reduces (Chapter1.restrictRel (Chapter1.joint K univ) _) R
  rw [singletonJoint]
  exact ⟨f ∘ Subtype.val,hf.comp measurable_subtype_coe,fun y z => he y.val z.val⟩

theorem global_of_oneRule [Nonempty X] (K : Unit→Chapter1.Relation X)
    (h : Chapter1.satisfiesKernelRules oneBefore oneAfter (fun _ => R) K) :
    Chapter1.Reduces (K ()) R := by
  have he := h () (Classical.choice ‹Nonempty X›)
  change Chapter1.Reduces (Chapter1.restrictRel (Chapter1.joint K univ)
    (Chapter1.pointClass (Chapter1.joint K ∅) (Classical.choice ‹Nonempty X›))) R at he
  rw [singletonJoint] at he
  obtain ⟨f,hf,hr⟩ := he
  let e (x : X) : Chapter1.pointClass (Chapter1.joint K ∅) (Classical.choice ‹Nonempty X›) :=
    ⟨x,fun _ hi => False.elim hi⟩
  exact ⟨f ∘ e,hf.comp measurable_id.subtype_mk,fun y z => hr (e y) (e z)⟩

theorem targetResidual_nonempty [Nonempty Y] (hR : ∀ y,R y y) (a : Ordinal.{u}) :
    (Chapter1.tail a '' {j | j≤a ∧ Chapter1.Reduces (IntervalCode L j).rel R}).Nonempty := by
  exact ⟨_,0,⟨zero_le,trivialInterval_reduces L (fun _ : Unit => R) (fun _ => hR) ()⟩,rfl⟩

theorem targetResidual_le_height [Nonempty Y] (hR : ∀ y,R y y) (a : Ordinal.{u}) :
    TargetResidual L R a≤a := by
  obtain ⟨j,hj,he⟩ := csInf_mem (targetResidual_nonempty L R hR a)
  unfold TargetResidual
  rw [← he]
  exact Ordinal.sub_le_self _ _

theorem targetResidual_threshold [Nonempty Y] (hR : ∀ y,R y y) {a b : Ordinal.{u}} (_hb : 0<b) :
    b≤TargetResidual L R a ↔
      ∀ j≤a, Chapter1.Reduces (IntervalCode L j).rel R → j+b≤a := by
  constructor
  · intro h j hj hr
    apply (Chapter1.tail_contains_iff hj).mp
    exact h.trans (csInf_le (OrderBot.bddBelow _) ⟨j,⟨hj,hr⟩,rfl⟩)
  · intro h
    obtain ⟨j,⟨hj,hr⟩,he⟩ := csInf_mem (targetResidual_nonempty L R hR a)
    unfold TargetResidual
    rw [← he]
    exact (Chapter1.tail_contains_iff hj).mpr (h j hj hr)

theorem target_threshold_excluded [Nonempty Y] (hR : ∀ y,R y y) {a b : Ordinal.{u}}
    (hc : Countable (Iio a)) (hb : 0<b) (hba : b≤a) :
    b≤TargetResidual L R a ↔ ¬ Chapter1.Reduces (FS L (badCutThreshold a b)).rel R := by
  have ht := badCutThreshold_mem (a:=a) hb
  have ht₀ : badCutThreshold a b≠0 := (badCutThreshold_pos (a:=a) hb hba).ne'
  rw [targetResidual_threshold L R hR hb]
  constructor
  · intro h hR'
    apply ht.2.not_ge
    apply h _ ht.1
    rw [IntervalCode,ite_eq_right ht₀]
    exact hR'
  · intro h j hj hr
    by_contra! hb'
    apply h
    have hu : Chapter1.Reduces (IntervalCode L (badCutThreshold a b)).rel (IntervalCode L j).rel :=
      intervalCodeMono L (countableOrdinalDown hc hj) ((badCutThreshold_iff hb hj).mpr hb')
    have h' := hu.trans hr
    rw [IntervalCode,ite_eq_right ht₀] at h'
    exact h'

end OneTarget

section OneTargetExact
variable {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
variable (M : InstantiatedPrintedIntervalTheorem a)
variable {X Y : Type*} [Nonempty X] [Nonempty Y]
variable [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y]
variable (E : Chapter1.Relation X) (R : Chapter1.Relation Y)
variable (hEqR : Equivalence R)
variable (hR : AnalyticSet {p : Y×Y | R p.1 p.2})

include hEqR hR in
theorem actual_homomorphism_kernel_analytic (f : X→Y) (hf : Homomorphism E R f) :
    Chapter1.AnalyticCoarsenings E (fun _ : Unit => Kernel R f) := by
  refine ⟨fun _ => ?_,fun _ => ?_, fun _ => hf.2⟩
  · exact Chapter1.analytic_preimage_measurable hR (hf.1.prodMap hf.1)
  · exact ⟨fun x => hEqR.refl (f x),fun h => hEqR.symm h,fun h h' => hEqR.trans h h'⟩

include hc ha hEqR in
/-- One actual Borel homomorphism witnessing the sharp upper fiber degree.
    Does not depend on paired canonization or strictness. -/
theorem actual_one_target_upper
    (hback : Chapter1.Reduces E (FS M.L a).rel) :
    ∃ f : X→Y, Homomorphism E R f ∧
      ∀ x, Chapter1.Reduces (Chapter1.restrictRel E (Chapter1.pointClass (Kernel R f) x))
        (IntervalCode M.L (TargetResidual M.L R a)).rel := by
  obtain ⟨K,hK,_,hRule,hBound⟩ := actual_conditional_upper hc ha M E
    oneBefore oneAfter (fun _ => R) (fun _ => hEqR.refl) hback univ
  have hBound' : ∀ x, Chapter1.Reduces (Chapter1.restrictRel E (Chapter1.pointClass (K ()) x))
    (IntervalCode M.L (TargetResidual M.L R a)).rel := by
    rw [← one_target_residual_eq M.L R a,← singletonJoint K]
    exact hBound
  obtain ⟨f,mf,hf⟩ := global_of_oneRule R K hRule
  have hker : Kernel R f = K () :=
    funext fun x => funext fun y => propext (hf x y).symm
  exact ⟨f,⟨mf,fun x y h => (hf x y).mp (hK.coarser () x y h)⟩,hker.symm ▸ hBound'⟩

include hc ha hEqR hR in
/-- Lower fiber direction using only the still-pending actual canonization,
    not hierarchy strictness or any regularity assumption on the target. -/
theorem actual_one_target_lower_of_canonization
    (hcan : ActualAnalyticCanonization M Unit)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) :
    AllHomomorphismsForce E R (IntervalCode M.L (TargetResidual M.L R a)).rel := by
  intro f hf
  let K : Unit→Chapter1.Relation X := fun _ => Kernel R f
  have hK := actual_homomorphism_kernel_analytic E R hEqR hR f hf
  have hRule : Chapter1.satisfiesKernelRules oneBefore oneAfter (fun _ => R) K :=
    oneRule_of_global R K ⟨f,hf.1,fun _ _ => Iff.rfl⟩
  have H := actual_conditional_lower_of_canonization hc ha M E oneBefore oneAfter
    (fun _ => R) hcan hfwd univ K hK hRule
  rw [one_target_residual_eq M.L R a,singletonJoint K] at H
  exact H

include hc ha hEqR hR in
theorem all_forced_targets_iff_of_canonization
    {F : Type*} [MeasurableSpace F] (RF : Chapter1.Relation F)
    (hcan : ActualAnalyticCanonization M Unit)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (hback : Chapter1.Reduces E (FS M.L a).rel) :
    AllHomomorphismsForce E R RF ↔
      Chapter1.Reduces RF (IntervalCode M.L (TargetResidual M.L R a)).rel := by
  constructor
  · intro h
    obtain ⟨f,hf,hUpper⟩ := actual_one_target_upper hc ha M E R hEqR hback
    obtain ⟨x,hx⟩ := h f hf
    exact hx.trans (hUpper x)
  · intro h f hf
    obtain ⟨x,hx⟩ := actual_one_target_lower_of_canonization hc ha M E R hEqR hR hcan hfwd f hf
    exact ⟨x,h.trans hx⟩

include hc ha hEqR hR in
theorem positive_forced_target_iff_of_canonization_and_strictness
    (hcan : ActualAnalyticCanonization M Unit) (str : FSStrictBelow (a:=a) M.L)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (hback : Chapter1.Reduces E (FS M.L a).rel)
    (b : Ordinal.{u}) (hb₀ : 0<b) (hb : b≤a) :
    AllHomomorphismsForce E R (FS M.L b).rel ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel R := by
  rw [all_forced_targets_iff_of_canonization hc ha M E R hEqR hR _ hcan hfwd hback,
    positiveFS_reduces_interval_iff M.L hc str hb₀ hb (targetResidual_le_height M.L R hEqR.refl a)]
  exact target_threshold_excluded M.L R hEqR.refl hc hb₀ hb

include hc ha hEqR hR in
theorem prime_to_iff_leading_power_of_canonization_and_strictness
    (hcan : ActualAnalyticCanonization M Unit) (str : FSStrictBelow (a:=a) M.L)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (hback : Chapter1.Reduces E (FS M.L a).rel) :
    AllHomomorphismsForce E R E ↔
      ¬ Chapter1.Reduces (FS M.L (ω^Ordinal.log ω a)).rel R := by
  rw [← lastThreshold_is_leading_power ha,
    ← positive_forced_target_iff_of_canonization_and_strictness hc ha M E R hEqR hR hcan str hfwd hback a ha le_rfl]
  constructor
  · intro h f hf
    obtain ⟨x,hx⟩ := h f hf
    exact ⟨x,hfwd.trans hx⟩
  · intro h f hf
    obtain ⟨x,hx⟩ := h f hf
    exact ⟨x,hback.trans hx⟩
end OneTargetExact

section PrintedStatements
universe f
def AnalyticBorelGraph {W : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    (R : Chapter1.Relation W) : Prop :=
  let := upgradeStandardBorel W
  AnalyticSet {p : W×W | R p.1 p.2}

variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
variable {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type z}
variable [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
variable [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
variable (E : Chapter1.Relation X)
variable (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))

def PrintedConditionalRestrictions : Prop :=
  let := upgradeStandardBorel X
  ∀ U : Set ι,
    let D := ResidualCut a M.L S T Q U
    (∀ K : ι → Chapter1.Relation X, Chapter1.AnalyticCoarsenings E K →
      Chapter1.satisfiesKernelRules S T Q K →
      ∃ x, Chapter1.Reduces (IntervalCode M.L D).rel
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))) ∧
    (∃ K : ι → Chapter1.Relation X, Chapter1.AnalyticCoarsenings E K ∧
      (∀ i,MeasurableSet {p : X×X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ x, Chapter1.Reduces
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x)) (IntervalCode M.L D).rel) ∧
    (∀ (F : Type f) [MeasurableSpace F] [StandardBorelSpace F]
      (RF : Chapter1.Relation F), Equivalence RF → MeasurableSet {p : F×F | RF p.1 p.2} →
      ((∀ K : ι → Chapter1.Relation X, Chapter1.AnalyticCoarsenings E K →
        Chapter1.satisfiesKernelRules S T Q K →
        ∃ x,Chapter1.Reduces RF
          (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))) ↔
        Chapter1.Reduces RF (IntervalCode M.L D).rel)) ∧
    (∀ b : Ordinal.{u}, 0<b → b≤a →
      ((∀ K : ι → Chapter1.Relation X, Chapter1.AnalyticCoarsenings E K →
        Chapter1.satisfiesKernelRules S T Q K →
        ∃ x,Chapter1.Reduces (FS M.L b).rel
          (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))) ↔
        ∀ j, CutAdmissible (a:=a) M.L S T Q j → Chapter1.cut j U+b≤a))

/-- Full text-shaped Chapter 1.3.1 consumer, with BOTH literal upstream gaps
    surfaced as inputs. It is not an unconditional formalization receipt. -/
theorem printed_conditional_restrictions_1_3_1_of_canonization_and_strictness
    [Countable ι] [Nonempty ι] (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M ι) (hStrict : FSStrictBelow (a:=a) M.L)
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (hQ : ∀ r, Equivalence (Q r) ∧ AnalyticBorelGraph (Q r)) :
    PrintedConditionalRestrictions.{u,v,w,z, f} M E S T Q := by
  let := upgradeStandardBorel X
  intro U D
  have hQr (r : ρ) (y : Y r) : Q r y y := (hQ r).1.refl y
  let W := actual_conditional_lower_of_canonization hc ha M E S T Q hCan hE.1 U
  have hUpper := actual_conditional_upper hc ha M E S T Q hQr hE.2 U
  refine ⟨W,hUpper,?_,?_⟩
  · intro F _ _ RF _ _
    exact forced_in_conditional_class_iff_of_canonization hc ha M E S T Q hQr RF hCan hE.1 hE.2 U
  · intro b hb₀ hb
    exact (forced_in_conditional_class_iff_of_canonization hc ha M E S T Q hQr
      (FS M.L b).rel hCan hE.1 hE.2 U).trans
      (conditional_positive_target_arithmetic M.L hc hStrict S T Q hQr U b hb₀ hb)

end PrintedStatements

section PrintedOneTarget
universe f
variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
variable {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (R : Chapter1.Relation Y)

def PrintedAllTargetAndFiberTests : Prop :=
  let X := FS M.L a
  let D := TargetResidual M.L R a
  AllHomomorphismsForce X.rel R (IntervalCode M.L D).rel ∧
  (∃ f : X.carrier→Y, Homomorphism X.rel R f ∧
    ∀ x, Chapter1.Reduces (Chapter1.restrictRel X.rel (Chapter1.pointClass (Kernel R f) x))
      (IntervalCode M.L D).rel) ∧
  (∀ (F : Type f) [MeasurableSpace F] [StandardBorelSpace F]
    (RF : Chapter1.Relation F), Equivalence RF → MeasurableSet {p : F×F | RF p.1 p.2} →
    (AllHomomorphismsForce X.rel R RF ↔ Chapter1.Reduces RF (IntervalCode M.L D).rel)) ∧
  ∀ b : Ordinal.{u}, 0<b → b≤a →
    (AllHomomorphismsForce X.rel R (FS M.L b).rel ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel R)

/-- Full text-shaped Chapter 4.3.1 consumer; both literal pending inputs
    remain explicit, with the already verified analytic/ordinal glue below them. -/
theorem printed_all_target_and_fiber_tests_4_3_1_of_canonization_and_strictness
    (hc : Countable (Iio a)) (ha : 0<a) (hCan : ActualAnalyticCanonization M Unit)
    (hStrict : FSStrictBelow (a:=a) M.L)
    (hEqR : Equivalence R) (hR : AnalyticBorelGraph R) :
    PrintedAllTargetAndFiberTests.{u,z,f} M R := by
  let X := FS M.L a
  let _ : StandardBorelSpace X.carrier := fsStandard M.L a
  let _ : Nonempty X.carrier := ⟨X.point⟩
  let := upgradeStandardBorel X.carrier
  let := upgradeStandardBorel Y
  have hI : Chapter1.Reduces X.rel X.rel := ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
  unfold PrintedAllTargetAndFiberTests
  dsimp only
  refine ⟨actual_one_target_lower_of_canonization hc ha M X.rel R hEqR hR hCan hI,
    actual_one_target_upper hc ha M X.rel R hEqR hI,?_,?_⟩
  · intro F _ _ RF _ _
    exact all_forced_targets_iff_of_canonization hc ha M X.rel R hEqR hR RF hCan hI hI
  · intro b hb₀ hb
    exact positive_forced_target_iff_of_canonization_and_strictness hc ha M X.rel R hEqR hR hCan hStrict hI hI b hb₀ hb

end PrintedOneTarget

#print axioms actual_conditional_upper
#print axioms actualClassMaximum
#print axioms actual_conditional_lower_of_canonization
#print axioms actual_one_target_upper
#print axioms badCutThreshold_iff
#print axioms lastThreshold_is_leading_power
#print axioms prime_to_iff_leading_power_of_canonization_and_strictness
#print axioms printed_conditional_restrictions_1_3_1_of_canonization_and_strictness
#print axioms printed_all_target_and_fiber_tests_4_3_1_of_canonization_and_strictness

section PrincipalCopy
variable {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
variable (M : InstantiatedPrintedIntervalTheorem a)
variable {X Y : Type*}
variable [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y]
variable (E : Chapter1.Relation X) (R : Chapter1.Relation Y)
variable (hEqR : Equivalence R) (hR : AnalyticSet {p : Y×Y | R p.1 p.2})

include hc ha hEqR hR in
theorem principal_analytic_constant_or_reduction_copy_of_canonization
    (hp : Ordinal.IsPrincipal (· + ·) a) (hCan : ActualAnalyticCanonization M Unit)
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (f : X→Y) (hf : Homomorphism E R f) :
    ∃ g : X→X, Measurable g ∧ (∀ x y,E x y ↔ E (g x) (g y)) ∧
      ((∀ x y,R (f (g x)) (f (g y))) ∨ (∀ x y,E x y ↔ R (f (g x)) (f (g y)))) := by
  let K : Unit→Chapter1.Relation X := fun _ => Kernel R f
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  obtain ⟨r,mr,hr⟩ := (actual_prefix_to_fs ha M).trans hE.1
  let _ : Nonempty X := ⟨r (diagramDefault (printedDiagramSpec M.schedule))⟩
  let _ : Nonempty Y := ⟨f (r (diagramDefault (printedDiagramSpec M.schedule)))⟩
  have hK : Chapter1.AnalyticCoarsenings E K :=
    actual_homomorphism_kernel_analytic E R hEqR hR f hf
  obtain ⟨g,j,mg,hj,hg,hkg⟩ := hCan _ (Chapter1.pull_analytic_coarsenings hK mr hr)
  let w := r ∘ g
  have mw : Measurable w := mr.comp mg
  have hw : ∀ x y, ActualPrefix M a x y ↔ E (w x) (w y) :=
    fun x y => (hg x y).trans (hr (g x) (g y))
  have hk : ∀ x y, R (f (w x)) (f (w y)) ↔ ActualPrefix M (j ()) x y := hkg ()
  rcases lt_or_eq_of_le (hj ()) with hlt | hfull
  · have htail : Chapter1.tail a (j ()) = a :=
      Ordinal.sub_eq_of_add_eq ((Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hp) _ hlt)
    have hl := (actualClassMaximum hc M (j ()) a le_rfl).attained
    rw [htail,IntervalCode,ite_eq_right ha.ne'] at hl
    obtain ⟨x₀,t,mt,ht⟩ := hl
    obtain ⟨q,mq,hq⟩ := hE.2
    let g' : X→X := fun x => w (t (q x)).val
    refine ⟨g', mw.comp (measurable_subtype_coe.comp (mt.comp mq)),fun x y => ?_,Or.inl (fun x y => ?_)⟩
    · exact (hq x y).trans ((ht (q x) (q y)).trans (hw (t (q x)).val (t (q y)).val))
    · apply (hk (t (q x)).val (t (q y)).val).mpr
      let hEq := prefixEquivalence M.L hc (printedDiagramSpec M.schedule) (j ())
      exact hEq.trans (hEq.symm (t (q x)).2) (t (q y)).2
  · obtain ⟨q,mq,hq⟩ := hE.2.trans (fs_to_actual_prefix ha M)
    refine ⟨w ∘ q, mw.comp mq,fun x y => (hq x y).trans (hw (q x) (q y)),Or.inr (fun x y => ?_)⟩
    rw [hfull] at hk
    exact (hq x y).trans (hk (q x) (q y)).symm
end PrincipalCopy

#print axioms principal_analytic_constant_or_reduction_copy_of_canonization

end
end InvariantsUniversality.Chapter4.FiberTests
