import Mathlib.SetTheory.Cardinal.Arithmetic
import IUPrintedJointBlockRounding
import IUEndBoundingNumericStrip
import IUEndNumberPrintedOccurrences

open Set Function Ordinal Order Filter Cardinal MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u v w z

/-- The first printed assertion tests the number of DISTINCT observed
sets occurring for rules without a maximum, not the total rule count. -/
theorem printed_endBounding_common_vector
    {a : Ordinal.{u}} (hc : Countable (Iio a))
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (small : Cardinal.mk ↑(noMaxTargets T (allowedLengths (instantiatedPrintedIntervalTheorem a hc).L a Q))<
      Cardinal.lift.{v} printedBoundingNumber)
    (j : ℕ→J→Ordinal.{u})
    (hj : ∀ n,CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q (j n)) :
    ∃ v,CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q v ∧
      ∀ n U,tail a (cut v U)≤tail a (cut (j n) U) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let A := allowedLengths M.L a Q
  have equiv (q : J→Ordinal.{u}) :
      CutAdmissible (a:=a) M.L S T Q q ↔ intervalAdmissible a S T A q := by
    constructor
    · intro h
      exact ⟨h.1,fun k=>⟨(Ordinal.sub_le_self _ _).trans (cut_le_height h.1 (T k)),h.2 k⟩⟩
    · intro h
      exact ⟨h.1,fun k=>(h.2 k).2⟩
  have bank (n : ℕ) : intervalAdmissible a S T A (j n) := (equiv _).1 (hj n)
  obtain ⟨v,hv,ht⟩ := printed_common_height_dominates hc S T A (allowedLengths_down M.L hc Q) small j bank
  exact ⟨v,(equiv _).2 hv,ht⟩

theorem printed_endBounding_countable_minimum_collapses
    {a : Ordinal.{u}} (hc : Countable (Iio a))
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (small : Cardinal.mk ↑(noMaxTargets T (allowedLengths (instantiatedPrintedIntervalTheorem a hc).L a Q))<
      Cardinal.lift.{v} printedBoundingNumber)
    (count : endNumberMinimum (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q≤ℵ₀) :
    endNumberMinimum (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q=1 := by
  let L := (instantiatedPrintedIntervalTheorem a hc).L
  obtain ⟨W,hW,eq,j,cover⟩ := (endNumberMinimum_isLeast (a:=a) L S T Q hQ).1
  let _ : Countable W := Cardinal.mk_le_aleph0_iff.1 (eq.symm ▸ count)
  obtain ⟨e,he⟩ := exists_surjective_nat W
  obtain ⟨v,hv,top⟩ := printed_endBounding_common_vector hc S T Q small (j∘e) (fun n=>cover.1 (e n))
  refine endNumberMinimum_eq_one_of_extremal L S T Q hQ v ⟨hv,fun U=>?_⟩
  obtain ⟨k,hk⟩ := cover.2 U
  obtain ⟨n,rfl⟩ := he k
  exact ((top n U).trans_eq hk).antisymm (minResidual_le hv a U)

theorem endBounding_rule_count_controls_targets {J : Type v} {I : Type w}
    (T : I→Set J) (allowed : I→Ordinal.{u}→Prop)
    (small : Cardinal.mk I<Cardinal.lift.{w} printedBoundingNumber) :
    Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber := by
  let A := noMaxTargets T allowed
  let B := Set.range T
  have incl (x : A) : x.val∈B := by
    obtain ⟨k,_,eq⟩ := x.property
    exact ⟨k,eq⟩
  let e (x : A) : B := ⟨x.val,incl x⟩
  have ine : Injective e := fun _ _ h=>Subtype.ext (congrArg (fun z : B=>z.val) h)
  let f (i : I) : B := ⟨T i,mem_range_self i⟩
  have suf : Surjective f := by rintro ⟨x,⟨i,rfl⟩⟩; exact ⟨i,rfl⟩
  have le := Cardinal.mk_le_of_injective ine
  have l := (Cardinal.lift_le.2 le).trans (Cardinal.lift_mk_le_lift_mk_of_surjective suf)
  apply Cardinal.lift_lt.1
  have fin := l.trans_lt (Cardinal.lift_lt.2 small)
  simpa only [Cardinal.lift_lift] using fin

def EndBoundingStripBank (F : Set (ℕ→ℕ)) : Set (Set (ℕ×ℕ)) :=
  {A | (∃ p,A={p}) ∨ ∃ f∈F,A=printedStrip f}

def endBoundingStripTag {F : Set (ℕ→ℕ)} :
    Option (EndBoundingStripBank F)→Option (Set.univ : Set (Set EndNumberTree))
  | none => none
  | some _ => some ⟨∅,mem_univ _⟩

abbrev EndBoundingStripType (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {F : Set (ℕ→ℕ)} (k : Option (EndBoundingStripBank F)) : Type :=
  EndNumberBoundType L ell r (endBoundingStripTag k)

def endBoundingStripS {F : Set (ℕ→ℕ)} (_ : Option (EndBoundingStripBank F)) : Set (ℕ×ℕ) := ∅

def endBoundingStripT {F : Set (ℕ→ℕ)} : Option (EndBoundingStripBank F)→Set (ℕ×ℕ)
  | none => Set.univ
  | some x => x.val

def endBoundingStripQ (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {F : Set (ℕ→ℕ)} (k : Option (EndBoundingStripBank F)) :
    Chapter1.Relation (EndBoundingStripType L ell r k) :=
  endNumberBoundQ L ell r (endBoundingStripTag k)

theorem endBoundingStripStandard (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {F : Set (ℕ→ℕ)} (k : Option (EndBoundingStripBank F)) :
    StandardBorelSpace (EndBoundingStripType L ell r k) :=
  endNumberBoundStandard L ell r (endBoundingStripTag k)

theorem endBoundingStripBorel (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {F : Set (ℕ→ℕ)} (k : Option (EndBoundingStripBank F)) :
    MeasurableSet {p : EndBoundingStripType L ell r k×EndBoundingStripType L ell r k |
      endBoundingStripQ L ell r k p.1 p.2} :=
  endNumberBoundBorel L ell r (endBoundingStripTag k)

theorem endBoundingStripEquiv (L : LadderSystem.{u}) (ell : Ordinal.{u}) (r : ℕ→Ordinal.{u})
    {F : Set (ℕ→ℕ)} (k : Option (EndBoundingStripBank F)) :
    Equivalence (endBoundingStripQ L ell r k) :=
  endNumberBoundEquivalence L ell r (endBoundingStripTag k)

theorem endBounding_physical_strip_feasible
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (he : ell≤a) (pe : 0<ell)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b≤r n) (F : Set (ℕ→ℕ)) (v : ℕ×ℕ→Ordinal.{u}) :
    CutAdmissible (a:=a) L (endBoundingStripS (F:=F)) endBoundingStripT (endBoundingStripQ L ell r) v ↔
      EndBoundingStripFeasible a ell F v := by
  have inc (b : Ordinal.{u}) (hb : b≤a) :
      Chapter1.Reduces (IntervalCode L b).rel (FS L ell).rel ↔ b≤ell := by
    by_cases zero : b=0
    · rw [zero,IntervalCode,ite_eq_left rfl]
      exact ⟨fun _=>zero_le,fun _=>⟨fun _=>(FS L ell).point,measurable_const,fun _ _=>
        ⟨fun _=>(FS L ell).equiv.refl _,fun _=>trivial⟩⟩⟩
    have h := positiveFS_reduces_interval_iff L hc (fsStrictBelow_of_countable hc L)
      (pos_iff_ne_zero.2 zero) hb he
    rw [IntervalCode,ite_eq_right pe.ne'] at h
    rw [IntervalCode,ite_eq_right zero]
    exact h
  constructor
  · intro h
    have test (k : Option (EndBoundingStripBank F)) :
        Chapter1.Reduces (IntervalCode L (cut v (endBoundingStripT k))).rel (endBoundingStripQ L ell r k) := by
      have h := h.2 k
      change Chapter1.Reduces (IntervalCode L (tail (cut v (endBoundingStripT k)) (cut v ∅))).rel _ at h
      rw [cut_empty,tail,Ordinal.sub_zero] at h
      exact h
    have strict (A : Set (ℕ×ℕ)) (hA : A∈EndBoundingStripBank F) : cut v A<ell :=
      (endNumber_strictSum_allowed hc he pe L r hr cof _).1 ⟨cut_le_height h.1 _,test (some ⟨A,hA⟩)⟩
    exact ⟨h.1,(inc _ (cut_le_height h.1 _)).1 (test none),fun q=>strict {q} (Or.inl ⟨q,rfl⟩),
      fun f hf=>strict (printedStrip f) (Or.inr ⟨f,hf,rfl⟩)⟩
  · intro h
    refine ⟨h.1,fun i=>?_⟩
    change Chapter1.Reduces (IntervalCode L (tail (cut v (endBoundingStripT i)) (cut v ∅))).rel _
    rw [cut_empty,tail,Ordinal.sub_zero]
    cases i with
    | none => exact (inc _ (h.2.1.trans he)).2 h.2.1
    | some k =>
      have lt : cut v k.val<ell := by
        rcases k.property with ⟨p,hp⟩|⟨f,hF,hf⟩
        · exact hp ▸ h.2.2.1 p
        · exact hf ▸ h.2.2.2 f hF
      exact ((endNumber_strictSum_allowed hc he pe L r hr cof _).2 lt).2

theorem endBounding_strip_exact_rule_count
    (F : Set (ℕ→ℕ)) (h : Cardinal.mk ↑F=printedBoundingNumber) :
    Cardinal.mk (Option (EndBoundingStripBank F))=printedBoundingNumber := by
  let V := EndBoundingStripBank F
  let ip (f : F) : Option V := some ⟨printedStrip f.val,Or.inr ⟨f.val,f.property,rfl⟩⟩
  have inj : Injective ip := by
    intro x y eq
    have h := Option.some.inj eq
    exact Subtype.ext (printedStrip_injective (congrArg Subtype.val h))
  have lower := Cardinal.mk_le_of_injective inj
  rw [h] at lower
  let onto : Option (ℕ×ℕ) ⊕ F→Option V :=
    fun s=>match s with
    | Sum.inl none => none
    | Sum.inl (some p) => some ⟨{p},Or.inl ⟨p,rfl⟩⟩
    | Sum.inr f => ip f
  have sur : Surjective onto := by
    intro x
    cases x with
    | none => exact ⟨Sum.inl none,rfl⟩
    | some x =>
      rcases x with ⟨x,hx⟩
      rcases hx with ⟨p,rfl⟩|⟨f,hf,rfl⟩
      · exact ⟨Sum.inl (some p),rfl⟩
      · exact ⟨Sum.inr ⟨f,hf⟩,rfl⟩
  have le := Cardinal.mk_le_of_surjective sur
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,h] at le
  have small : Cardinal.mk (Option (ℕ×ℕ))≤printedBoundingNumber :=
    Cardinal.mk_le_aleph0.trans printedBoundingNumber_aleph0_lt.le
  exact ((le.trans_eq (Cardinal.add_eq_right printedBoundingNumber_aleph0_lt.le small))).antisymm lower

/-- At every infinite countable height the actual unconditional strip
system has exactly b rules and minimum exactly aleph0. -/
theorem printed_endBounding_sharp
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (inf : ω≤a) :
    let L := (instantiatedPrintedIntervalTheorem a hc).L
    ∃ (F : Set (ℕ→ℕ)) (r : ℕ→Ordinal.{u}),
      Cardinal.mk (Option (EndBoundingStripBank F))=printedBoundingNumber ∧
        endNumberMinimum (a:=a) L (endBoundingStripS (F:=F)) endBoundingStripT
          (endBoundingStripQ L (endNumberFirstBlock a) r)=ℵ₀ := by
  let L := (instantiatedPrintedIntervalTheorem a hc).L
  let ell := endNumberFirstBlock a
  obtain ⟨le,p,drop,first,r,hr,mono,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  obtain ⟨F,hF,un,fm⟩ := printedBoundingNumber_monotone_witness
  let V := EndBoundingStripBank F
  let S := endBoundingStripS (F:=F)
  let T := endBoundingStripT (F:=F)
  let Q := endBoundingStripQ L ell r (F:=F)
  have hv (k : Option V) (x : EndBoundingStripType L ell r k) : Q k x x :=
    (endBoundingStripEquiv L ell r (F:=F) k).refl x
  have ex := endBounding_physical_strip_feasible hc le p L r hr
    (fun b hb=>let ⟨n,h⟩ := cof b hb; ⟨n,h.le⟩) F
  exact ⟨F,r,endBounding_strip_exact_rule_count F hF,
    endBounding_rows_countable_exact hc le p drop first r hr mono cof F un fm L S T Q hv ex⟩

theorem printed_endBounding_cannot_need_countably_many_fewer_rules
    {a : Ordinal.{u}} (hc : Countable (Iio a))
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (small : Cardinal.mk I<Cardinal.lift.{w} printedBoundingNumber) :
    endNumberMinimum (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q≠ℵ₀ := by
  intro h
  have c := printed_endBounding_countable_minimum_collapses hc S T Q hQ
    (endBounding_rule_count_controls_targets T _ small) (h.symm ▸ le_rfl)
  exact Cardinal.one_lt_aleph0.ne (c.symm.trans h)

#print axioms printed_endBounding_common_vector
#print axioms printed_endBounding_countable_minimum_collapses
#print axioms printed_endBounding_sharp
#print axioms printed_endBounding_cannot_need_countably_many_fewer_rules
end
end InvariantsUniversality.Chapter18
