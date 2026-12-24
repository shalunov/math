import IUEndNumberOccurrenceCore
import IUEndUniversalThresholdSchedule

open Set Function Ordinal Order MeasureTheory Topology Cardinal
open scoped Classical Topology ENNReal Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u

theorem endNumber_modeled_first_block_schedule {a : Ordinal.{u}} (hc : Countable (Iio a)) (inf : ω≤a)
    (L : LadderSystem.{u}) :
    let ell := endNumberFirstBlock a
    ell≤a ∧ 0<ell ∧ Chapter1.tail a ell<a ∧ (∀ s<ell,Chapter1.tail a s=a) ∧
    ∃ r : ℕ→Ordinal.{u}, (∀ n,r n<ell) ∧ Monotone r ∧ ∀ b<ell,∃ n,b<r n := by
  let ell := endNumberFirstBlock a
  obtain ⟨le,lim,drop,first⟩ := endNumber_first_block_properties inf
  have p : 0<ell := pos_iff_ne_zero.2 (Ordinal.isSuccLimit_iff.1 lim).1
  obtain ⟨s,sm,_,_,cof⟩ := endUniversal_scheduleAfterAllBoundedCuts L (countableOrdinalDown hc le) lim (fun _=>0)
    (fun _=>p)
  exact ⟨le,p,drop,first,(fun n=>(s n).val),fun n=>(s n).property,fun _ _ h=>sm.monotone h,cof⟩

/-- Each infinite cardinal at most continuum is attained on the actual
countable binary tree using only unconditional Borel bounds. -/
theorem printed_endNumber_every_infinite_cardinal_occurs
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (inf : ω≤a) (L : LadderSystem.{u})
    (κ : Cardinal.{0}) (ki : ℵ₀≤κ) (kc : κ≤Cardinal.continuum) :
    ∃ r : ℕ→Ordinal.{u}, ∃ Γ : Set EndNumberBranches, Cardinal.mk ↑Γ=κ ∧
    let V := EndNumberBranchFiniteBank Γ
    endNumberMinimum (a:=a) L (endNumberBoundS (V:=V)) endNumberBoundT
      (endNumberBoundQ L (endNumberFirstBlock a) r)=Cardinal.lift.{u+1} κ := by
  let ell := endNumberFirstBlock a
  obtain ⟨le,p,drop,first,r,hr,mono,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  obtain ⟨emb⟩ : Nonempty (κ.out↪EndNumberBranches) :=
    (Cardinal.le_def _ _).1 (by rw [Cardinal.mk_out,endMenu_continuum_cardinal]; exact kc)
  let Γ := Set.range emb
  have eq : Cardinal.mk ↑Γ=κ := (Cardinal.mk_range_eq emb emb.injective).trans (Cardinal.mk_out κ)
  have infG : Γ.Infinite := by
    intro h
    have lt := Cardinal.mk_lt_aleph0_iff.2 h.to_subtype
    exact ki.not_gt (eq ▸ lt)
  let V := EndNumberBranchFiniteBank Γ
  let S := endNumberBoundS (V:=V)
  let T := endNumberBoundT (V:=V)
  let Q := endNumberBoundQ L ell r (V:=V)
  have hQ (i : Option V) (x : EndNumberBoundType L ell r i) : Q i x x :=
    (endNumberBoundEquivalence L ell r i).refl x
  have least := endNumberMinimum_isLeast (a:=a) L S T Q hQ
  obtain ⟨W,hW,eqW,jW,cW⟩ := least.1
  have low := endNumber_branchSystem_cover_lower hc le p drop first L r hr mono cof Γ infG V
    (fun _ h=>h) (fun _ ha x _=>endNumber_antichain_meets_branch_finitely ha x) jW cW
  have cover := endNumber_branchSystem_cover_upper hc le p first L r hr mono cof Γ infG.nonempty
  let W₀ := ULift.{u+1} ↑Γ
  have exactSize : Cardinal.mk W₀=Cardinal.lift.{u+1} κ := by
    rw [Cardinal.mk_uLift,eq]
  have certified : Cardinal.lift.{u+1} κ∈EndNumberSizes (a:=a) L S T Q := by
    refine ⟨W₀,⟨⟨⟨infG.nonempty.choose,infG.nonempty.choose_spec⟩⟩⟩,exactSize,
      fun z=>endNumberBranchVector r z.down.val,fun z=>cover.1 z.down,?_⟩
    intro U
    obtain ⟨n,hn⟩ := cover.2 U
    exact ⟨ULift.up n,hn⟩
  exact ⟨r,Γ,eq,le_antisymm (least.2 certified) (by rwa [eq,eqW] at low)⟩

def endNumberStrictS {V : Set (Set EndNumberTree)} (_ : V) : Set EndNumberTree := ∅

def endNumberStrictT {V : Set (Set EndNumberTree)} (x : V) : Set EndNumberTree := x.val

def endNumberStrictQ (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u})
    {V : Set (Set EndNumberTree)} (_ : V) : Chapter1.Relation (EndNumberStrictSum L r) := endNumberStrictSumRel L r

/-- In a bank containing every singleton, the printed common strict
rule already enforces the global cap. This removes the redundant cap
from the compact-family example at the level of the actual system. -/
theorem endNumber_strictOnly_admissible_eq
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (p : 0<ell)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b≤r n) (V : Set (Set EndNumberTree)) (sing : ∀ t,{t}∈V) :
    CutAdmissible (a:=a) L (endNumberBoundS (V:=V)) endNumberBoundT (endNumberBoundQ L ell r) =
    CutAdmissible (a:=a) L (endNumberStrictS (V:=V)) endNumberStrictT (endNumberStrictQ L r) := by
  funext v
  apply propext
  have form := endNumber_boundSystem_admissible hc le p L r hr cof V v
  constructor
  · intro h
    refine ⟨h.1,fun k=>?_⟩
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut v k.val) (Chapter1.cut v ∅))).rel _
    rw [Chapter1.cut_empty,Chapter1.tail,Ordinal.sub_zero]
    exact ((endNumber_strictSum_allowed hc le p L r hr cof _).2 ((form.1 h).2.2 k.val k.property)).2
  · intro h
    have strict (U : Set EndNumberTree) (hU : U∈V) : Chapter1.cut v U<ell := by
      have t := h.2 ⟨U,hU⟩
      change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut v U) (Chapter1.cut v ∅))).rel
        (endNumberStrictSumRel L r) at t
      rw [Chapter1.cut_empty,Chapter1.tail,Ordinal.sub_zero] at t
      exact (endNumber_strictSum_allowed hc le p L r hr cof _).1 ⟨Chapter1.cut_le_height h.1 U,t⟩
    have cap : Chapter1.cut v Set.univ≤ell := (Chapter1.cut_le_iff h.1 Set.univ).2 fun t _=>
      ((Chapter1.le_cut h.1 (mem_singleton t)).trans_lt (strict {t} (sing t))).le
    exact form.2 ⟨h.1,cap,strict⟩

/-- The continuum maximum with a compact set of tested subsets and one
common strict target, on the literal Cantor cube of all node subsets. -/
theorem printed_endNumber_compact_single_strict_bound
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (inf : ω≤a) (L : LadderSystem.{u}) :
    IsCompact {c : EndNumberTree→Bool | EndNumberAntichain {t | c t=true}} ∧
    ∃ r : ℕ→Ordinal.{u},
      endNumberMinimum (a:=a) L (endNumberStrictS (V:={A | EndNumberAntichain A})) endNumberStrictT
        (endNumberStrictQ L r)=Cardinal.continuum := by
  refine ⟨endNumber_antichainBank_closed.isCompact,?_⟩
  let ell := endNumberFirstBlock a
  obtain ⟨le,p,drop,first,r,hr,mono,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  let Γ : Set EndNumberBranches := Set.univ
  let V := {A | EndNumberAntichain A}
  let S := endNumberBoundS (V:=V)
  let T := endNumberBoundT (V:=V)
  let Q := endNumberBoundQ L ell r (V:=V)
  have hQ (i : Option V) (x : EndNumberBoundType L ell r i) : Q i x x :=
    (endNumberBoundEquivalence L ell r i).refl x
  have least := endNumberMinimum_isLeast (a:=a) L S T Q hQ
  obtain ⟨W,hW,eqW,jW,cW⟩ := least.1
  have hΓ : Cardinal.mk ↑Γ=Cardinal.continuum := by
    rw [show Γ=(Set.univ : Set EndNumberBranches) from rfl,Cardinal.mk_univ,endMenu_continuum_cardinal]
  have infG : Γ.Infinite := by
    intro h
    have lt := Cardinal.mk_lt_aleph0_iff.2 h.to_subtype
    rw [hΓ] at lt
    exact Cardinal.aleph0_lt_continuum.asymm lt
  have low := endNumber_branchSystem_cover_lower hc le p drop first L r hr mono cof Γ infG V
    (fun _ h x _=>endNumber_antichain_meets_branch_finitely h x) (fun _ h=>h) jW cW
  rw [hΓ,Cardinal.lift_continuum,eqW] at low
  have size := le_antisymm (endNumberMinimum_le_continuum hc L S T Q hQ) low
  have sing (t : EndNumberTree) : {t}∈V := by
    intro u v hu hv _
    exact (mem_singleton_iff.1 hu).trans (mem_singleton_iff.1 hv).symm
  have eq := endNumber_strictOnly_admissible_eq hc le p L r hr
    (fun b hb=>let ⟨n,h⟩ := cof b hb; ⟨n,h.le⟩) V sing
  have rc (U : Set EndNumberTree) :
      ResidualCut a L S T Q U=ResidualCut a L (endNumberStrictS (V:=V)) endNumberStrictT (endNumberStrictQ L r) U := by
    change Chapter1.minResidual (CutAdmissible (a:=a) L S T Q) a U=
      Chapter1.minResidual (CutAdmissible (a:=a) L (endNumberStrictS (V:=V))
        endNumberStrictT (endNumberStrictQ L r)) a U
    rw [eq]
  refine ⟨r,?_⟩
  unfold endNumberMinimum EndNumberSizes EndNumberCover at size ⊢
  have eq' : CutAdmissible (a:=a) L S T Q = CutAdmissible (a:=a) L (endNumberStrictS (V:=V))
      endNumberStrictT (endNumberStrictQ L r) := eq
  simpa only [eq',rc] using size

theorem printed_endNumber_one_occurs (a : Ordinal.{u}) (L : LadderSystem.{u}) :
    let S (_ : PUnit.{1}) : Set EndNumberTree := ∅
    let Q (_ : PUnit.{1}) : Chapter1.Relation PUnit.{1} := fun _ _=>True
    endNumberMinimum (a:=a) L S S Q=1 := by
  let S (_ : PUnit.{1}) : Set EndNumberTree := ∅
  let Q (_ : PUnit.{1}) : Chapter1.Relation PUnit.{1} := fun _ _=>True
  let j (_ : EndNumberTree) := a
  have ok : CutAdmissible (a:=a) L S S Q j := by
    refine ⟨fun _=>le_rfl,fun i=>?_⟩
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut j (S i)) (Chapter1.cut j (S i)))).rel (Q i)
    rw [Chapter1.tail,Ordinal.sub_self,IntervalCode,ite_eq_left rfl]
    exact ⟨fun _=>PUnit.unit,measurable_const,fun _ _=>Iff.rfl⟩
  apply endNumberMinimum_eq_one_of_extremal L S S Q (fun _ _=>trivial) j
  refine ⟨ok,fun U=>?_⟩
  obtain ⟨v,hv,eq⟩ := Chapter1.minResidual_attained ⟨j,ok⟩ a U
  have le : Chapter1.cut v U≤Chapter1.cut j U := (Chapter1.cut_le_iff hv.1 U).2 fun t ht=>
    (hv.1 t).trans (Chapter1.le_cut ok.1 ht)
  exact ((Chapter1.tail_antitone a le).trans_eq eq).antisymm (Chapter1.minResidual_le ok a U)

theorem endNumberTree_countably_infinite : Countable EndNumberTree ∧ Infinite EndNumberTree := by
  refine ⟨inferInstance,?_⟩
  apply Infinite.of_injective (endNumberWord (fun _=>false))
  intro n m h
  simpa only [endNumberWord_length] using congrArg List.length h

#print axioms printed_endNumber_every_infinite_cardinal_occurs
#print axioms printed_endNumber_compact_single_strict_bound
#print axioms printed_endNumber_one_occurs
#print axioms endNumberTree_countably_infinite
end
end InvariantsUniversality.Chapter18
