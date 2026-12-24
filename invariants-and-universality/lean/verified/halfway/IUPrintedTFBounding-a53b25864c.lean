import IUPrintedJointProfileSharp
import IUEndNumberStrictTarget

open Set Function Ordinal Order Cardinal MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter18
open BankSharpness
noncomputable section
universe u v w z

theorem printed_countable_height_sup (a : ℕ→Ordinal.{u}) (hc : ∀ n,Countable (Iio (a n))) :
    Countable (Iio (sSup (Set.range a))) := by
  have sub : Iio (sSup (Set.range a))⊆⋃ n,Iio (a n) := by
    intro x hx
    by_contra! h
    have le : sSup (Set.range a)≤x := csSup_le' fun _ hy=>by
      obtain ⟨n,rfl⟩ := hy
      exact le_of_not_gt (fun lt=>h (mem_iUnion.2 ⟨n,lt⟩))
    exact (show x<sSup (Set.range a) from hx).not_ge le
  let _ : Countable ↥(⋃ n,Iio (a n)) := Set.countable_iUnion (fun n=>countable_coe_iff.1 (hc n))
  let f (x : Iio (sSup (Set.range a))) : ↥(⋃ n,Iio (a n)) := ⟨x.val,sub x.property⟩
  have inj : Injective f := fun _ _ e=>Subtype.ext (congrArg (fun z : ↥(⋃ n,Iio (a n))=>z.val) e)
  exact inj.countable

/-- Literal printed tf:bounding numerical classification with the
globally allowed Borel lengths and the true supremum for each rule.
The common height and its standard presentation are constructed, and
the result keeps all prescribed zeros. -/
theorem printed_tfBounding_joint_attainment
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (a : ℕ→Ordinal.{u}) (hc : ∀ n,Countable (Iio (a n)))
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) (Z : ℕ→Set J) :
    let A := sSup (Set.range a)
    let L := (instantiatedPrintedIntervalTheorem A (printed_countable_height_sup a hc)).L
    let allowed := allowedLengths L A Q
    ∃ B : ∀ n,BlockTape (a n),∃ hB : ∀ n,(B n).cantor,
    let q := printedScalarEndpointProfile a B hB S T allowed Z (allowedLengths_zero L A Q hQ)
    let D := printedScalarMinimum a S T allowed Z
    let joint := ∃ w,PrintedArrayAdmissible a S T allowed Z w ∧ ∀ n U,tail (a n) (cut (w n) U)=D n U
    let scalar := ∀ n,∃ v,PrintedColumnAdmissible a S T allowed Z n v ∧ ∀ U,tail (a n) (cut v U)=D n U
    let caps := ∀ r,allowed r (sSup (Set.range (fun n=>tail (q n (T r)) (q n (S r)))))
    (joint→scalar∧caps) ∧
      (Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber → scalar∧caps→joint) := by
  let A := sSup (Set.range a)
  let hA := printed_countable_height_sup a hc
  let L := (instantiatedPrintedIntervalTheorem A hA).L
  let allowed := allowedLengths L A Q
  choose B hB using (fun n=>existsCantorBlockTape (a n))
  let q := printedScalarEndpointProfile a B hB S T allowed Z (allowedLengths_zero L A Q hQ)
  have old := printed_joint_extremal_profile_characterization a hc B hB S T allowed Z
    (allowedLengths_down L hA Q) (allowedLengths_zero L A Q hQ)
  refine ⟨B,hB,?_,?_⟩
  · intro joint
    obtain ⟨scalar,cap⟩ := old.1 joint
    exact ⟨scalar,fun r=>(printed_exists_rule_cap_iff_sup (allowed r) (allowedLengths_down L hA Q r) _).1 (cap r)⟩
  · intro small c
    exact old.2 small ⟨c.1,fun r=>
      (printed_exists_rule_cap_iff_sup (allowed r) (allowedLengths_down L hA Q r) _).2 (c.2 r)⟩

def printedTfOmegaStrictLevels (n : ℕ) : Ordinal.{u} := (n : Ordinal.{u})+1

theorem printedTfOmegaStrictRole_allowed (L : LadderSystem.{u}) :
    let r : ℕ→Ordinal.{u} := printedTfOmegaStrictLevels
    let Q := endNumberStrictSumRel L r
    ∀ b : Ordinal.{u},(b≤ω ∧ Chapter1.Reduces (IntervalCode L b).rel Q) ↔ b<ω := by
  let r : ℕ→Ordinal.{u} := printedTfOmegaStrictLevels
  have hc : Countable (Iio (ω : Ordinal.{u})) :=
    countable_Iio_of_card_le (by rw [Ordinal.card_omega0])
  have hr (n : ℕ) : r n<ω := Ordinal.lt_omega0.2 ⟨n+1,by rw [Nat.cast_succ]; rfl⟩
  have cof (b : Ordinal.{u}) (h : b<ω) : ∃ n,b≤r n := by
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    exact ⟨n,le_self_add⟩
  exact endNumber_strictSum_allowed hc le_rfl Ordinal.omega0_pos L r hr cof

/-- Actual Borel target binding for the sharp construction: the sole
target is the standard Borel disjoint sum H_omega, with precisely the
strictly finite allowed lengths, not an abstract numerical oracle. -/
theorem printed_tfBounding_borel_sharp (L : LadderSystem.{u}) :
    let R := endNumberStrictSumRel L printedTfOmegaStrictLevels
    let Y := EndNumberStrictSum L printedTfOmegaStrictLevels
    ∃ (F : Set (ℕ→ℕ)), Nonempty Y ∧ MeasurableSet {p : Y×Y | R p.1 p.2} ∧ StandardBorelSpace Y ∧
      Equivalence R ∧
      let a (_ : ℕ) : Ordinal.{u} := ω
      let S := printedStrictStripS (F:=F)
      let T := printedStrictStripT (F:=F)
      let allowed := allowedLengths L (ω : Ordinal.{u}) (fun _ : PrintedStrictStripBank F=>R)
      let Z := printedSingletonForbidden
      ∃ B : ∀ n,BlockTape (a n),∃ hB : ∀ n,(B n).cantor,
      let q := printedScalarEndpointProfile a B hB S T allowed Z (fun _=>
        (printedTfOmegaStrictRole_allowed L 0).2 Ordinal.omega0_pos)
      let D := printedScalarMinimum a S T allowed Z
      Cardinal.mk ↑(noMaxTargets T allowed)=printedBoundingNumber ∧
      (∀ n,∃ v,PrintedColumnAdmissible a S T allowed Z n v ∧ ∀ U,tail (a n) (cut v U)=D n U) ∧
      (∀ k,allowed k (sSup (Set.range (fun n=>tail (q n (T k)) (q n (S k)))))) ∧
      ¬∃ j,PrintedArrayAdmissible a S T allowed Z j ∧ ∀ n U,tail (a n) (cut (j n) U)=D n U := by
  let r : ℕ→Ordinal.{u} := printedTfOmegaStrictLevels
  let R := endNumberStrictSumRel L r
  obtain ⟨F,h⟩ := printed_joint_profile_bounding_sharp
  refine ⟨F,⟨⟨0,(FS L (r 0)).point⟩⟩,endNumber_strictSum_Borel L r,endNumber_strictSum_standardBorel L r,
    endNumber_strictSum_equivalence L r,?_⟩
  let allowed := allowedLengths L (ω : Ordinal.{u}) (fun _ : PrintedStrictStripBank F=>R)
  have eq : allowed=printedStrictStripAllowed.{u} := funext fun _=>funext fun b=>propext
    (printedTfOmegaStrictRole_allowed L b)
  let a (_ : ℕ) : Ordinal.{u} := ω
  let S := printedStrictStripS (F:=F)
  let T := printedStrictStripT (F:=F)
  let Z := printedSingletonForbidden
  let P (A : PrintedStrictStripBank F→Ordinal.{u}→Prop) (zero : ∀ k,A k 0) : Prop :=
    ∃ B : ∀ n,BlockTape (a n),∃ hB : ∀ n,(B n).cantor,
    let q := printedScalarEndpointProfile a B hB S T A Z zero
    let D := printedScalarMinimum a S T A Z
    Cardinal.mk ↑(noMaxTargets T A)=printedBoundingNumber ∧
    (∀ n,∃ v,PrintedColumnAdmissible a S T A Z n v ∧ ∀ U,tail (a n) (cut v U)=D n U) ∧
    (∀ k,A k (sSup (Set.range (fun n=>tail (q n (T k)) (q n (S k)))))) ∧
    ¬∃ j,PrintedArrayAdmissible a S T A Z j ∧ ∀ n U,tail (a n) (cut (j n) U)=D n U
  let zero (k : PrintedStrictStripBank F) : allowed k 0 :=
    (printedTfOmegaStrictRole_allowed L 0).2 Ordinal.omega0_pos
  change P allowed zero
  have transfer (A : PrintedStrictStripBank F→Ordinal.{u}→Prop) (e : allowed=A)
      (z : ∀ k,A k 0) (hp : P A z) : P allowed zero := by
    subst A
    exact hp
  exact transfer _ eq (fun _=>Ordinal.omega0_pos) h

#print axioms printed_tfBounding_joint_attainment
#print axioms printed_tfBounding_borel_sharp
end
end InvariantsUniversality.Chapter4.Interval
