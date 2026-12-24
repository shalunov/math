import IUEndUnequalAxesDecoder

open Set Function Cardinal Ordinal Order MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u v w z f g

theorem endTable_countableHeightOmega : Countable (Iio (ω:Ordinal.{0})) :=
  Cardinal.mk_le_aleph0_iff.1 (by rw [Cardinal.mk_Iio_ordinal,Ordinal.card_omega0,Cardinal.lift_aleph0])

/-- The parameter realization is exactly Borel bireducible with the
canonical rank-omega model. -/
def EndTableCanonicalEquiv {X : Type f} [MeasurableSpace X]
    (E : Chapter1.Relation X) : Prop :=
  let L := (instantiatedPrintedIntervalTheorem ω endTable_countableHeightOmega).L
  Chapter1.Reduces (FS L ω).rel E ∧ Chapter1.Reduces E (FS L ω).rel

/-- The actual count of a nonempty collection of permitted Haar test
families, with their complete all-target or jump testing property. -/
def EndTableAdmitsTestingSize
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    {X : Type f} [MeasurableSpace X] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (mode : EndNumberScore) (c : Cardinal.{max 1 v}) : Prop :=
  let L := (instantiatedPrintedIntervalTheorem ω endTable_countableHeightOmega).L
  ∃ (W : Type (max 1 v)), Nonempty W ∧ Cardinal.mk W≤c ∧
    ∃ B : W→EndNumberTestFamily E S T Q,
      EndNumberTests.{0,v,w,z,f,g,max 1 v} (a:=ω) L B mode

theorem endTable_testing_size_iff
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (hE : EndTableCanonicalEquiv E)
    (mode : EndNumberScore) (c : Cardinal.{max 1 v}) :
    EndTableAdmitsTestingSize.{v,w,z,f,g} E S T Q mode c ↔
      endNumberMinimum (a:=ω) (instantiatedPrintedIntervalTheorem ω endTable_countableHeightOmega).L S T Q≤c := by
  have least := printed_endNumber_exact_testing_minimum.{0,v,w,z,f,g}
    endTable_countableHeightOmega Ordinal.omega0_pos E S T Q hQ hE mode
  constructor
  · rintro ⟨W,hn,hle,B,hB⟩
    exact (least.2 ⟨W,hn,rfl,B,hB⟩).trans hle
  · intro h
    obtain ⟨W,hn,eq,B,hB⟩ := least.1
    exact ⟨W,hn,eq.trans_le h,B,hB⟩

theorem endTable_small_rule_system_collapses
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (hE : EndTableCanonicalEquiv E)
    (mode : EndNumberScore)
    (small : Cardinal.mk I<Cardinal.lift.{w} printedBoundingNumber) :
    EndTableAdmitsTestingSize.{v,w,z,f,g} E S T Q mode ℵ₀ →
      EndTableAdmitsTestingSize.{v,w,z,f,g} E S T Q mode 1 := by
  let L := (instantiatedPrintedIntervalTheorem ω endTable_countableHeightOmega).L
  intro test
  have eq := printed_endBounding_countable_minimum_collapses endTable_countableHeightOmega S T Q hQ
    (endBounding_rule_count_controls_targets T (allowedLengths L ω Q) small)
    ((endTable_testing_size_iff.{v,w,z,f,g} E S T Q hQ hE mode _).1 test)
  exact (endTable_testing_size_iff.{v,w,z,f,g} E S T Q hQ hE mode _).2 eq.le

theorem endTable_minimum_rule_ULift
    {a : Ordinal.{0}} (L : LadderSystem.{0})
    {J I : Type} {Y : I→Type} [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) :
    endNumberMinimum (a:=a) L (S∘ULift.down : ULift.{u} I→Set J) (T∘ULift.down)
      (fun i=>Q i.down) = endNumberMinimum (a:=a) L S T Q := by
  let S' : ULift.{u} I→Set J := S∘ULift.down
  let T' : ULift.{u} I→Set J := T∘ULift.down
  let Q' : ∀ i : ULift.{u} I,Chapter1.Relation (Y i.down) := fun i=>Q i.down
  have he : CutAdmissible (a:=a) L S' T' Q' = CutAdmissible (a:=a) L S T Q := by
    funext j
    apply propext
    constructor
    · rintro ⟨hh,hj⟩
      exact ⟨hh,fun i=>hj (ULift.up i)⟩
    · rintro ⟨hh,hj⟩
      exact ⟨hh,fun i=>hj i.down⟩
  have hr (U : Set J) : ResidualCut a L S' T' Q' U = ResidualCut a L S T Q U := by
    unfold ResidualCut
    rw [he]
  have cover {W : Type 1} (j : W→J→Ordinal.{0}) :
      EndNumberCover (a:=a) L S' T' Q' j ↔ EndNumberCover (a:=a) L S T Q j := by
    unfold EndNumberCover
    simp only [he,hr]
  unfold endNumberMinimum
  congr 1
  ext c
  constructor
  · rintro ⟨W,hn,rfl,j,hj⟩
    exact ⟨W,hn,rfl,j,(cover j).1 hj⟩
  · rintro ⟨W,hn,rfl,j,hj⟩
    exact ⟨W,hn,rfl,j,(cover j).2 hj⟩

/-- All height-omega systems on countably many indices, with at most
theta actual rules. A positive-mode family tests precisely the jumps,
as in 18.4.1; the other modes test all targets. -/
def EndTableCollapse (θ : Cardinal.{u}) (mode : EndNumberScore) : Prop :=
  ∀ (J : Type) [Countable J] (I : Type u) (Y : I→Type)
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)), (∀ i y,Q i y y) →
    EndTableCanonicalEquiv E →
    Cardinal.mk I≤θ →
    EndTableAdmitsTestingSize.{0,u,0,0,0} E S T Q mode ℵ₀ →
    EndTableAdmitsTestingSize.{0,u,0,0,0} E S T Q mode 1

theorem printed_endTable_collapse_iff_small (θ : Cardinal.{u}) (mode : EndNumberScore) :
    EndTableCollapse θ mode ↔ θ<Cardinal.lift.{u} printedBoundingNumber := by
  constructor
  · intro collapse
    by_contra! large
    let L := (instantiatedPrintedIntervalTheorem ω endTable_countableHeightOmega).L
    obtain ⟨F,r,hF,hm⟩ := printed_endBounding_sharp endTable_countableHeightOmega (a:=ω) le_rfl
    let ell := endNumberFirstBlock (ω : Ordinal.{0})
    let V := Option (EndBoundingStripBank F)
    let I := ULift.{u} V
    let Y (i : I) := EndBoundingStripType L ell r i.down
    let _ : ∀ i,MeasurableSpace (Y i) := fun i=>inferInstanceAs (MeasurableSpace (EndBoundingStripType L ell r i.down))
    let _ : ∀ i,Nonempty (Y i) :=
      fun i=>endNumberBoundNonempty L ell r (endBoundingStripTag i.down)
    let Q : ∀ i : I,Chapter1.Relation (Y i) := fun i=>endBoundingStripQ L ell r i.down
    let S : I→Set (ℕ×ℕ) := endBoundingStripS∘ULift.down
    let T : I→Set (ℕ×ℕ) := endBoundingStripT∘ULift.down
    let X := (FS L ω).carrier
    let _ : StandardBorelSpace X := fsStandard L ω
    let E : Chapter1.Relation X := (FS L ω).rel
    have ee : Chapter1.Reduces (FS L ω).rel E ∧ Chapter1.Reduces E (FS L ω).rel :=
      ⟨⟨id,measurable_id,fun _ _=>Iff.rfl⟩,⟨id,measurable_id,fun _ _=>Iff.rfl⟩⟩
    have hQ : ∀ i y,Q i y y := fun i=> (endBoundingStripEquiv L ell r i.down).refl
    have rules : Cardinal.mk I≤θ := by
      change Cardinal.mk (ULift.{u} V)≤θ
      rw [Cardinal.mk_uLift,show Cardinal.mk V=printedBoundingNumber from hF]
      exact large
    have mass : endNumberMinimum (a:=ω) L S T Q=ℵ₀ :=
      (endTable_minimum_rule_ULift L (endBoundingStripS (F:=F)) endBoundingStripT
        (endBoundingStripQ L ell r)).trans hm
    have eq := endTable_testing_size_iff.{0,u,0,0,0} E S T Q hQ ee mode
    have count := (eq _).2 mass.le
    have one := (eq _).1 (collapse _ I Y X E S T Q hQ ee rules count)
    exact Cardinal.one_lt_aleph0.not_ge (mass ▸ one)
  · intro small J _ I Y _ _ X _ _ E S T Q hQ hE hI
    exact endTable_small_rule_system_collapses.{0,u,0,0,0} E S T Q hQ hE mode (hI.trans_lt small)

theorem printed_unequal_axes_and_countable_tests_18_4_3
    {κ θ : Cardinal.{u}} (hs : κ.IsSingular) (sl : κ.IsStrongLimit)
    (hc : κ.ord.cof=ℵ₀) (hinf : ℵ₀≤θ) (hle : θ≤κ)
    (mode : EndNumberScore) :
    EndTableUniversal κ θ ↔ EndTableCollapse θ mode :=
  (printed_endTable_decoder_iff_small hs sl hc hinf hle).trans (printed_endTable_collapse_iff_small θ mode).symm

#print axioms endTable_testing_size_iff
#print axioms endTable_small_rule_system_collapses
#print axioms printed_endTable_collapse_iff_small
#print axioms printed_unequal_axes_and_countable_tests_18_4_3
end
end InvariantsUniversality.Chapter18
