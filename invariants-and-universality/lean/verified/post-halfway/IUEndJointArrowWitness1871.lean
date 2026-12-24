import IUEndJointColorCopyBounds1872

universe u v w f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]

/-- A homogeneous reduction on its own range. A Borel enlargement of
that range is not required in the original ambient relation. -/
structure JointArrowWitness (E : Setoid X) (F : Setoid Z) (p : ℕ)
    (c : JointColorPair E.r→Fin p) where
  run : Z→X
  borel : Measurable run
  red : ∀ x y,F.r x y↔E.r (run x) (run y)
  color : Fin p
  mono : ∀ z : JointColorPair F.r,c (jointColorPairMap run red z)=color

def JointArrowWitness.InClass {E : Setoid X} {F : Setoid Z} {p : ℕ}
    {c : JointColorPair E.r→Fin p} (R : JointArrowWitness E F p c)
    {J : Type v} (K : J→Setoid X) (U : Set J) : Prop :=
  ∃ center : X,∀ z i,i∈U→(K i).r center (R.run z)

def JointArrowOn {b : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem b)
    (F : Setoid Z) (p : ℕ) : Prop :=
  ∀ c : PrintedInequivalentPair (printedDiagramSpec M.schedule)→Fin p,
    PrintedPairColoringValid M c→PrintedPairRestrictionFor M F.r 1 c

theorem jointArrow_comp_on_copy {b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) {E : Setoid X} {F : Setoid Z}
    (hNE : ∃ z t : Z,¬F.r z t) (p : ℕ) (hArrow : JointArrowOn M F p)
    {J : Type v} {K : J→Setoid X} {U : Set J} (P : JointColorCopy M E K U)
    (c : JointColorPair E.r→Fin p) (hc : JointColorValid E.r c) :
    ∃ (R : JointArrowWitness E F p c) (f : Z→ActualDiagram M),
      (∀ z,R.run z=P.map (f z)) ∧ R.InClass K U := by
  let q := c ∘ jointColorPairMap P.map P.rel
  have hq : PrintedPairColoringValid M q := jointColorValid_pull hc P.map P.borel P.rel
  obtain ⟨B,_,⟨f,mf,inside,red⟩,V,vCard,vHas⟩ := hArrow q hq
  have colors (z : JointColorPair F.r) : q (jointColorPairMap f red z)∈V :=
    vHas _ (inside (mem_range_self z.1.1)) (inside (mem_range_self z.1.2))
  obtain ⟨z,t,ht⟩ := hNE
  let s := q (jointColorPairMap f red ⟨(z,t),ht⟩)
  have hs : s∈V := colors _
  let r := P.map∘f
  have hr (x y : Z) : F.r x y↔E.r (r x) (r y) := (red x y).trans (P.rel (f x) (f y))
  have hmono (z : JointColorPair F.r) : c (jointColorPairMap r hr z)=s :=
    Finset.card_le_one.mp vCard _ (colors z) _ hs
  exact ⟨⟨r,P.borel.comp mf,hr,s,hmono⟩,f,fun _=>rfl,
    ⟨P.center,fun z i hi=>P.joint i hi (f z)⟩⟩

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrow_comp_on_copy
