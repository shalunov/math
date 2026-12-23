
module
public import SharpRepairFrontierSharp
import all SharpRepairFrontierSharp
public import SharpRepairFrontierMaps

public section
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

local instance : MeasurableSpace FrontierCircle := borel _
local instance : BorelSpace FrontierCircle := ⟨rfl⟩

/-- Below unit price the best guaranteed fraction is zero even on the
same eligible equal-prior circle examples: the identity reaches one,
while the empty start cannot gain positive mass. -/
theorem frontier_subunit_explicit (diffuse : Bool) (L : ℝ) (hL : L < 1) :
    let U := Fin 1 × FrontierCircle
    let a := equalRankPrior 0 frontierCircleLaw
    let I := a.map (fun (x : U) => (x,x))
    I.fst = a ∧ I.snd = a ∧ I univ = 1 ∧
      (∀ x : U, (x,x) ∈ frontierCircleLegal 0 diffuse) ∧
      (∀ (Q : Measure (U × U)) [IsFiniteMeasure Q],
        Q.toSignedMeasure.totalVariation.real univ ≤ L * Q.real univ → Q.real univ = 0) := by
  intro U a I
  have hI := equalRankIdentityGraph (n := 0) frontierCircleLaw
    (fun x y => diffuse = true ∨ x=y) (fun _ => Or.inr rfl)
  refine ⟨hI.1,hI.2.1,hI.2.2.1,frontierCircleLegal_identity 0 diffuse,?_⟩
  intro Q _ hCost
  have hb : Q.real univ ≤ (0 : Measure (U × U)).real univ :=
    sub_unit_price_cannot_increase 0 Q L hL (by simpa [Measure.real] using hCost)
  exact le_antisymm (by simpa [Measure.real] using hb) ENNReal.toReal_nonneg

#print axioms frontier_subunit_explicit

end InvariantsUniversality.Transport.Transfer
