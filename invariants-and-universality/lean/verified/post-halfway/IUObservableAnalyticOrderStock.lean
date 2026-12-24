module

public import AnalyticQuotaStandard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

public section
open Set Function Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.HKLColoring
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.ObservableOrder

def OrderAbove {Z : Type*} (Q : Z→Z→Prop) (A : Set Z) : Set Z :=
  {z | ∃ x∈A,Q x z}
def OrderBelow {Z : Type*} (Q : Z→Z→Prop) (B : Set Z) : Set Z :=
  {z | ∃ y∈B,Q z y}
def IsOrderUpset {Z : Type*} (Q : Z→Z→Prop) (W : Set Z) : Prop :=
  ∀ ⦃x y⦄,x∈W→Q x y→y∈W

theorem analytic_orderAbove {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    (Q : Z→Z→Prop) (hQ : AnalyticSet {p : Z×Z | Q p.1 p.2})
    (A : Set Z) (hA : AnalyticSet A) : AnalyticSet (OrderAbove Q A) := by
  have H := (analytic_inter (hA.preimage (continuous_fst : Continuous (Prod.fst : Z×Z→Z))) hQ).image_of_continuous (continuous_snd : Continuous (Prod.snd : Z×Z→Z))
  convert H using 1
  ext z
  exact ⟨fun ⟨x,hx,h⟩=>⟨(x,z),⟨hx,h⟩,rfl⟩,fun ⟨⟨x,y⟩,⟨hx,h⟩,e⟩=>⟨x,hx,e ▸ h⟩⟩

theorem analytic_orderBelow {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    (Q : Z→Z→Prop) (hQ : AnalyticSet {p : Z×Z | Q p.1 p.2})
    (B : Set Z) (hB : AnalyticSet B) : AnalyticSet (OrderBelow Q B) := by
  have H := (analytic_inter (hB.preimage (continuous_snd : Continuous (Prod.snd : Z×Z→Z))) hQ).image_of_continuous (continuous_fst : Continuous (Prod.fst : Z×Z→Z))
  convert H using 1
  ext z
  exact ⟨fun ⟨y,hy,h⟩=>⟨(z,y),⟨hy,h⟩,rfl⟩,fun ⟨⟨x,y⟩,⟨hy,h⟩,e⟩=>⟨y,hy,e ▸ h⟩⟩

/-- Borel separation by a true analytic-preorder upset. This is not
merely separation modulo a particular law, or relative to a conull set. -/
theorem analytic_preorder_borel_upset_separator {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Q : Z→Z→Prop) (hQr : ∀ x,Q x x) (hQt : ∀ {x y z},Q x y→Q y z→Q x z)
    (hQ : AnalyticSet {p : Z×Z | Q p.1 p.2})
    (A B : Set Z) (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hAB : ∀ x∈A,∀ y∈B,¬Q x y) :
    ∃ W : Set Z,MeasurableSet W ∧ A⊆W ∧ Disjoint W B ∧ IsOrderUpset Q W := by
  let D := OrderBelow Q B
  have hD : AnalyticSet D := analytic_orderBelow Q hQ B hB
  have hAd : Disjoint (OrderAbove Q A) D := disjoint_left.mpr (by
    intro z hz hd
    obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy,hf⟩ := hd
    exact hAB x hx y hy (hQt he hf))
  obtain ⟨S₀,h0,d0,m0⟩ := (analytic_orderAbove Q hQ A hA).measurablySeparable hD hAd
  let Carrier := {S : Set Z // MeasurableSet S ∧ Disjoint S D}
  have step (S : Carrier) : ∃ T : Carrier,OrderAbove Q S.1⊆T.1 := by
    have hd : Disjoint (OrderAbove Q S.1) D := disjoint_left.mpr (by
      intro z hz hd
      obtain ⟨x,hx,he⟩ := hz
      obtain ⟨y,hy,hf⟩ := hd
      exact disjoint_left.mp S.2.2 hx ⟨y,hy,hQt he hf⟩)
    obtain ⟨T,hT,dT,mT⟩ := (analytic_orderAbove Q hQ S.1 S.2.1.analyticSet).measurablySeparable hD hd
    exact ⟨⟨T,mT,dT.symm⟩,hT⟩
  let C : ℕ→Carrier := Nat.rec ⟨S₀,m0,d0.symm⟩ (fun _ S=>(step S).choose)
  let W := ⋃ n,(C n).1
  refine ⟨W,MeasurableSet.iUnion fun n=>(C n).2.1,?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨0,h0 ⟨x,hx,hQr x⟩⟩
  · exact disjoint_left.mpr (fun x hx hy=>
      let ⟨n,hn⟩ := mem_iUnion.mp hx
      disjoint_left.mp (C n).2.2 hn ⟨x,hy,hQr x⟩)
  · intro x y hx hxy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,(step (C n)).choose_spec ⟨x,hn,hxy⟩⟩

end InvariantsUniversality.InvariantChoice.ObservableOrder
end
#print axioms InvariantsUniversality.InvariantChoice.ObservableOrder.analytic_preorder_borel_upset_separator
