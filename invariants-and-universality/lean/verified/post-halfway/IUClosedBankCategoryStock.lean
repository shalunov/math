import IUMarkedOrbitKechrisLouveauStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w

theorem measurable_continuousOn_residual {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Y : Type v} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X→Y} (mf : Measurable f) :
    ∃ C : Set X,C∈residual X ∧ ContinuousOn f C := by
  obtain ⟨D,hD,_,hDb⟩ := exists_countable_basis Y
  let : Countable D := hD.to_subtype
  choose U hU hEq using fun A : D=>((hDb.isOpen A.property).measurableSet.preimage mf).baireMeasurableSet.residualEq_isOpen
  let C : Set X := {x | ∀ A : D,f x∈A.val ↔ x∈U A}
  have hC : C∈residual X := eventually_countable_forall.mpr
    (fun A=>eventuallyEqSet_iff.mp (hEq A))
  refine ⟨C,hC,hDb.continuousOn_iff.mpr (fun A hA=>⟨U ⟨A,hA⟩,hU ⟨A,hA⟩,?_⟩)⟩
  ext x
  exact and_congr_left fun hx=>hx ⟨A,hA⟩

section Actions
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

def leftActionChart : (G×X) ≃ₜ (G×X) where
  toFun p := (p.1,p.1 • p.2)
  invFun p := (p.1,p.1⁻¹ • p.2)
  left_inv p := Prod.ext rfl (inv_smul_smul p.1 p.2)
  right_inv p := Prod.ext rfl (smul_inv_smul p.1 p.2)
  continuous_toFun := continuous_fst.prodMk (continuous_fst.smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd)

theorem isOpenMap_leftAction : IsOpenMap (fun p : G×X=>p.1 • p.2) :=
  isOpenMap_snd.comp (leftActionChart (G:=G) (X:=X)).isOpenMap

end Actions

variable {P : Type u} {Q : Type v} [TopologicalSpace P] [TopologicalSpace Q]
  [BaireSpace (P×Q)] [MeasurableSpace (P×Q)] [BorelSpace (P×Q)]

theorem find_residual_rectangle (A : ℕ→Set (P×Q)) (mA : ∀ n,MeasurableSet (A n))
    {O : Set (P×Q)} (oO : IsOpen O) (nO : O.Nonempty) (hO : O⊆⋃ n,A n) :
    ∃ (n : ℕ) (V : Set P) (U : Set Q),IsOpen V ∧ IsOpen U ∧ V.Nonempty ∧ U.Nonempty ∧
      V×ˢU⊆O ∧ ∀ᵇ p : P×Q,p∈V×ˢU→p∈A n := by
  have hb : ∃ n,¬IsMeagre (O∩A n) := by
    by_contra! hf
    apply not_isMeagre_of_isOpen oO nO
    apply (isMeagre_iUnion hf).mono
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hO hp)
    exact mem_iUnion.mpr ⟨n,hp,hn⟩
  obtain ⟨n,hn⟩ := hb
  obtain ⟨D,oD,hD⟩ := (oO.measurableSet.inter (mA n)).baireMeasurableSet.residualEq_isOpen
  have he := eventuallyEqSet_iff.mp hD
  have hN : ((O∩A n)∩D).Nonempty := by
    by_contra h
    apply hn
    change ∀ᵇ p : P×Q,p∉O∩A n
    exact he.mono fun p hp hpa=>h ⟨p,hpa,hp.mp hpa⟩
  obtain ⟨p,hp⟩ := hN
  obtain ⟨V,U,hV,hU,hpV,hpU,hsub⟩ :=
    (isOpen_prod_iff.mp (oO.inter oD)) p.1 p.2 ⟨hp.1.1,hp.2⟩
  refine ⟨n,V,U,hV,hU,⟨p.1,hpV⟩,⟨p.2,hpU⟩,hsub.trans inter_subset_left,?_⟩
  exact he.mono fun q hq hqVU=>(hq.mpr (hsub hqVU).2).2

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.measurable_continuousOn_residual
#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.find_residual_rectangle
