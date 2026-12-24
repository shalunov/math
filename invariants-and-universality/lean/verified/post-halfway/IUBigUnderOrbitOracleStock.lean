import IUBorelCategoryStock

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
variable {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]

def bigUnder (P : Set (X×Y)) (x : X) (y : Y) : Prop :=
  ¬IsMeagre {g : G | (x,g • y)∈P}

omit [IsTopologicalGroup G] in
theorem bigUnder_borel (P : Set (X×Y)) (hP : MeasurableSet P)
    (mact : Measurable (fun p : G×Y=>p.1 • p.2)) :
    MeasurableSet {p : X×Y | bigUnder (G:=G) P p.1 p.2} := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let f (v : (X×Y)×G) : X×Y := (v.1.1,v.2 • v.1.2)
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk
    (mact.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h := measurableSet_largeParameters (hP.preimage hf) (isOpen_univ : IsOpen (univ : Set G))
  have hEq : largeParameters (f ⁻¹' P) (univ : Set G) =
      {p : X×Y | bigUnder (G:=G) P p.1 p.2} := by
    ext p
    change ¬ IsMeagre (((fun g : G=>(p,g)) ⁻¹' (f ⁻¹' P))∩univ) ↔
      ¬ IsMeagre {g : G | (p.1,g • p.2)∈P}
    rw [inter_univ]
    rfl
  exact hEq ▸ h

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] in
theorem bigUnder_rebase (P : Set (X×Y)) (x : X) (y : Y) (g : G) :
    bigUnder (G:=G) P x (g • y) ↔ bigUnder (G:=G) P x y := by
  let h := Homeomorph.mulRight g
  have he : {k : G | (x,k • (g • y))∈P} =
      h ⁻¹' {k : G | (x,k • y)∈P} := by
    ext k
    change (x,k • (g • y))∈P ↔ (x,(k*g) • y)∈P
    rw [mul_smul]
  unfold bigUnder
  rw [he]
  apply not_congr
  constructor
  · intro hm
    have ht := hm.preimage_of_isOpenMap h.symm.continuous h.symm.isOpenMap
    change IsMeagre (h.symm ⁻¹' (h ⁻¹' _)) at ht
    simpa only [←preimage_comp,Homeomorph.self_comp_symm,preimage_id] using ht
  · exact fun hm=>hm.preimage_of_isOpenMap h.continuous h.isOpenMap

def positiveRelation (P : Set (X×Y)) : Set (X×Y) :=
  {p | p∈P ∧ bigUnder (G:=G) P p.1 p.2}

omit [IsTopologicalGroup G] in
theorem positiveRelation_borel (P : Set (X×Y)) (hP : MeasurableSet P)
    (mact : Measurable (fun p : G×Y=>p.1 • p.2)) :
    MeasurableSet (positiveRelation (G:=G) P) :=
  hP.inter (bigUnder_borel P hP mact)

theorem relative_bigUnder_oracle {P : Set (X×Y)} (hP : MeasurableSet P)
    (mact : Measurable (fun p : G×Y=>p.1 • p.2))
    (hOrbit : ∀ x y z,(x,y)∈P→(x,z)∈P→∃ g : G,g • y=z)
    {Q : Set (X×Y)} (hQ : MeasurableSet Q) :
    ∃ C : Set X,MeasurableSet C ∧
      ∀ x y,(x,y)∈positiveRelation (G:=G) P→(x∈C ↔ bigUnder (G:=G) Q x y) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let R := positiveRelation (G:=G) P
  have hR : MeasurableSet R := positiveRelation_borel P hP mact
  let S : Set (X×Y) := {p | bigUnder (G:=G) Q p.1 p.2}
  have hS : MeasurableSet S := bigUnder_borel Q hQ mact
  have hpos : AnalyticSet (Prod.fst '' (R∩S)) :=
    (hR.inter hS).analyticSet.image_of_continuous continuous_fst
  have hneg : AnalyticSet (Prod.fst '' (R∩Sᶜ)) :=
    (hR.inter hS.compl).analyticSet.image_of_continuous continuous_fst
  have hDis : Disjoint (Prod.fst '' (R∩S)) (Prod.fst '' (R∩Sᶜ)) :=
    Set.disjoint_left.mpr fun x hx hy=>by
      obtain ⟨⟨x₁,y⟩,⟨hy1,hy2⟩,rfl⟩ := hx
      obtain ⟨⟨x₂,z⟩,⟨hz1,hz2⟩,rfl⟩ := hy
      obtain ⟨g,rfl⟩ := hOrbit _ _ _ hy1.1 hz1.1
      exact hz2 ((bigUnder_rebase Q _ _ g).mpr hy2)
  obtain ⟨C,hCpos,hCneg,hC⟩ := hpos.measurablySeparable hneg hDis
  refine ⟨C,hC,fun x y hxy=>?_⟩
  constructor
  · intro hx
    by_contra h'
    exact (Set.disjoint_left.mp hCneg) ⟨(x,y),⟨hxy,h'⟩,rfl⟩ hx
  · intro h
    exact hCpos ⟨(x,y),⟨hxy,h⟩,rfl⟩

end
end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.relative_bigUnder_oracle
