import IUTailTurbulenceClassPairStock
import IUTailTurbulenceOpenSubgroupStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open BorelCategory (sourceOrbit)
open Chapter4.AnalyticBaire (analytic_baire)
open scoped Classical Topology
noncomputable section
universe u v w t

variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
variable {K : Type t} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
variable {X : Type w} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction K Y] [ContinuousSMul K Y]

theorem subgroup_orbit_pair_residual_rectangle (V : OpenSubgroup K) {f : X→Y} (mf : Measurable f)
    (hF : ∀ (g : G) x,sourceOrbit K (f x) (f (g • x)))
    {U₀ : Set X} (oU₀ : IsOpen U₀) (nU₀ : U₀.Nonempty)
    {D₀ : Set G} (oD₀ : IsOpen D₀) (nD₀ : D₀.Nonempty) :
    ∃ (U : Set X) (D : Set G),IsOpen U ∧ U.Nonempty ∧ U⊆U₀ ∧ IsOpen D ∧ D.Nonempty ∧ D⊆D₀ ∧
      ∀ᵇ p : X×(G×G),p.1∈U→p.2.1∈D→p.2.2∈D→sourceOrbit V (f (p.2.1 • p.1)) (f (p.2.2 • p.1)) := by
  let R : Set (X×(G×G)) := {p | sourceOrbit V (f (p.2.1 • p.1)) (f (p.2.2 • p.1))}
  let O := U₀×ˢ(D₀×ˢD₀)
  have mR : BaireMeasurableSet R := analytic_baire (openSubgroup_pair_pullback_analytic V mf)
  have oO : IsOpen O := oU₀.prod (oD₀.prod oD₀)
  have hN : ¬IsMeagre (R∩O) := by
    intro h
    have hh := TauCeti.eventually_eventually_left_of_mem_residual h
    obtain ⟨x,hx,hsec⟩ := (dense_of_mem_residual hh).inter_open_nonempty U₀ oU₀ nU₀
    change ∀ᵇ p : G×G, (x,p)∉R∩O at hsec
    obtain ⟨c,hc⟩ := openSubgroup_names_orbit V (f x)
    exact (nonmeagre_pair_of_countable_named_classes (sourceOrbit V) (fun g : G=>f (g • x)) c oD₀ nD₀
      (fun g _=>hc _ (hF g x))
      (fun i=>analytic_baire (openSubgroup_one_orbit_pullback_analytic V
        (mf.comp ((continuous_id.smul continuous_const).measurable)) (c i))))
      (hsec.mono (fun p hp hp'=>hp ⟨hp'.1,hx,hp'.2⟩))
  obtain ⟨P,oP,hP⟩ := (mR.inter oO.baireMeasurableSet).residualEq_isOpen
  have hR : ∀ᵇ p : X×(G×G),(p∈R∩O)↔p∈P := eventuallyEqSet_iff.mp hP
  have hp : ((R∩O)∩P).Nonempty := by
    by_contra h
    apply hN
    exact hR.mono (fun p e hp=>h ⟨p,hp,e.mp hp⟩)
  obtain ⟨p,hp₁,hp₂⟩ := hp
  obtain ⟨U,J,oU,oJ,hpU,hpJ,hJU⟩ := isOpen_prod_iff.mp (oO.inter oP) p.1 p.2 ⟨hp₁.2,hp₂⟩
  obtain ⟨D,L,oD,oL,hpD,hpL,hDL⟩ := isOpen_prod_iff.mp oJ p.2.1 p.2.2 hpJ
  have hSub (x : X) (g k : G) (hx : x∈U) (hg : g∈D) (hk : k∈L) :
      (x,g,k)∈O∩P := hJU ⟨hx,hDL ⟨hg,hk⟩⟩
  let e := Homeomorph.prodAssoc X G G
  have hT : ∀ᵇ p : (X×G)×G,p.1.1∈U→p.1.2∈D→p.2∈L→
      sourceOrbit V (f (p.1.2 • p.1.1)) (f (p.2 • p.1.1)) := by
    have he := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually hR
    exact he.mono (fun p hp hx hg hk=>(hp.mpr (hSub p.1.1 p.1.2 p.2 hx hg hk).2).1)
  have hKU := TauCeti.eventually_eventually_right_of_mem_residual hT
  obtain ⟨k,hk,hE⟩ := (dense_of_mem_residual hKU).inter_open_nonempty L oL ⟨p.2.2,hpL⟩
  change ∀ᵇ p : X×G,p.1∈U→p.2∈D→k∈L→sourceOrbit V (f (p.2 • p.1)) (f (k • p.1)) at hE
  have hOne : ∀ᵇ p : X×G,p.1∈U→p.2∈D→sourceOrbit V (f (p.2 • p.1)) (f (k • p.1)) :=
    hE.mono (fun _ e hx hg=>e hx hg hk)
  have hOne₁ := (tendsto_residual_of_isOpenMap (continuous_fst.comp e.symm.continuous)
    (isOpenMap_fst.comp e.symm.isOpenMap)).eventually hOne
  let sw : X×(G×G) ≃ₜ X×(G×G) := (Homeomorph.refl X).prodCongr (Homeomorph.prodComm G G)
  have hOne₂ := (tendsto_residual_of_isOpenMap sw.continuous sw.isOpenMap).eventually hOne₁
  refine ⟨U,D,oU,⟨p.1,hpU⟩,fun x hx=>(hSub x _ _ hx hpD hpL).1.1,oD,⟨p.2.1,hpD⟩,
    fun g hg=>(hSub _ g _ hpU hg hpL).1.2.1,?_⟩
  filter_upwards [hOne₁,hOne₂] with q h₁ h₂
  intro hx hg hh
  exact (sourceOrbit V).trans (h₁ hx hg) ((sourceOrbit V).symm (h₂ hx hh))

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.subgroup_orbit_pair_residual_rectangle
