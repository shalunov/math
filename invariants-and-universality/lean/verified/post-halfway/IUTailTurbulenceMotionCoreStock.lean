import IUTailTurbulenceNearIdentityStock
import IUTSIInvariantReadToEPiStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open BorelCategory (sourceOrbit)
open ClosedBankErgodicity (measurable_continuousOn_residual isOpenMap_leftAction)
open NonarchimedeanTSI (exists_nat_topological_basis)
open scoped Classical Topology
noncomputable section
universe u v w t

variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {K : Type t} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nonempty X]
variable {Y : Type w} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction K Y] [ContinuousSMul K Y]

structure MotionCore (V : ℕ→OpenSubgroup K) (f : X→Y) where
  carrier : Set X
  residual_carrier : carrier∈residual X
  limitDomain : Set X
  limit_gdelta : IsGδ limitDomain
  limit_dense : Dense limitDomain
  carrier_limits : carrier⊆limitDomain
  limit_continuous : ContinuousOn f limitDomain
  orbit_visit : ∀ x∈carrier,∀ᵇ g : G,g • x∈carrier
  window : ∀ i x,x∈carrier→∃ (N : Set X) (W : Set G), IsOpen N ∧ x∈N ∧ IsOpen W ∧
    1∈W ∧ ∀ y∈N, y∈carrier→∀ᵇ g : G,g∈W→sourceOrbit (V i) (f y) (f (g • y))

theorem motionCore_exists (V : ℕ→OpenSubgroup K) {f : X→Y} (mf : Measurable f)
    (hF : ∀ (g : G) x,sourceOrbit K (f x) (f (g • x))) :
    Nonempty (MotionCore V f (G:=G)) := by
  obtain ⟨U,hU⟩ := exists_nat_topological_basis X
  have oU (m : ℕ) : IsOpen (U m) := hU.isOpen (mem_range_self m)
  have hE (i m : ℕ) : ∃ (N : Set X) (W : Set G),
      IsOpen N ∧ (Set.Nonempty (U m)→N.Nonempty) ∧ N⊆U m ∧ IsOpen W ∧ 1∈W ∧
      ∀ᵇ p : X×G,p.1∈N→p.2∈W→sourceOrbit (V i) (f p.1) (f (p.2 • p.1)) := by
    by_cases h : (U m).Nonempty
    · obtain ⟨N,W,oN,nN,hN,oW,hW,hr⟩ := openSubgroup_residual_motion_window (V i) mf hF (oU m) h
      exact ⟨N,W,oN,fun _=>nN,hN,oW,hW,hr⟩
    · exact ⟨∅,univ,isOpen_empty,fun p=>(h p).elim,empty_subset _,isOpen_univ,trivial,
        Eventually.of_forall (fun _ h=>h.elim)⟩
  choose N W oN nN hN oW hW hr using hE
  let D (i : ℕ) : Set X := ⋃ m,N i m
  have hD (i : ℕ) : Dense (D i) := dense_iff_inter_open.mpr (fun A oA hA=>by
    obtain ⟨x,hx⟩ := hA
    obtain ⟨_,⟨m,rfl⟩,hxU,hUA⟩ := hU.exists_subset_of_mem_open hx oA
    obtain ⟨y,hy⟩ := nN i m ⟨x,hxU⟩
    exact ⟨y,hUA (hN i m hy),mem_iUnion.mpr ⟨m,hy⟩⟩)
  have rD (i : ℕ) : D i∈residual X := residual_of_dense_Gδ (isOpen_iUnion (oN i)).isGδ (hD i)
  let R (i m : ℕ) : Set X :=
    {x | ∀ᵇ g : G,x∈N i m→g∈W i m→sourceOrbit (V i) (f x) (f (g • x))}
  have rR (i m : ℕ) : R i m∈residual X :=
    TauCeti.eventually_eventually_left_of_mem_residual (hr i m)
  obtain ⟨A,rA,cA⟩ := measurable_continuousOn_residual mf
  obtain ⟨B,hB,gB,dB⟩ := mem_residual.mp rA
  let C₀ := B∩(⋂ i,D i)∩(⋂ i,⋂ m,R i m)
  have r₀ : C₀∈residual X := inter_mem
    (inter_mem (residual_of_dense_Gδ gB dB) (countable_iInter_mem.mpr rD))
    (countable_iInter_mem.mpr (fun i=>countable_iInter_mem.mpr (rR i)))
  let Cstar : Set X := {x | ∀ᵇ g : G,g • x∈C₀}
  have rstar : Cstar∈residual X := TauCeti.eventually_eventually_right_of_mem_residual
    ((tendsto_residual_of_isOpenMap continuous_smul isOpenMap_leftAction).eventually r₀)
  let C := C₀∩Cstar
  refine ⟨{
    carrier := C
    residual_carrier := inter_mem r₀ rstar
    limitDomain := B
    limit_gdelta := gB
    limit_dense := dB
    carrier_limits := fun _ hx=>hx.1.1.1
    limit_continuous := cA.mono hB
    orbit_visit := ?_
    window := ?_ }⟩
  · intro x hx
    have hx' : ∀ᵇ g : G,g • x∈C₀ := hx.2
    filter_upwards [hx'] with s hs
    refine ⟨hs,?_⟩
    have h := (tendsto_residual_of_isOpenMap
      (Homeomorph.mulRight s).continuous (Homeomorph.mulRight s).isOpenMap).eventually hx'
    change ∀ᵇ g : G,g • (s • x)∈C₀
    change ∀ᵇ g : G,(g*s) • x∈C₀ at h
    simpa only [mul_smul] using h
  · intro i x hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp (mem_iInter.mp hx.1.1.2 i)
    refine ⟨N i m,W i m,oN i m,hm,oW i m,hW i m,?_⟩
    intro y hy hyC
    have hR : y∈R i m := mem_iInter.mp (mem_iInter.mp hyC.1.2 i) m
    change ∀ᵇ g : G,y∈N i m→g∈W i m→sourceOrbit (V i) (f y) (f (g • y)) at hR
    exact hR.mono (fun _ h=>h hy)

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.motionCore_exists
