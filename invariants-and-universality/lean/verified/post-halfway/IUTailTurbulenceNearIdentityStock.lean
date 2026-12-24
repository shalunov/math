import IUTailTurbulencePairRectangleStock
import IUClosedBankCategoryStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open BorelCategory (sourceOrbit)
open scoped Classical Topology
noncomputable section
universe u v w t

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Raw change of base from (x,g,h) to (gx,hg⁻¹,g). -/
def motionBaseChange : (X×(G×G)) ≃ₜ ((X×G)×G) where
  toFun p := ((p.2.1 • p.1,p.2.2 * p.2.1⁻¹),p.2.1)
  invFun p := (p.2⁻¹ • p.1.1,p.2,p.1.2*p.2)
  left_inv _p := Prod.ext (inv_smul_smul _ _) (Prod.ext rfl (inv_mul_cancel_right _ _))
  right_inv _p := Prod.ext (Prod.ext (smul_inv_smul _ _) (mul_inv_cancel_right _ _)) rfl
  continuous_toFun :=
    ((continuous_snd.fst.smul continuous_fst).prodMk
      (continuous_snd.snd.mul continuous_snd.fst.inv)).prodMk continuous_snd.fst
  continuous_invFun :=
    (continuous_snd.inv.smul continuous_fst.fst).prodMk
      (continuous_snd.prodMk (continuous_fst.snd.mul continuous_snd))

variable [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {K : Type t} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
variable {Y : Type w} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction K Y] [ContinuousSMul K Y]

theorem openSubgroup_residual_motion_window (V : OpenSubgroup K) {f : X→Y} (mf : Measurable f)
    (hF : ∀ (g : G) x,sourceOrbit K (f x) (f (g • x)))
    {O : Set X} (oO : IsOpen O) (nO : O.Nonempty) :
    ∃ (N : Set X) (W : Set G),IsOpen N ∧ N.Nonempty ∧ N⊆O ∧ IsOpen W ∧ 1∈W ∧
      ∀ᵇ p : X×G,p.1∈N→p.2∈W→sourceOrbit V (f p.1) (f (p.2 • p.1)) := by
  obtain ⟨x,hx⟩ := nO
  let θ : X×G→X := fun p=>p.2 • p.1
  have cθ : Continuous θ := continuous_snd.smul continuous_fst
  have hθ : (x,1)∈θ ⁻¹' O := by simpa only [θ,mem_preimage,one_smul] using hx
  obtain ⟨U₀,D₀,oU₀,oD₀,hx₀,h₁,hθsub⟩ :=
    isOpen_prod_iff.mp (oO.preimage cθ) x (1:G) hθ
  obtain ⟨U,D,oU,nU,hU,oD,nD,hD,hR⟩ :=
    subgroup_orbit_pair_residual_rectangle V mf hF oU₀ ⟨x,hx₀⟩ oD₀ ⟨1,h₁⟩
  let A := U×ˢ(D×ˢD)
  let e : (X×(G×G)) ≃ₜ ((X×G)×G) := motionBaseChange
  have r : ∀ᵇ p : (X×G)×G,e.symm p∈A→sourceOrbit V (f p.1.1) (f (p.1.2 • p.1.1)) := by
    filter_upwards [(tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually hR]
      with p hp hA
    have h := hp hA.1 hA.2.1 hA.2.2
    change sourceOrbit V (f (p.2 • p.2⁻¹ • p.1.1))
      (f ((p.1.2*p.2) • p.2⁻¹ • p.1.1)) at h
    simpa only [smul_inv_smul,mul_smul] using h
  obtain ⟨u,hu⟩ := nU
  obtain ⟨d,hd⟩ := nD
  let O' : Set ((X×G)×G) := e.symm ⁻¹' A
  have oO' : IsOpen O' := (oU.prod (oD.prod oD)).preimage e.symm.continuous
  have hO : ((d • u,1),d)∈O' := by
    change (d⁻¹ • d • u,d,1*d)∈U×ˢ(D×ˢD)
    simpa only [inv_smul_smul,one_mul,mem_prod] using And.intro hu (And.intro hd hd)
  obtain ⟨Q,L,oQ,oL,hQ,hL,hQL⟩ := isOpen_prod_iff.mp oO' (d • u,1) d hO
  obtain ⟨N,W,oN,oW,hN,hW,hNW⟩ := isOpen_prod_iff.mp oQ (d • u) (1:G) hQ
  have hAll (y : X) (g k : G) (hy : y∈N) (hg : g∈W) (hk : k∈L) :
      e.symm ((y,g),k)∈A := hQL ⟨hNW ⟨hy,hg⟩,hk⟩
  have hNO : N⊆O := fun y hy=>by
    have hh := hAll y 1 d hy hW hL
    have h1 : d⁻¹ • y∈U := hh.1
    have h2 : d∈D := hh.2.1
    have hy' : (d⁻¹ • y,d)∈θ ⁻¹' O := hθsub ⟨hU h1,hD h2⟩
    simpa only [θ,mem_preimage,smul_inv_smul] using hy'
  have rKU := TauCeti.eventually_eventually_right_of_mem_residual r
  obtain ⟨k,hk,hk'⟩ := (dense_of_mem_residual rKU).inter_open_nonempty L oL ⟨d,hL⟩
  change ∀ᵇ p : X×G,e.symm (p,k)∈A→sourceOrbit V (f p.1) (f (p.2 • p.1)) at hk'
  refine ⟨N,W,oN,⟨d • u,hN⟩,hNO,oW,hW,?_⟩
  filter_upwards [hk'] with q hq hqx hqg
  exact hq (hAll q.1 q.2 k hqx hqg hk)

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.openSubgroup_residual_motion_window
