module
public import OrdinaryDisplacedEnergy16
public import WeightedHolomorphicStrip15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal Function
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Weighted15
variable {e n:ℕ}{X:Set (Vec n)}{π:Vec n→Vec e}
theorem cut_graph_mass_all (B:TraceBank X π)(L:(Vec e→Vec n)→Vec e→ℝ≥0∞)
    (K Z:Set (Vec n))(kM:MeasurableSet K)(zM:MeasurableSet Z)(sub:Z⊆K)
    (w:Vec n→ℝ≥0∞)(b:ℝ≥0∞)(fin:b≠⊤)(bound:∀x∈K,w x≤b)(zero:∀x∈K,x∉Z→w x=0):
    B.graphMeasure (fun χ t=>w (χ t)*L χ t) K ≤ b*B.graphMeasure L Z:=by
  rw [B.graphMeasure_apply _ _ kM,B.graphMeasure_apply _ _ zM,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro i
  let g:=B.g i.1 i.2
  have sm:B.piece Z i⊆B.piece K i:=fun _ h=>⟨h.1,sub h.2⟩
  calc _ ≤ ∫⁻u in B.piece K i,(B.piece Z i).indicator (fun y=>b*L g y) u:=by
             apply setLIntegral_mono' (B.piece_meas kM i)
             intro u hu; by_cases hz:u∈B.piece Z i
             · rw [indicator_of_mem hz];exact mul_le_mul_left (bound _ hu.2) _
             · rw [indicator_of_notMem hz,zero _ hu.2 (fun h=>hz ⟨hu.1,h⟩),zero_mul]
       _ = _:=by rw [lintegral_indicator (B.piece_meas zM i),Measure.restrict_restrict (B.piece_meas zM i),inter_eq_left.mpr sm,lintegral_const_mul' _ _ fin]


/-- Uniform local mass for arbitrary algebraic projection/determinant on a
genuine bank, once its chosen real normal rows lie in an ε-strip. Allows
zero weights, repeated rows, rank deficiency and singular algebraic sets. -/
theorem scaled_strip_mass {X:Set (Vec n)}(pr:ClosedPrime X)(dim:¬AtLeast X id (e+1))(p:Fin e→Normal14.BP n)
    (B:TraceBank X π)(K:Set (Vec n))(km:MeasurableSet K)(J:Finset (Fin e))(R C a:ℝ)(cp:0≤C):
    ∃M:ℝ≥0∞,M≠⊤ ∧ ∀ε:ℝ,0<ε→∀w:Vec n→ℝ≥0∞,
    (∀x∈K,w x≤ENNReal.ofReal a/(ENNReal.ofReal ε)^J.card)→
    (∀x∈K,(fun j=>eval x (p j))∉stripBox J R C ε→w x=0)→
    B.graphMeasure (fun g v=>w (g v)*detDensity (Weighted15.projected p g) v^2) K≤M:=by
  obtain ⟨D,bd⟩:=holomorphic_strip_atlas X pr dim p
  let M:ℝ≥0∞:=D*stripBoxConst J R C
  refine ⟨ENNReal.ofReal a*M,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) (stripBoxConst_ne_top J R C)),?_⟩
  intro ε ep w cap zero
  let Z:=K∩(fun x:Vec n=>fun j=>eval x (p j)) ⁻¹' stripBox J R C ε
  have mz:MeasurableSet Z:=km.inter ((stripBox_meas ..).preimage (continuous_pi (fun j=>(p j).continuous_eval)).measurable)
  let F:=fun g v=>detDensity (Weighted15.projected p g) v^2
  have bound:B.graphMeasure F Z≤M*(ENNReal.ofReal ε)^J.card:=by
    rw [B.graphMeasure_apply F Z mz]
    apply bd (fun i:B.Index=>B.Ω i.1) (B.piece Z) (fun i=>B.g i.1 i.2) (fun i=>B.opn _) (B.piece_meas mz) (fun i _ x=>B.sub _ x.1) B.graphs.1
      (fun i=> (B.graphs.2.1 i).mono inter_subset_left) (fun i=>(B.graphs.2.2.1 i).mono_left inter_subset_left)
      (fun i j ij=>(B.graphs.2.2.2 ij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)) J R C ε cp
    exact fun i _ hu=>hu.2.2
  let E:=(ENNReal.ofReal ε)^J.card
  have e0:E≠0:=pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr ep)
  have et:E≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have cut:=cut_graph_mass_all B F K Z km mz inter_subset_left w (ENNReal.ofReal a/E)
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top e0) cap (fun x hx h=>zero x hx (fun z=>h ⟨hx,z⟩))
  calc _≤_:=cut
       _≤(ENNReal.ofReal a/E)*(M*E):=by gcongr
       _=ENNReal.ofReal a*M:=by rw [ENNReal.div_eq_inv_mul];calc
           _=(E⁻¹*E)*(ENNReal.ofReal a*M):=by ac_rfl
           _=_:=by rw [ENNReal.inv_mul_cancel e0 et,one_mul]
end EAC.ResultI.StrictCone.Newton16
end
