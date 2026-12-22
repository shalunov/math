module
public import WeightedHeldPhysicalRead16
public import ECCountPitchBoundary16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 BoundaryNet Block16
variable {p n b:ℕ}{V:Set (Point n)}
theorem combined_depth_cover (sf:Surface V)(w:WeightedContact V)(onB:w.onBase)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)
    (F G:MvPolynomial (RawVars 3 n b) ℂ):
    ∃C:ℝ≥0∞,C≠⊤ ∧∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃k d:ℕ,∀{t:ℂ},t≠0→‖t‖≤1→
    ∀(D S W:Set Plane),IsOpen D→TotallyBounded S→
    let f:=flatRead (jointPhysical w) H F t;let g:=flatRead (jointPhysical w) H G t
    AnalyticOnNhd ℂ f D→AnalyticOnNhd ℂ g D→(∀z∈D,f z=0→¬f=ᶠ[𝓝 z]0)→
    ∀B:PatchBank f (regularCurve f D),∀r R h:ℝ,0<r→0<R→0≤h→
    (∀z∈S,closedBall z r⊆D∧f z=0∧‖g z‖≤h∧closedBall z r⊆W)→
    ∀(T:Finset (CR 2))(y:T→Vec 2),(∀j:T,(t,y j)∈U)→
    (∀j:T,∀x∈cubePart j.val R,vecClock (t,x)∈O ∧ (t,pairVec x)∈U ∧dist (pairVec x) (y j)≤ε*‖t‖^L)→
    (∀z∈S,∀x∈closedBall z r,∃j:T,x∈cubePart j.val R)→
    ∃E J:Finset Plane,(E:Set Plane)⊆S ∧(J:Set Plane)⊆S ∧
       (J.card:ℝ)≤T.card*(k:ℝ)*(2+d*R/r) ∧
       (E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)))≤C*B.area (W∩depthRegion D g h) ∧
       ∀z∈S,∃p∈E∪J,dist z p≤6*r:=by
  obtain ⟨C,cf,est⟩:=depth_net_with_boundary
  obtain ⟨ε,ep,U,nb,uo,net⟩:=pitch_depth_boundary sf w onB v inside H L ord (Fin.castAdd b) (Fin.natAdd b) (heldForm F) (heldForm G)
  refine ⟨C,cf,ε,ep,U,nb,uo,?_⟩;filter_upwards [net] with u hu
  apply hu.mono;intro s hs;obtain ⟨O,omh,oo,k,d,localN⟩:=hs
  refine ⟨O,omh,oo,k,d,?_⟩;intro t tn ts D S W op tb f g af ag non B r R h rp Rp hp cb T y par guarded covered
  have netAt(j:T):∃N:ℕ,(N:ℝ)≤2+d*R/r ∧∃centers:Fin k→Fin N→CR 2,∀x∈cubePart j.val R,
    x∈depthBoundary f g h→¬f=ᶠ[𝓝 x]0→∃i l,∀v,|planeHome x v-centers i l v|≤r:=by
    let z:=restored w t (y j)
    have n:=localN t tn ts (y j) (par j) (pitchSlots H z) (calibrated H z) j.val R r h Rp rp hp (guarded j)
    simpa only [reanchor] using n
  choose N card centers hit using netAt
  let I:=Σj:T,Fin k × Fin (N j)
  let cc(i:I):CR 2:=centers i.1 i.2.1 i.2.2
  obtain ⟨E,J,es,js,jc,ec,cov⟩:=est op af ag non B r h rp tb cb cc (by
    intro x xm z zm dx;have md:z∈closedBall x r:=by rw [mem_closedBall,dist_comm z x];exact dx
    obtain ⟨j,cm⟩:=covered x xm z md
    obtain ⟨i,l,hv⟩:=hit j z cm zm (non z ((cb x xm).1 md) zm.1)
    exact ⟨⟨j,i,l⟩,hv⟩)
  refine ⟨E,J,es,js,?_,ec,cov⟩
  calc (J.card:ℝ)≤(Fintype.card I:ℝ):=by exact_mod_cast jc
       _=∑j:T,(k:ℝ)*(N j:ℝ):=by simp [I,Fintype.card_sigma,Fintype.card_prod]
       _≤∑_j:T,(k:ℝ)*(2+d*R/r):=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (card j) (by positivity))
       _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul];ring
end EAC.ResultI.Weighted15.Divisor16
end
