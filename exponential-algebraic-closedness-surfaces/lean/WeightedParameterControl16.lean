module
public import WeightedMeasuredArea16
public import WeightedParameterRead16
public import WeightedFixedCodedAperture16
public import WeightedPhysicalBadNet16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Block16
variable {n:ℕ}{V:Set (Point n)}
theorem family_physical_measures (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{u b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∃ε:ℝ,0<ε∧∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(P Q:MvPolynomial (Vars u 3 n b) ℂ),∃C D:ℝ≥0∞,C≠⊤∧D≠⊤ ∧
    ∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→∀y:Vec 2,(t,y)∈U→
    let f:=flatFamily (jointPhysical w) H P θ t;let g:=flatFamily (jointPhysical w) H Q θ t
    ∀{S T:Set Plane}(B:PatchBank f S),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→MeasurableSet T→
    (∀x∈S∩T,AnalyticAt ℂ g x)→(∀x∈S∩T,vecClock (t,x)∈O∧(t,pairVec x)∈U∧dist (pairVec x) y≤ε*‖t‖^L)→
    ∀(x0:Plane)(r:ℝ),0≤r→S∩T⊆closedBall x0 r→
    B.area T≤C*(ENNReal.ofReal r)^2 ∧∀(χ:Vec 3→ℝ),ContDiff ℝ 2 χ→∀k:ℝ,0≤k→
    (∀x∈S∩T,‖fderiv ℝ χ (vecClock (t,x))‖≤k)→B.darg (onClock χ t) g T≤D*ENNReal.ofReal k*ENNReal.ofReal r:=by
  obtain ⟨O,oh,oo,core⟩:=fixed_curve_area w v inside code
  refine ⟨O,oh,oo,?_⟩;intro u b H L ord
  let c:=baseSlot u b;let a:=expoSlot u b
  obtain ⟨ε,ep,U,un,uo,test⟩:=core H L ord (Fin.succ∘c)
  refine ⟨ε,ep,U,un,uo,?_⟩;intro P Q
  let F:=heldParameter P;let G:=heldParameter Q
  choose A ab using fun j:Fin 3=>test (Fin.succ∘a) (fixOld F) (rename upVar G) (fun z _=>z j) (readable_coord j)
  choose E ef using fun h:Bool=>fun e:Axes 3=>test (Fin.succ∘a) (fixOld F) (rename upVar G) (anglePair e.1 (axisPhase e.2) (rotor h)) (readable_angle e.1 (axisPhase e.2) (rotor h))
  let α:ℝ≥0∞:=(A 1:ℝ≥0∞)+(A 2:ℝ≥0∞)
  let β:ℝ≥0∞:=(∑e:Axes 3,(E false e:ℝ≥0∞))+(∑e:Axes 3,(E true e:ℝ≥0∞))
  have αf:α≠⊤:=by simp [α]
  have βf:β≠⊤:=by simp [β,ENNReal.sum_ne_top]
  refine ⟨α*2^2,β*2*ENNReal.ofReal (2*Real.pi),by finiteness,by finiteness,?_⟩
  intro θ t tn ts y yu f g
  let z:=restored w t y;let q:=slots θ H z
  have par(j):q (c j)=addMap H (restored w t y) j:=slots_base θ H z j
  have eqf:f=fiberValue (jointPhysical w) H c a q t F:=(reanchor_family _ _ _ _ _ _).symm
  have eqg:g=fiberValue (jointPhysical w) H c a q t G:=(reanchor_family _ _ _ _ _ _).symm
  let fᵧ:=fiberValue (jointPhysical w) H c a q t F; let gᵧ:=fiberValue (jointPhysical w) H c a q t G
  have aux : ∀{S T:Set Plane}(B:PatchBank fᵧ S),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→MeasurableSet T→
    (∀x∈S∩T,AnalyticAt ℂ gᵧ x)→(∀x∈S∩T,vecClock (t,x)∈O∧(t,pairVec x)∈U∧dist (pairVec x) y≤ε*‖t‖^L)→
    ∀(x0:Plane)(r:ℝ),0≤r→S∩T⊆closedBall x0 r→
    B.area T≤(α*2^2)*(ENNReal.ofReal r)^2 ∧∀(χ:Vec 3→ℝ),ContDiff ℝ 2 χ→∀k:ℝ,0≤k→
    (∀x∈S∩T,‖fderiv ℝ χ (vecClock (t,x))‖≤k)→B.darg (onClock χ t) gᵧ T≤(β*2*ENNReal.ofReal (2*Real.pi))*ENNReal.ofReal k*ENNReal.ofReal r := by
    intro S T B co mt ag gd x0 r rp ball
    refine ⟨(bank_area_bound F G A ab tn ts yu par B co mt ag gd ball).trans_eq ?_,?_⟩
    · change α*ENNReal.ofReal (2*r)^2=_
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_pow,mul_assoc]
    · intro χ sc k kp bd
      apply (bank_flux_bound F G E ef tn ts yu par B co mt ag gd χ sc kp bd ball).trans_eq
      change ENNReal.ofReal k*β*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi))=_
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat];ac_rfl
  let law (ff gg : Plane→ℂ) : Prop := ∀{S T:Set Plane}(B:PatchBank ff S),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→MeasurableSet T→
    (∀x∈S∩T,AnalyticAt ℂ gg x)→(∀x∈S∩T,vecClock (t,x)∈O∧(t,pairVec x)∈U∧dist (pairVec x) y≤ε*‖t‖^L)→
    ∀(x0:Plane)(r:ℝ),0≤r→S∩T⊆closedBall x0 r→
    B.area T≤(α*2^2)*(ENNReal.ofReal r)^2 ∧∀(χ:Vec 3→ℝ),ContDiff ℝ 2 χ→∀k:ℝ,0≤k→
    (∀x∈S∩T,‖fderiv ℝ χ (vecClock (t,x))‖≤k)→B.darg (onClock χ t) gg T≤(β*2*ENNReal.ofReal (2*Real.pi))*ENNReal.ofReal k*ENNReal.ofReal r
  change law f g
  rw [eqf,eqg];exact @aux
open BoundaryNet
theorem family_depth_cover (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃C:ℝ≥0∞,C≠⊤ ∧∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{u b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(F G:MvPolynomial (Vars u 3 n b) ℂ),∃k d:ℕ,∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→
    ∀(D S W:Set Plane),IsOpen D→TotallyBounded S→
    let f:=flatFamily (jointPhysical w) H F θ t;let g:=flatFamily (jointPhysical w) H G θ t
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
  obtain ⟨O,omh,oo,sp⟩:=fixed_pitch_boundary w v inside code
  refine ⟨C,cf,O,omh,oo,?_⟩;intro u b H L ord
  obtain ⟨ε,ep,U,nb,uo,net⟩:=sp H L ord (baseSlot u b)
  refine ⟨ε,ep,U,nb,uo,?_⟩;intro F G
  obtain ⟨k,d,localN⟩:=net (expoSlot u b) (heldParameter F) (heldParameter G)
  refine ⟨k,d,?_⟩;intro θ t tn ts D S W op tb f g af ag non B r R h rp Rp hp cb T y par guarded covered
  have netAt(j:T):∃N:ℕ,(N:ℝ)≤2+d*R/r ∧∃centers:Fin k→Fin N→CR 2,∀x∈cubePart j.val R,
    x∈depthBoundary f g h→¬f=ᶠ[𝓝 x]0→∃i l,∀v,|planeHome x v-centers i l v|≤r:=by
    let z:=restored w t (y j)
    have n:=localN t tn ts (y j) (par j) (slots θ H z) (slots_base θ H z) j.val R r h Rp rp hp (guarded j)
    simpa only [reanchor_family] using n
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

