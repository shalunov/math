module
public import WeightedFaceTube15
public import WeightedTubeIntegral15
public import WeightedImageTube15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A genuine real box of leading faces on a holomorphic inverse sheet
contributes strictly positive limiting softmax mass on the ORIGINAL surface.
Both widths shrink; all other sheets and all other pairs may contribute. -/
theorem fixed_base_detects_sheet {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (u:Fin 2→ℝ) (g:Vec 2→Vec n) (ag:AnalyticAt ℂ g (realBase u))
    (inside:∀ᶠ v in 𝓝 (realBase u),g v∈S ∧ (fun r=>eval (g v) (edgePolys A B i j k l r))=v)
    (fa:∀ᶠv in 𝓝 u,leadingFace A i j (g (realBase v))) (fb:∀ᶠv in 𝓝 u,leadingFace B k l (g (realBase v)))
    (Q:Fin 2→Normal14.BP n) (dom:Dominant S (fun x r=>eval x (Q r)))
    (F:FiberFrame S (fun x r=>eval x (Q r)) (fun r=>eval (g (realBase u)) (Q r))):
    ∃f:Vec n→ℝ,Smooth (fun x=>(f x:ℂ)) ∧ HasCompactSupport f ∧ (∀x,0≤f x) ∧
      0<(wallCurrent S (fun x r=>eval x (Q r)) emptyRows emptyRows (fun x=>(f x:ℂ)) A B).re:=by
  let π:=fun x:Vec n=>fun r=>eval x (Q r)
  let P:=edgePolys A B i j k l
  let φ:=π∘g
  let z:=realBase u
  obtain ⟨f,fs,fk,fnf,ones⟩:=compact_plateau (closedBall (g z) 1) (isCompact_closedBall ..)
  have fn (x):0≤f x:=(fnf x).1
  have fc:Continuous f:=Complex.continuous_re.comp fs.continuous
  have gl:∀ᶠv in 𝓝 z,g v∈closedBall (g z) 1:=ag.continuousAt.tendsto (closedBall_mem_nhds _ (by norm_num))
  have move:Tendsto (fun w:Vec 2=>z+w) (𝓝 0) (𝓝 z):=by simpa using ((continuous_const_add z).continuousAt (x:=0)).tendsto
  obtain ⟨s,matchg,inv,aφ⟩:=frame_rebase P Q z g ag inside F
  change F.g s ∘ φ=ᶠ[𝓝 z]g at matchg
  change projected P (F.g s) ∘ φ=ᶠ[𝓝 z]id at inv
  change AnalyticAt ℂ φ z at aφ
  have reframe:=aφ.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr F.good)
  have ps:=move.eventually (gl.and (matchg.and ((eventually_eventually_nhds.mpr inv).and (aφ.eventually_analyticAt.and reframe))))
  obtain ⟨r0,rp0,near⟩:=strip_inside ps
  obtain ⟨rA,rpA,cA,bdA⟩:=face_strip_scores A i j u g ag fa
  obtain ⟨rB,rpB,cB,bdB⟩:=face_strip_scores B k l u g ag fb
  let r:=min r0 (min rA rB)
  have rp:0<r:=lt_min rp0 (lt_min rpA rpB)
  let h:ℝ:=(Real.exp (-cA)/(Fintype.card I:ℝ))^2*(Real.exp (-cB)/(Fintype.card J:ℝ))^2/4
  have hp:0<h:=by dsimp [h];positivity
  let L:= (stripBoxConst (e:=2) Finset.univ r r).toReal*h
  have lp:0<L:=mul_pos (strip_constant_pos r rp) hp
  have gain (ε:ℝ) (ep:0<ε) (e1:ε≤1):L≤16*(leviAction S π emptyRows emptyRows (fun x=>(f x:ℂ)) (wall A ε) (wall B ε)).re:=by
    let T:=surfaceTraceR S π f A B ε ε
    have ⟨integ,eq⟩:=surfaceTraceR_integral pr up π f fc fk A B ep ep
    rw [←eq]
    have loc (w) (hw:w∈stripBox Finset.univ r r ε):=near ε ep e1 (strip_mono_radius (min_le_left r0 (min rA rB)) ep.le hw)
    have inj:InjOn (fun w=>φ (z+w)) (stripBox Finset.univ r r ε):=by
      intro x hx y hy eq
      have atX:(projected P (F.g s)) (φ (z+x))=z+x:=(loc x hx).2.2.1.self_of_nhds
      have atY:(projected P (F.g s)) (φ (z+y))=z+y:=(loc y hy).2.2.1.self_of_nhds
      exact add_left_cancel (atX.symm.trans ((congrArg _ eq).trans atY))
    apply image_tube_integral z r ε h rp ep φ (fun w hw=>(loc w hw).2.2.2.1.differentiableAt.restrictScalars ℝ) inj T integ (surfaceTraceR_pos S π f fn A B ε ε)
    intro w hw
    
    have hb:=loc w hw
    have sa:=bdA ε ep e1 w (strip_mono_radius ((min_le_right ..).trans (min_le_left rA rB)) ep.le hw)
    have sb:=bdB ε ep e1 w (strip_mono_radius ((min_le_right ..).trans (min_le_right rA rB)) ep.le hw)
    let G:FiberFrame S π (φ (z+w)):=⟨F.J,F.g,hb.2.2.2.2⟩
    have hit:G.g s (φ (z+w))=g (z+w):=hb.2.1
    have le:=rebased_lower G s A B i j k l φ (z+w) rfl hb.2.2.2.1.differentiableAt hb.2.2.1 f fn (by rw [hit];exact ones _ hb.1) ep cA cB (by rw [hit];exact sa.1) (by rw [hit];exact sa.2) (by rw [hit];exact sb.1) (by rw [hit];exact sb.2)
    have e:h/ε^2=((Real.exp (-cA)/(Fintype.card I:ℝ))^2/(2*ε))*((Real.exp (-cB)/(Fintype.card J:ℝ))^2/(2*ε)):=by dsimp only [h];ring
    rw [e];exact le
  have hlim:=wall_current_limit S pr up π (prescribed_closed_coefficients S pr up Q dom) emptyRows emptyRows (fun x=>(f x:ℂ)) fs (fk.comp_left Complex.ofReal_zero) A B width width width_pos width_pos width_lim width_lim
  have lim: L≤16*(wallCurrent S π emptyRows emptyRows (fun x=>(f x:ℂ)) A B).re:=by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((Complex.continuous_re.continuousAt.tendsto.comp hlim).const_mul (16:ℝ))
    intro s;apply gain _ (width_pos s);unfold width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) s]
  exact ⟨f,fs,fk,fn,by linarith⟩
end EAC.ResultI.Weighted15.Fan
end
