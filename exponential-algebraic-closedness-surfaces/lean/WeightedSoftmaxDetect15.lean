module
public import WeightedFaceTube15
public import WeightedTubeIntegral15
public import WeightedProductDisplacement15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A genuine real box of leading faces on a holomorphic inverse sheet
contributes strictly positive limiting softmax mass on the ORIGINAL surface.
Both widths shrink; all other sheets and all other pairs may contribute. -/
theorem softmax_detects_sheet {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (u:Fin 2→ℝ) (g:Vec 2→Vec n) (ag:AnalyticAt ℂ g (realBase u))
    (inside:∀ᶠ v in 𝓝 (realBase u),g v∈S ∧ (fun r=>eval (g v) (edgePolys A B i j k l r))=v)
    (frames:∀ᶠ v in 𝓝 (realBase u),Nonempty (FiberFrame S (fun x r=>eval x (edgePolys A B i j k l r)) v))
    (fa:∀ᶠv in 𝓝 u,leadingFace A i j (g (realBase v))) (fb:∀ᶠv in 𝓝 u,leadingFace B k l (g (realBase v)))
    (dom:Dominant S (fun x r=>eval x (edgePolys A B i j k l r))):
    ∃f:Vec n→ℝ,Smooth (fun x=>(f x:ℂ)) ∧ HasCompactSupport f ∧ (∀x,0≤f x) ∧
      0<(wallCurrent S (fun x r=>eval x (edgePolys A B i j k l r)) emptyRows emptyRows (fun x=>(f x:ℂ)) A B).re:=by
  let π:=fun x:Vec n=>fun r=>eval x (edgePolys A B i j k l r)
  let z:=realBase u
  obtain ⟨f,fs,fk,fnf,ones⟩:=compact_plateau (closedBall (g z) 1) (isCompact_closedBall ..)
  have fn (x):0≤f x:=(fnf x).1
  have fc:Continuous f:=Complex.continuous_re.comp fs.continuous
  have gl:∀ᶠv in 𝓝 z,g v∈closedBall (g z) 1:=ag.continuousAt.tendsto (closedBall_mem_nhds _ (by norm_num))
  have move:Tendsto (fun w:Vec 2=>z+w) (𝓝 0) (𝓝 z):=by simpa using ((continuous_const_add z).continuousAt (x:=0)).tendsto
  have ps:=move.eventually (inside.and (frames.and gl))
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
    apply shifted_tube_integral z r ε h rp ep T integ (surfaceTraceR_pos S π f fn A B ε ε)
    intro w hw
    have hb:=near ε ep e1 (strip_mono_radius (min_le_left r0 (min rA rB)) ep.le hw)
    have sa:=bdA ε ep e1 w (strip_mono_radius ((min_le_right ..).trans (min_le_left rA rB)) ep.le hw)
    have sb:=bdB ε ep e1 w (strip_mono_radius ((min_le_right ..).trans (min_le_right rA rB)) ep.le hw)
    have le:=point_into_trace A B i j k l f fn (z+w) _ hb.1.1 (ones _ hb.2.2) hb.1.2 hb.2.1 ep cA cB sa.1 sa.2 sb.1 sb.2
    have id:h/ε^2=((Real.exp (-cA)/(Fintype.card I:ℝ))^2/(2*ε))*((Real.exp (-cB)/(Fintype.card J:ℝ))^2/(2*ε)):=by dsimp only [h];ring
    rw [id];exact le
  have hlim:=wall_current_limit S pr up π (prescribed_closed_coefficients S pr up (edgePolys A B i j k l) dom) emptyRows emptyRows (fun x=>(f x:ℂ)) fs (fk.comp_left Complex.ofReal_zero) A B width width width_pos width_pos width_lim width_lim
  have lim: L≤16*(wallCurrent S π emptyRows emptyRows (fun x=>(f x:ℂ)) A B).re:=by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((Complex.continuous_re.continuousAt.tendsto.comp hlim).const_mul (16:ℝ))
    intro s;apply gain _ (width_pos s);unfold width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) s]
  exact ⟨f,fs,fk,fn,by linarith⟩
end EAC.ResultI.Weighted15.Fan
end
