module
public import StrictPackingData16
public import StrictUniformDepthCharge16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Algebra MvPolynomial Metric Real Function MeromorphicOn MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
open Leaf16.Spread.OldArc
variable {w:WeightedContact V}{A:Rows k n}{C:Rows m n}{v:Fin 2→ℝ}{s:Vec 2}{r:ℝ}{j:Fin 2}
abbrev PointDepth (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m)
    (B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) m)(N:ℕ)(j:Fin 2)(v:Vec 2)(r u d:ℝ)(m₀:PriorMark q A)(p:MvPolynomial (Coord n) ℂ):Prop:=
    ∀γ ε:ℝ,0<ε→∃β:ℝ,∀ᶠY:ℝ in atTop,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→Y=‖t‖⁻¹→∀x∈ball v r,
      let Q:=scale w.b (t,x);let Z:=scale w.a (t,x);let T:=2*(4*(exp (β*Z))^3)^2
      let F0:=fixedMark w A (rawSlow A f) t;let y:=EAC.graph (restored w t x)
      exp (-(γ*Z))≤‖fixedMark w A m₀.form t x‖→F0 x=0→physicalCut A C g y=0→‖MvPolynomial.eval (coords y) p‖≤exp (-d*Q)→
      ∃M:GraphDisc w A q t x j T F0,∃a∈Icc u (u+1),2*T*exp (-u*Q)≤ε/Q ∧
        (N:ℤ)≤∑ᶠz,divisor (fun z=>(residualPresentation A B P).atPoint C t (restored w t (M.h z))) (closedBall 0 (exp (-a*Q))) z
def badSet (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m)
    (p:MvPolynomial (Coord n) ℂ)(h:PriorMark q A)(v:Vec 2)(r γ d:ℝ)(t:ℂ):Set PhysPlane:=
    {y|pairVec y∈ball v r ∧printedPlane w (noneRows n) A f t y=0 ∧printedPlane w A C g t y=0 ∧
      exp (-(γ*scale w.a (t,pairVec y)))≤‖fixedMark w A h.form t (pairVec y)‖ ∧
      ‖MvPolynomial.eval (coords (EAC.graph (restored w t (pairVec y)))) p‖≤exp (-d*scale w.b (t,pairVec y))}
theorem mass_from_depth (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m)
    {ε cap U O}(ep:0<ε)(capLaw:LocalPack w A C f g ε U O cap)(s:Vec 2){r R:ℝ}(Rp:0<R)(rs:3*R≤r)
    (hood:∀t∈ball (0:ℂ) R,∀x∈ball s (3*R),(t,x)∈U ∧Fin.cons t x∈O ∧AnalyticAt ℂ w.s (t,x))
    (B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) m)(N:ℕ)(j:Fin 2)(u d:ℝ)(up:0<u)(m₀:PriorMark q A)(p:MvPolynomial (Coord n) ℂ)
    (run:PointDepth w A C f g B P N j s r u d m₀ p):
    ∀γ:ℝ,∀ᶠt:ℂ in 𝓝[≠] 0,
      let F:=printedPlane w (noneRows n) A f t;let G:=printedPlane w A C g t
      let Z:=fun y:PhysPlane=>(residualPresentation A B P).atPoint C t (restored w t (pairVec y))
      (N:ℝ≥0∞)*fullRegionMass F G (badSet w A C f g p m₀ s R γ d t)≤(cap:ℝ≥0∞)*fullRegionMass F Z {y|pairVec y∈ball s (2*R)}:=by
  intro γ;let ee:=min ε (R/2);have ee_pos:0<ee:=lt_min ep (by positivity)
  obtain ⟨β,bd⟩:=run γ ee ee_pos
  have toward:Tendsto (fun t:ℂ=>‖t‖⁻¹) (𝓝[≠] 0) atTop:=tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  filter_upwards [toward.eventually bd,toward.eventually (tiny_fast_ball w.gap β u up),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (lt_min Rp zero_lt_one))] with t go small tn ht
  intro F G Z
  change t≠0 at tn
  have tr:t∈ball (0:ℂ) R:=ball_subset_ball (min_le_left ..) ht
  have tcap:‖t‖≤1:=(show ‖t‖<1 by simpa only [mem_ball,dist_zero_right] using (ball_subset_ball (min_le_right ..) ht: t∈ball (0:ℂ) 1)).le
  apply weighted_full_exhaust;intro l y yi ys yp
  let x:=fun i=>pairVec (y i)
  have xinj:Injective x:=fun i j eq=>yi (by simpa only [x,to_ofPhys] using congrArg toPhys eq)
  have ins(i):x i∈ball s R:=(ys i).1
  have old (i):=(hood t tr _ (ball_subset_ball (show R≤3*R by linarith) (ins i)))
  have law:=capLaw t tn tcap N B P {y|pairVec y∈ball s (2*R)} x xinj (fun i=>⟨(old i).2.1,(old i).1,by simpa [x] using yp i,(old i).2.2⟩)
  have out:(N:ℝ≥0∞)*∑i,(fullMass F G (toPhys (x i)):ℝ≥0∞)≤(cap:ℝ≥0∞)*fullRegionMass F Z {y|pairVec y∈ball s (2*R)}:=by
    apply law;intro i
    let X:=scale w.a (t,x i);let D:=scale w.b (t,x i);let T:=2*(4*(exp (β*X))^3)^2
    have dp:0<D:=by dsimp [D,scale];exact inv_pos.mpr (pow_pos (norm_pos_iff.mpr tn) _)
    let h:=ys i
    have f0:fixedMark w A (rawSlow A f) t (x i)=0:=by have z:=h.2.1;rw [slow_plane_eq] at z;exact z
    obtain ⟨M,e,ie,pitch,mu⟩:=go t (ball_subset_ball (by linarith) tr) tn tcap rfl (x i) (ball_subset_ball (by linarith) (ins i)) h.2.2.2.1 f0 h.2.2.1 h.2.2.2.2
    refine ⟨j,T,by dsimp [T];positivity,M,exp (-e*D),mu,?_⟩
    intro z hz
    have n0:‖z‖≤exp (-e*D):=by simpa using hz
    have n1:‖z‖≤exp (-u*D):=n0.trans (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ie.1 dp.le]))
    have low:exp (-u*D)<1/(16*T^3):=by simpa only [T,X,D,scale,inv_pow] using small
    have zi:z∈ball (0:ℂ) (1/(16*T^3)):=by rw [mem_ball,dist_zero_right];exact n1.trans_lt low
    have dz:=((M.onDisc z zi).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left n1 (by positivity))).trans pitch
    have denom:ee/D=ee*‖t‖^w.b:=by simp [D,scale,div_eq_mul_inv]
    rw [denom] at dz
    have radius:dist (M.h z) (x i)≤R/2:=dz.trans ((mul_le_of_le_one_right ee_pos.le (pow_le_one₀ (norm_nonneg _) tcap)).trans (min_le_right ..))
    have inside:M.h z∈ball s (2*R):=by apply mem_ball.mpr;linarith [dist_triangle (M.h z) (x i) s,mem_ball.mp (ins i)]
    have frame:=hood t tr _ (ball_subset_ball (show 2*R≤3*R by linarith) inside)
    exact ⟨zi,frame.2.2,dz.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)),frame.1,by simpa only [Set.mem_setOf_eq,of_toPhys] using inside⟩
  simpa only [x,to_ofPhys] using out
end EAC.ResultI.Weighted15.Block16
end
