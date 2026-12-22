module
public import WeightedSupportTest15
public import WeightedBranchToAction15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Measure
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def tensorTest (f:Vec n→ℝ) (g:ℂ→ℝ) (y:Vec (n+1)):ℝ:=f (tailVec y)*g (y 0)
theorem tensorTest_smooth {f:Vec n→ℝ} {g:ℂ→ℝ} (fs:ContDiff ℝ ∞ f) (gs:ContDiff ℝ ∞ g):
    ContDiff ℝ ∞ (tensorTest f g):=(fs.comp (ContinuousLinearMap.pi (fun j:Fin n=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℂ) j.succ))).contDiff).mul
      (gs.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℂ) 0).contDiff)

theorem tensorTest_supp {f:Vec n→ℝ} {g:ℂ→ℝ} (fk:HasCompactSupport f) (gk:HasCompactSupport g):
    HasCompactSupport (tensorTest f g) ∧ ∀y∈tsupport (tensorTest f g),tailVec y∈tsupport f ∧ y 0∈tsupport g:=by
  let K:=(fun p:ℂ×Vec n=>timePair p.1 p.2) '' (tsupport g ×ˢ tsupport f)
  have c:Continuous (fun p:ℂ×Vec n=>timePair p.1 p.2):=continuous_pi fun i=>Fin.cases continuous_fst (fun j=>(continuous_apply j).comp continuous_snd) i
  have kc:IsCompact K:=(gk.prod fk).image c
  have si:Function.support (tensorTest f g)⊆K:=by
    intro y hy;have nz:f (tailVec y)*g (y 0)≠0:=hy
    refine ⟨(y 0,tailVec y),⟨subset_tsupport g (right_ne_zero_of_mul nz),subset_tsupport f (left_ne_zero_of_mul nz)⟩,timePair_tail y⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact kc si,?_⟩
  intro y hy;obtain ⟨⟨t,z⟩,hz,rfl⟩:y∈K:=(closure_minimal si kc.isClosed) hy;exact ⟨hz.2,hz.1⟩

theorem tValue_cont (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (B:J→Vec n→L[ℂ]ℂ) (b:J→ℝ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (x u v:Vec n):
    Continuous (tValue A a B b ε δ x u v):=by
  let P:=displace A a;let Q:=displace B b
  have h (t):tValue A a B b ε δ x u v t=∑i,∑j,∑k,∑l,pairWeight (imaginary P) ε (timePair t x) i j*pairWeight (imaginary Q) δ (timePair t x) k l*‖edgeMinor P Q i j k l (timePair 0 u) (timePair 0 v)‖^2:=by
    rw [tValue,mixed_positive_sum _ _ ep dp,Complex.ofReal_re]
  simp_rw [funext h];apply continuous_finsetSum;intro i _;apply continuous_finsetSum;intro j _;apply continuous_finsetSum;intro k _;apply continuous_finsetSum;intro l _
  have cp:Continuous fun t=>pairWeight (imaginary P) ε (timePair t x) i j:=(Complex.continuous_re.comp ((pairWeight_smooth P ε i j).continuous.comp (timePair_arg x)))
  have cq:Continuous fun t=>pairWeight (imaginary Q) δ (timePair t x) k l:=(Complex.continuous_re.comp ((pairWeight_smooth Q δ k l).continuous.comp (timePair_arg x)))
  exact (cp.mul cq).mul_const _

def FaceAt (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i j:I) (x:Vec n):Prop:=
  ∀k,score A a k x (tieTime A a i j x)<score A a i x (tieTime A a i j x) ∨
      ∃θ:ℝ,∀x s,score A a k x s=(1-θ)*score A a i x s+θ*score A a j x s

theorem strip_tests (ν:Measure (Vec n)) [IsFiniteMeasureOnCompacts ν] {x₀:Vec n} (hs:x₀∈ν.support)
    (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i j:I) (moving:a i≠a j) (nx:x₀≠0) (nt:tieTime A a i j x₀≠0) (face:FaceAt A a i j x₀):
    ∃c:ℝ,0<c ∧ ∃η:ℝ,0<η ∧ ∃g:Vec n→ℝ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀x,0≤g x) ∧ (0<∫x,g x ∂ν) ∧
      ∃F:Vec (n+1)→ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀y,0≤F y) ∧
      (∀y∈tsupport F,tailVec y≠0 ∧ (y 0).im≠0) ∧
      ∀x,g x≠0→∀ε:ℝ,0<ε→ε≤η→∀t∈timeBox (tieTime A a i j x) ε,
      (g x≤F (timePair t x)) ∧ (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) i (timePair t x)+c*ε) ∧
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) j (timePair t x)+c*ε):=by
  let τ:=tieTime A a i j
  let s:=τ x₀
  let h:=|s|/4
  have sp:0 < |s|:=abs_pos.mpr nt
  have hp:0<h:=by dsimp [h];positivity
  obtain ⟨c,cp,near⟩:=edge_strip moving x₀ face
  let good:=fun x=>∀(ε:ℝ) (_:0<ε) (t:ℂ),|t.im-τ x|≤ε→
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) i (timePair t x)+c*ε) ∧
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) j (timePair t x)+c*ε)
  let O:Set (Vec n):={x|good x ∧ |τ x-s|<h/2 ∧ x≠0}
  have ce:Continuous fun x=>|τ x-s|:=((tieTime_cont A a i j).sub continuous_const).abs
  have nh:O∈𝓝 x₀:=by
    filter_upwards [near,(isOpen_lt ce continuous_const).mem_nhds (show |τ x₀-s|<h/2 by simpa [s] using half_pos hp),continuous_id.continuousAt.eventually_ne nx] with x hx tx nx'
    exact ⟨hx,tx,nx'⟩
  obtain ⟨g,gs,gk,sub,gn,pos⟩:=support_test ν hs nh
  let ψ:=timeMask s h
  obtain ⟨pk,ps⟩:=timeMask_supp s hp
  let F:=tensorTest g ψ
  obtain ⟨fk,fr⟩:=tensorTest_supp gk pk
  refine ⟨c,cp,h/2,half_pos hp,g,gs,gk,gn,pos,F,tensorTest_smooth gs (timeMask_smooth ..),fk,
    fun y=>mul_nonneg (gn _) (timeMask_nonneg ..),?_,?_⟩
  · intro y hy
    obtain ⟨inG,inP⟩:=fr y hy
    refine ⟨(sub inG).2.2,?_⟩;intro z
    have b:|(y 0).im-s|≤2*h:=ps inP
    rw [z,zero_sub,abs_neg] at b;dsimp [h] at b;linarith
  · intro x gx ε ep small t tt
    obtain ⟨ok,dist,_⟩:=sub (subset_tsupport g gx)
    have dz:=timeBox_abs tt
    refine ⟨?_,ok ε ep t dz⟩
    have re:|t.re|≤1:=abs_le.mpr ⟨by linarith [show 0≤t.re from tt.1.1],tt.1.2⟩
    have im:|t.im-s|≤h:=(abs_sub_le _ (τ x) _).trans (by linarith)
    change g x≤g x*timeMask s h t;rw [timeMask_one s hp t re im,mul_one]
end EAC.ResultI.Weighted15.Fan
end
