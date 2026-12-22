module
public import ECCountChartLift16
public import ECCountEscapeRank16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}[Fintype J]{W:Set (Point n)}{f:J→Vec n→ℂ}
def rotatedLog : Bool→ℂ→ℂ
  | false,z=>Complex.log z
  | true,z=>Complex.log (-z)-(Real.pi:ℂ)*Complex.I
theorem rotated_exp (b:Bool){z:ℂ}(nz:z≠0):Complex.exp (rotatedLog b z)=z:=by
  cases b with
  | false=>exact Complex.exp_log nz
  | true=>simp only [rotatedLog,Complex.exp_sub,Complex.exp_pi_mul_I,Complex.exp_log (neg_ne_zero.mpr nz),div_neg,div_one,neg_neg]
theorem rotated_im_bound (b:Bool)(z:ℂ):|(rotatedLog b z).im|≤2*Real.pi:=by
  cases b with
  | false=>rw [rotatedLog,Complex.log_im];exact (Complex.abs_arg_le_pi z).trans (by linarith [Real.pi_pos])
  | true=>
    simp only [rotatedLog,Complex.sub_im,Complex.log_im,Complex.mul_I_im,Complex.ofReal_re]
    linarith [abs_sub ((-z).arg) Real.pi,Complex.abs_arg_le_pi (-z),abs_of_pos Real.pi_pos]
theorem rotate_at {z:ℂ}(nz:z≠0):∃b:Bool,AnalyticAt ℂ (rotatedLog b) z:=by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane nz with h|h
  · exact ⟨false,analyticAt_id.clog h⟩
  · exact ⟨true,(analyticAt_id.neg.clog h).sub analyticAt_const⟩

def chartUnitLog (c:SignedChart W (marks f) d)(b:Fin n→Bool)(v:Vec d):Vec n:=fun i=>
  rotatedLog (b i) (c.unit (.inl i) v)
def chartParamLog (b:Fin d→Bool)(v:Vec d):Vec d:=fun j=>rotatedLog (b j) (v j)
def baseRaw (c:SignedChart W (marks f) d)(b:Fin n→Bool)(h:Fin d→Bool)(v:Vec d):Vec n:=fun i=>
  chartUnitLog c b v i+lin (atlasOrder c i) (chartParamLog h v)
def periodShift (a:Row n):Vec n:=fun i=>(a i:ℂ)*turn
omit [Fintype J] in
theorem monomial_log_code (c:SignedChart W (marks f) d)(b:Fin n→Bool)(h:Fin d→Bool)
    {v:Vec d}(vb:v∈ball 0 (2*c.rad))(vt:Torus v){w:Vec n}(ew:expo w=c.orig v):
    ∃a:Row n,w=baseRaw c b h v+periodShift a:=by
  have logexp(i):Complex.exp (w i)=Complex.exp (baseRaw c b h v i):=by
    change expo w i=Complex.exp (_+lin _ _)
    have cm:c.orig v i=c.unit (.inl i) v*chi (atlasOrder c i) v:=c.mark (.inl i) v vb vt
    rw [ew,cm,Complex.exp_add,←chi_expo]
    change _=Complex.exp (rotatedLog (b i) (c.unit (.inl i) v))*chi _ _
    rw [rotated_exp _ (c.unit_at _ _ vb).2]
    congr 2;funext j;exact (rotated_exp (h j) (vt j)).symm
  choose a ha using fun i=>Complex.exp_eq_exp_iff_exists_int.mp (logexp i)
  refine ⟨a,?_⟩;funext i
  simpa only [baseRaw,periodShift,turn,Pi.add_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] using ha i

omit [Fintype J] in
theorem code_bound (c:SignedChart W (marks f) d)(H:ℝ)(hn:0≤H):
    ∃K:ℝ,∀(b:Fin n→Bool)(h:Fin d→Bool)(v:Vec d)(w:Vec n)(a:Row n),
    w=baseRaw c b h v+periodShift a→‖imagVec w‖≤H→‖a‖≤K:=by
  let D (i:Fin n):=2*Real.pi +∑j:Fin d,|(atlasOrder c i j:ℝ)| *(2*Real.pi)
  let K:=∑i,D i
  have dp(i):0≤D i:=by dsimp [D];positivity
  have kp:0≤K:=Finset.sum_nonneg (fun i _=>dp i)
  refine ⟨(H+K)/(2*Real.pi),fun b h v w a eq bd=>?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
  have one:|(w i).im|≤H:=(norm_le_pi_norm (imagVec w) i).trans bd
  have two:|(baseRaw c b h v i).im|≤D i:=by
    simp only [baseRaw,Complex.add_im,lin,Complex.im_sum,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
    apply (abs_add_le ..).trans (add_le_add (rotated_im_bound _ _) _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro k _;rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (rotated_im_bound _ _) (abs_nonneg _)
  have e:=congrArg Complex.im (congrFun eq i)
  simp [periodShift,turn,Complex.mul_im,Complex.mul_re] at e
  have pos:0<2*Real.pi:=by positivity
  rw [Int.norm_eq_abs,le_div_iff₀ pos,←abs_of_pos pos,←abs_mul]
  have di:D i≤K:=Finset.single_le_sum (fun j _=>dp j) (Finset.mem_univ i)
  have ev:(a i:ℝ)*(2*Real.pi)=(w i).im-(baseRaw c b h v i).im:=by linarith
  rw [ev];exact (abs_sub ..).trans (add_le_add one (two.trans di))
end EAC.ResultI.Phase15
end


