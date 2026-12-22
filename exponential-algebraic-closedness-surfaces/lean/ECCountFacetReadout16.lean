module
public import ECCountMonomialBranches16
public import ECCountFaceEscape16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}[Fintype J]{W:Set (Point n)}{f:J→Vec n→ℂ}
def readFace {E:Type}(K:Finset (Fin d))(z:Fin d→E):Fin K.card→E:=fun j=>z (K.equivFin.symm j).val
def fillFace {E:Type}[Zero E](K:Finset (Fin d))(z:Fin K.card→E):Fin d→E:=
  fun j=>if h:j∈K then z (K.equivFin ⟨j,h⟩) else 0
theorem fill_read {E:Type}[Zero E](K:Finset (Fin d))(z:Fin d→E)(j:Fin d):
    fillFace K (readFace K z) j=if j∈K then z j else 0:=by
  by_cases hj:j∈K<;>simp [fillFace,readFace,hj]

def fillLinear (K:Finset (Fin d)):Space K.card→ₗ[ℝ]Space d where
  toFun:=fillFace K
  map_add' x y:=by funext j;by_cases h:j∈K<;>simp [fillFace,h]
  map_smul' t x:=by funext j;by_cases h:j∈K<;>simp [fillFace,h]

theorem face_analytic (K:Finset (Fin d))(z:Vec K.card):AnalyticAt ℂ (fillFace K : Vec K.card→Vec d) z:=by
  apply analyticAt_pi_iff.mpr;intro j;by_cases h:j∈K
  · simp only [fillFace,dite_eq_left h];exact analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=z)) _
  · simpa [fillFace,h] using (analyticAt_const (𝕜:=ℂ) (v:=(0:ℂ)) (x:=z))

def dropLog (K:Finset (Fin d))(h:Fin d→Bool)(v:Vec d):Vec d:=fun j=>if j∈K then 0 else rotatedLog (h j) (v j)
def restLog (c:SignedChart W (marks f) d)(K:Finset (Fin d))(b:Fin n→Bool)(h:Fin d→Bool)(a:Row n)(v:Vec d):Vec n:=fun i=>
  chartUnitLog c b v i+lin (atlasOrder c i) (dropLog K h v)+periodShift a i
def faceMap (c:SignedChart W (marks f) d)(K:Finset (Fin d)):Space K.card→L[ℝ]Space n:=
  ((realRows (atlasOrder c)).comp (fillLinear K)).toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem rest_analytic (c:SignedChart W (marks f) d)(K:Finset (Fin d)){v:Vec d}(vb:v∈ball 0 (2*c.rad))
    (live:∀j∉K,v j≠0):∃b:Fin n→Bool,∃h:Fin d→Bool,(∀j∈K,h j=false) ∧∀a:Row n,AnalyticAt ℂ (restLog c K b h a) v:=by
  classical
  choose b bu using fun i=>rotate_at (c.unit_at (.inl i) v vb).2
  have hx(j):∃h:Bool,(j∈K→h=false) ∧(j∉K→AnalyticAt ℂ (rotatedLog h) (v j)):=by
    by_cases inK:j∈K
    · exact ⟨false,fun _=>rfl,fun e=>(e inK).elim⟩
    obtain ⟨h,ah⟩:=rotate_at (live j inK);exact ⟨h,fun e=>(inK e).elim,fun _=>ah⟩
  choose h hf ha using hx
  refine ⟨b,h,hf,fun a=>analyticAt_pi_iff.mpr (fun i=>?_)⟩
  apply AnalyticAt.add _ analyticAt_const
  apply AnalyticAt.add ((bu i).comp (c.unit_at _ _ vb).1)
  apply Finset.analyticAt_fun_sum;intro j _
  apply analyticAt_const.mul
  by_cases mem:j∈K
  · simpa [dropLog,mem] using (analyticAt_const (𝕜:=ℂ) (v:=(0:ℂ)) (x:=v))
  · simp only [dropLog,if_neg mem];exact (ha j mem).comp (f:=fun x:Vec d=>x j) (analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=v)) j)

omit [Fintype J] in
theorem face_identity (c:SignedChart W (marks f) d)(K:Finset (Fin d))(b:Fin n→Bool)(h:Fin d→Bool)(a:Row n)(v:Vec d)
    {w:Vec n}(eq:w=baseRaw c b h v+periodShift a):
    realVector w=realVector (restLog c K b h a v)+faceMap c K (readFace K (realVector (chartParamLog h v))) ∧
    imagVec w=imagVec (restLog c K b h a v)+faceMap c K (readFace K (imagVec (chartParamLog h v))):=by
  have split(i:Fin n):
      lin (atlasOrder c i) (chartParamLog h v)=lin (atlasOrder c i) (dropLog K h v)+lin (atlasOrder c i) (fillFace K (readFace K (chartParamLog h v))):=by
    rw [lin,lin,lin,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _;rw [fill_read]
    by_cases hj:j∈K <;>simp [dropLog,hj,chartParamLog]
  have baseeq(i):w i=restLog c K b h a v i+lin (atlasOrder c i) (fillFace K (readFace K (chartParamLog h v))):=by
    rw [eq];change _+lin _ _+_=(_+lin _ _+_)+_;rw [split];ring
  constructor <;> funext i
  · change (w i).re=(restLog c K b h a v i).re+(realRows (atlasOrder c) (fillFace K (readFace K (realVector (chartParamLog h v)))) i)
    rw [baseeq,Complex.add_re,realRows_coord];congr 1
    simp only [lin,wt,Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]
    apply Finset.sum_congr rfl;intro j _;rw [fill_read,fill_read]
    by_cases hj:j∈K <;>simp [hj,realVector]
  · change (w i).im=(restLog c K b h a v i).im+(realRows (atlasOrder c) (fillFace K (readFace K (imagVec (chartParamLog h v)))) i)
    rw [baseeq,Complex.add_im,realRows_coord];congr 1
    simp only [lin,wt,Complex.im_sum,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
    apply Finset.sum_congr rfl;intro j _;rw [fill_read,fill_read]
    by_cases hj:j∈K <;>simp [hj,imagVec]
end EAC.ResultI.Phase15
end



