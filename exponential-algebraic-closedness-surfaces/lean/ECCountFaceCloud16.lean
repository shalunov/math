module
public import ECCountRunBranches16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}{W:Set (Point n)}{f:J→Vec n→ℂ}
def planeTrap {a:ℕ}(M:ℕ→Space a→L[ℝ]Space d)(T:Submodule ℝ (Space d)):Prop:=
  ∀(φ:ℕ→ℕ),Tendsto φ atTop atTop→∀(s:ℕ→Space d)(t:Space d),(∀ᶠi in atTop,s i∈(M (φ i)).toLinearMap.range)→Tendsto s atTop (𝓝 t)→t∈T

theorem closed_face_angles (c:SignedChart W (marks f) d)(K:Finset (Fin d))(kn:K.Nonempty)
    (b:Fin n→Bool)(h:Fin d→Bool)(q:Row n)(hf:∀j∈K,h j=false)
    (M:ℕ→Space n→L[ℝ]Space d)(N:Space n→L[ℝ]Space d)(mt:Tendsto M atTop (𝓝 N))
    (T:Submodule ℝ (Space d))(cap:finrank ℝ T≤K.card)(trap:planeTrap (fun i=>(M i).comp (faceMap c K)) T)(r:Space d):
    ∃Q:Set (Space d),volume Q=0 ∧∀β:Space d,∀R:ChartRun c M r β,
    (∀j∈K,R.center j=0)→AnalyticAt ℂ (restLog c K b h q) R.center→(∀i,R.a i=baseRaw c b h (R.w i)+periodShift q)→β∈Q:=by
  classical
  let H:Vec Kᶜ.card→Vec d:=extendReal N.toLinearMap∘restLog c K b h q∘fillFace Kᶜ
  let P:=faceMap c K
  obtain ⟨Q,nul,catcher⟩:=face_regular_or_null H (N.comp P) T (by simpa using K.card_compl_add_card.le) cap r
  refine ⟨Q,nul,fun β R van an codes=>?_⟩
  let z:=readFace Kᶜ R.center
  have fill:fillFace Kᶜ z=R.center:=by
    funext j;rw [show fillFace Kᶜ z j=_ from fill_read Kᶜ R.center j]
    by_cases hj:j∈K <;>simp [hj,fun e=>van j e]
  have hz:H z=extendReal N.toLinearMap (restLog c K b h q R.center):=by simp [H,fill]
  have az:AnalyticAt ℂ H z:=(extendReal _).analyticAt _ |>.comp (an.comp_of_eq (face_analytic Kᶜ z) fill)
  let X(i):=readFace K (realVector (chartParamLog h (R.w i)))
  let Y(i):=readFace K (imagVec (chartParamLog h (R.w i)))
  let V(i):=restLog c K b h q (R.w i)
  let A(i):=M (R.idx i)
  have ac:Tendsto A atTop (𝓝 N):=mt.comp R.cofinal
  have cv:Tendsto V atTop (𝓝 (restLog c K b h q R.center)):=an.continuousAt.tendsto.comp R.near
  have real:=moving_input ac (continuous_realVector.continuousAt.tendsto.comp cv)
  have imag:=moving_input ac (continuous_imagVec.continuousAt.tendsto.comp cv)
  have rc:Tendsto (fun i=>A i (realVector (V i))) atTop (𝓝 (realVector (H z))):=by
    rw [hz,(extend_read ..).1];exact real
  have ic:Tendsto (fun i=>A i (imagVec (V i))) atTop (𝓝 (imagVec (H z))):=by
    rw [hz,(extend_read ..).2];exact imag
  refine catcher β z az (fun i=>(A i).comp P) ?_ ?_ X Y ?_ ?_ ?_ ?_
  · have ct:Continuous (fun D:Space n→L[ℝ]Space d=>D.comp P):=by fun_prop
    exact ct.continuousAt.tendsto.comp ac
  · exact fun s t st lim=>trap R.idx R.cofinal s t (Eventually.of_forall st) lim
  · obtain ⟨j,jm⟩:=kn
    exact face_re_escape K h R.w R.near (fun i=>(R.live i).1) jm (van _ jm) (hf _ jm)
  · exact ⟨_,Eventually.of_forall (fun i=>face_im_bounded K h (R.w i))⟩
  · apply (R.real.sub rc).congr';apply Eventually.of_forall;intro i
    have eq:realVector (R.a i)=realVector (V i)+P (X i):=(face_identity c K b h q (R.w i) (codes i)).1
    change A i (realVector (R.a i))-A i (realVector (V i))=A i (P (X i))
    rw [eq,map_add];abel
  · apply (R.imag.sub ic).congr';apply Eventually.of_forall;intro i
    have eq:imagVec (R.a i)=imagVec (V i)+P (Y i):=(face_identity c K b h q (R.w i) (codes i)).2
    change A i (imagVec (R.a i))-A i (imagVec (V i))=A i (P (Y i))
    rw [eq,map_add];abel

end EAC.ResultI.Phase15
end

