module
public import StrictSelectedWedge16
public import StrictToricDimension16
public import StrictFiniteComponents16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n s:ℕ} {I J:Type} [Fintype I] [Fintype J]
theorem finite_chart_wedge (W:I→Set (Point n)) (d:I→ℕ) (model:∀i,Model (W i) (d i)) (cap:∀i,d i≤s)
    (N:Matrix (Fin s) (Fin n) ℝ) (U:Set (Space s)) (op:IsOpen U) (ne:U.Nonempty)
    (sp:U ⊆ ⋃i,N.mulVec '' Trop (W i))
    (f:I→J→Vec n→ℂ) (poly:∀i j,Poly (f i j)) (live:∀i j,∃p∈W i,f i j p.2≠0):
    ∃i,d i=s ∧∃g:Vec s→Vec n,∃t:Vec s,AnalyticAt ℂ g t ∧Torus (g t) ∧
      (∀ᶠ z in 𝓝 t,g z∈Prod.snd '' W i ∧∀j,f i j (g z)≠0) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  classical
  have pp(i:I)(a:Fin n⊕J):Poly (marks (f i) a):=by
    cases a with
    | inl j=>exact .x j
    | inr j=>exact poly i j
  have pl(i:I)(a:Fin n⊕J):∃p∈W i,marks (f i) a p.2≠0:=by
    cases a with
    | inr j=>exact live i j
    | inl j=>obtain ⟨p,mem⟩:=(model i).irred.1;exact ⟨p,mem,(model i).closed.1 _ mem j⟩
  choose B cov using fun i=>global_signed_gen (model i) (marks (f i)) (pp i) (pl i)
  let A:Type:=Σi:I,{c:SignedChart (W i) (marks (f i)) (d i)//c∈B i}
  let H(a:A):=(N.mulVecLin.comp (realRows (atlasOrder a.2.val))).range
  have some:∃a:A,H a=⊤:=by
    by_contra! no
    obtain ⟨y,inU,avoid⟩:=(dense_iInter_of_isOpen (fun a:A=>(H a).closed_of_finiteDimensional.isOpen_compl)
      (fun a=>dense_compl_space _ (no a))).inter_open_nonempty U op ne
    obtain ⟨i,w,hw,ey⟩:=mem_iUnion.mp (sp inU)
    obtain ⟨c,mem,t,et⟩:=span_cover (model i) (B i) (cov i) w hw
    exact (mem_iInter.mp avoid ⟨i,⟨c,mem⟩⟩) ⟨t,by change N.mulVec (realRows _ t)=y;rw [et,ey]⟩
  obtain ⟨⟨i,c,hc⟩,good⟩:=some
  have sur:Function.Surjective (N.mulVecLin.comp (realRows (atlasOrder c))):=LinearMap.range_eq_top.mp good
  have ge:s≤d i:=by simpa using LinearMap.finrank_le_finrank_of_surjective sur
  have eq:d i=s:=le_antisymm (cap i) ge
  subst s
  exact ⟨i,rfl,chart_wedge_of_rank c N good⟩
end EAC.ResultI.Phase15
end
