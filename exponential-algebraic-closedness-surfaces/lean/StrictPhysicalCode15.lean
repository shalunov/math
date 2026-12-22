module
public import StrictSemialgebraicRoot15
public import StrictWeightedO215
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone StrictCone.Freeze15 Return14 Normal14
variable {n d m k:ℕ} {V:Set (Point n)} {α:Type} {U:Set (α→ℂ)} {b:Bool}
theorem ec_old {h:α→ℂ} (e:Expr b U h) (n:ℕ):Expr b (extra U n) (fun a=>h a.1):=
  e.subst_input id Prod.fst (fun v hv=>.var (.inl ⟨v,hv,rfl⟩))
theorem complex_ex {P:α→Vec n→Prop}
    (h:Form b (extra U n) (fun a=>P a.1 a.2.1)):
    Form b U (fun a=>∃y,P a y):=by
  apply (Form.ex h).congr;intro a
  exact ⟨fun ⟨p,e⟩=>⟨p.1,e⟩,fun ⟨p,e⟩=>⟨(p,0),e⟩⟩
theorem expr_pow {h:α→ℂ} (e:Expr b U h) (k:ℕ):Expr b U (fun a=>h a^k):=by
  induction k with
  | zero=>simpa only [pow_zero] using Expr.const (b:=b) (U:=U) 1
  | succ k ih=>simpa only [pow_succ] using ih.mul e

def codedMap (G:Vec d→Vec n→Vec m) := ∀{α:Type} {U:Set (α→ℂ)} {z:α→Vec d} {v:α→Vec n},
  (∀j,Expr false U (fun a=>z a j))→(∀i,Expr false U (fun a=>v a i))→∀j,Expr false U (fun a=>G (z a) (v a) j)
theorem coded_transform {f:Vec (d+1)→Vec n} {z₀:Vec (d+1)} (cf:CodedPuncturedAt f z₀)
    (G:Vec (d+1)→Vec n→Vec m) (cg:codedMap G):CodedPuncturedAt (fun z=>G z (f z)) z₀:=by
  obtain ⟨A,code,hit⟩:=cf
  refine ⟨{p|∃y,(p.1,y)∈A ∧G p.1 y=p.2},?_,?_⟩
  · intro α U z v zf vf
    apply complex_ex
    let y (a:α×Point n):=a.2.1
    have fy (i):Expr false (extra U n) (fun a=>y a i):=.var (.inr ⟨.inl i,rfl⟩)
    apply (code (fun j=>ec_old (zf j) _) fy).conj
    exact (Form.all _ (fun i=>Form.eq (cg (fun j=>ec_old (zf j) n) fy i) (ec_old (vf i) _))).congr fun _=>funext_iff.symm
  filter_upwards [hit] with z hz nz v
  exact ⟨fun ⟨y,ay,eq⟩=>eq.symm.trans (congrArg (G z) ((hz nz y).1 ay)),
    fun eq=>⟨f z,(hz nz _).2 rfl,eq.symm⟩⟩

def restoreMap (w:WeightedContact V) (z:Vec 3) (y:Vec n):Vec n:=addMap w.H (fun j=>y j/(z 0)^scaleWeights w j)
theorem restore_code (w:WeightedContact V):codedMap (restoreMap w):=by
  intro α U z y hz hy i
  exact Expr.sum Finset.univ _ (fun j=>(Expr.const _).mul ((hy j).div (expr_pow (hz 0) _)))
theorem physical_code_near (surf:Surface V) (w:WeightedContact V) (onB:w.onBase)
    (v:Fin 2→ℝ) (hy:imagCenter v∈w.O):
    ∀ᶠ c in 𝓝 v,∃ᶠ b in 𝓝 c,CodedPuncturedAt (fun z=>w.s (unpack z)) (center b) ∧
        CodedPuncturedAt (jointPhysical w) (center b):=by
  let f:=fun z:Vec 3=>w.s (unpack z)
  have af:AnalyticAt ℂ f (center v):=(unpack_center v ▸ w.hol _ hy).comp (unpack_an _)
  have later:=centers_cont.continuousAt.tendsto.eventually af.eventually_analyticAt
  obtain ⟨P,_,atv⟩:=physical_root_charts surf w onB v hy
  filter_upwards [atv,later.eventually_nhds] with c many an
  apply many.mp;filter_upwards [an] with b ab roots
  obtain coded:=simple_chart_code f (center b) ab P roots
  exact ⟨coded,coded_transform coded _ (restore_code w)⟩
theorem code_open {z:Vec (d+1)} {f:Vec (d+1)→Vec n} (h:CodedPuncturedAt f z):
    ∀ᶠ x in 𝓝 z,CodedPuncturedAt f x:=by
  obtain ⟨S,sc,hs⟩:=h
  exact hs.eventually_nhds.mono fun _ e=>⟨S,sc,e⟩
end EAC.ResultI.Phase15
end
