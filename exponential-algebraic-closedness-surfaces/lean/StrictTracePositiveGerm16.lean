module
public import StrictTracePresentation16
public import StrictFaceCenter16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14 Return14 Toric16.Residue Toric16.General16
variable {d n:ℕ} {S:Set (Vec n)}
def Presentation.projection (D:Presentation S d) (t:Vec n):Vec d:=fun i=>MvPolynomial.eval t (D.base i)
def Presentation.root (D:Presentation S d) (t:Vec n):ℂ:=MvPolynomial.eval t D.primitive
theorem Presentation.proj_an (D:Presentation S d) (t:Vec n):AnalyticAt ℂ D.projection t:=
  analyticAt_pi_iff.mpr fun i=>polynomial_analytic _ _
theorem Presentation.live_poly (D:Presentation S d) (Q:BP d) (qn:Q≠0):∃t∈S,eval (D.projection t) Q≠0:=by
  by_contra! h
  apply qn;apply MvPolynomial.funext;intro y
  rw [map_zero];exact D.dominate _ (poly_eval Q) h y

theorem full_germ (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (g:Vec d→Vec n) (ag:AnalyticAt ℂ g 0) (inj:Function.Injective (fderiv ℂ g 0))
    (within:∀ᶠt in 𝓝 0,g t∈S):space g=S:=by
  have sub:space g⊆S:=by
    intro t ht;apply pr.2.1;intro f pf van
    exact (germ_iff g pf).mpr (within.mono fun x hx=>van (g x) hx) t ht
  by_contra ne
  have drop:=proper_subvariety_degree (prime g ag) pr (ssubset_of_subset_of_ne sub ne)
  exact (drop.trans_le (coordinate_degree S pr up)).not_ge (immersed_degree g 0 ag inj (nearby g))

theorem proper_germ_meets_base (D:Presentation S d) (g:Vec d→Vec n) (full:space g=S):
    ∃ᶠ t in 𝓝 0,D.projection (g t)∈unramified D.L:=by
  let Q:=D.L*∏i:Fin d,(MvPolynomial.X i:BP d)
  have qn:Q≠0:=mul_ne_zero D.live (Finset.prod_ne_zero_iff.mpr fun i _=>X_ne_zero i)
  obtain ⟨t,ts,nt⟩:=D.live_poly Q qn
  have p:Poly (fun v:Vec n=>eval (D.projection v) Q):=(poly_eval Q).comp _ fun i=>poly_eval (D.base i)
  by_contra! no
  have zero:∀ᶠ y in 𝓝 0,eval (D.projection (g y)) Q=0:=by
    filter_upwards [no] with y hy
    by_contra nz;apply hy
    simp only [Q,map_mul,map_prod,MvPolynomial.eval_X] at nz
    exact ⟨left_ne_zero_of_mul nz,fun i=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ _)⟩
  exact nt ((germ_iff g p).mpr zero t (full ▸ ts))

theorem presentation_germ (D:Presentation S d) {k:ℕ} (g:Vec k→Vec n) (t:Vec k)
    (an:AnalyticAt ℂ g t) (keep:∀ᶠ y in 𝓝 t,g y∈S) (n0:eval (D.projection (g t)) D.L≠0):
    let a:=D.projection ∘ g
    let r:=D.root ∘ g
    let h:=coordsAlong D.Z (rootSheet D.p (a t) (r t))
    (r t∈roots D.p (a t)) ∧ (∀i,AnalyticAt ℂ (h i) (a t)) ∧ ∀i,(fun y=>g y i)=ᶠ[𝓝 t] (h i ∘ a):=by
  dsimp only
  let a:=D.projection ∘ g
  let r:=D.root ∘ g
  have aa:AnalyticAt ℂ a t:=(D.proj_an _).comp an
  have ar:AnalyticAt ℂ r t:=(polynomial_analytic D.primitive _).comp an
  have back:=D.back _ keep.self_of_nhds n0
  have rt:(spec D.p (a t)).eval (r t)=0:=back.1
  have ff:=D.full _ n0 (r t) rt
  have sl:realizes D.p (a t) (r t) (rootSheet D.p (a t) (r t)):=rootSheet_spec D.p rt ff.1
  have higher:∀ᶠ y in 𝓝 t,eval (a y) D.L≠0:=((polynomial_analytic D.L _).comp aa).continuousAt.eventually_ne n0
  have unique:=((aa.continuousAt.prodMk ar.continuousAt).tendsto.eventually sl.2.2.2)
  refine ⟨Multiset.mem_toFinset.mpr ((mem_roots (show spec D.p (a t)≠0 from (D.mon.map _).ne_zero)).mpr rt),?_,?_⟩
  · intro i
    change AnalyticAt ℂ ((D.Z i) ∘ (fun y=>(y,rootSheet D.p (a t) (r t) y))) (a t)
    apply AnalyticAt.comp (f:=fun y=>(y,rootSheet D.p (a t) (r t) y))
    · change AnalyticAt ℂ (D.Z i) (a t,rootSheet D.p (a t) (r t) (a t));rw [sl.2.1];exact (ff.2.1 i).1
    · exact analyticAt_id.prod sl.1
  · intro i;filter_upwards [keep,higher,unique] with y sy ok uq
    obtain ⟨rt,ct⟩:=D.back _ sy ok
    change g y i=D.Z i (a y,rootSheet D.p (a t) (r t) (a y))
    rw [show rootSheet D.p (a t) (r t) (a y)=r y from uq rt];exact (ct i).symm

theorem actual_positive_sheet (D:Presentation S d) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Matrix (Fin d) (Fin n) ℂ) (g:Vec d→Vec n) (ag:AnalyticAt ℂ g 0) (tg:Torus (g 0))
    (within:∀ᶠt in 𝓝 0,g t∈S) (live:invariantForm P (fun i t=>g t i) 0 axis≠0):
    ∃x∈unramified D.L,0<traceMass D.p D.Z P x:=by
  have same:=full_germ S pr up g ag (form_injective P g 0 ag live) within
  let a:=D.projection ∘ g
  let r:=D.root ∘ g
  have cont:ContinuousAt (fun t=>invariantForm P (fun i y=>g y i) t axis) 0:=
    (analytic_log_coefficient P _ axis 0 (fun i=>analyticAt_pi_iff.mp ag i) tg).continuousAt
  obtain ⟨t,good,an,keep,nz⟩:=((proper_germ_meets_base D g same).and_eventually
    (ag.eventually_analyticAt.and (within.eventually_nhds.and (cont.eventually_ne live)))).exists
  have aa:AnalyticAt ℂ a t:=(D.proj_an _).comp an
  obtain ⟨rt,anH,eq⟩:=presentation_germ D g t an keep good.1
  let h:=coordsAlong D.Z (rootSheet D.p (a t) (r t))
  have val:invariantForm P h (a t) axis≠0:=by
    intro zero;apply nz
    rw [form_germ P eq, invariantForm_pullback P h a t axis (fun i=>(anH i).differentiableAt) aa.differentiableAt,top_form_change,zero,mul_zero]
  refine ⟨a t,good,?_⟩
  apply lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr val))
  apply Finset.single_le_sum (f:=fun z=>‖invariantForm P (coordsAlong D.Z (rootSheet D.p (a t) z)) (a t) axis‖^2) (fun i _=>sq_nonneg _)
  exact rt
end EAC.ResultI.StrictCone.Trace16
end
