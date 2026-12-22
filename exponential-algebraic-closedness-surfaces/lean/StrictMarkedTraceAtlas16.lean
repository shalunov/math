module
public import StrictTracePayment16
public import StrictShrunkLifts16
public import StrictDescentStep16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MvPolynomial MeasureTheory Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14 Return14 Toric16 Toric16.FiniteAtlas Toric16.General16
variable {d n:ℕ} {W:Set (Point n)}
def affine (W:Set (Point n)):=chartVar W (fun _=>false)
theorem tmem {v:Vec n} (w:v∈Prod.snd '' W):v∈affine W:=by
  apply Toric16.to_hull
  refine ⟨v,w,?_⟩;ext i;simp [Toric16.flip]
theorem of_tmem (M:Model W d) {v:Vec n} (v0:Torus v) (vs:v∈affine W):v∈Prod.snd '' W:=by
  obtain ⟨u,uw,eq⟩:=(actual_trace_gen M _ v0).mp vs
  have uv:u=v:=by simpa [show (Toric16.flip (fun _:Fin n=>false))=id from funext fun _=>funext fun _=>by simp [Toric16.flip]] using eq
  exact uv ▸ uw
abbrev MarkId (n d:ℕ):=Fin n ⊕ (Fin d ⊕ Unit)
def tests (D:Presentation (affine W) d):MarkId n d→Vec n→ℂ:=Sum.elim (fun i v=>v i)
  (Sum.elim (fun i t=>D.projection t i) (fun _ t=>eval (D.projection t) D.L))
theorem tests_poly (D:Presentation (affine W) d) (i:MarkId n d):Poly (tests D i):=by
  cases i with
  | inl i=>exact .x _
  | inr j=>cases j with
    | inl i=>exact poly_eval (D.base i)
    | inr _=>exact (poly_eval D.L).comp _ (fun i=>poly_eval (D.base i))
theorem tests_live (M:Model W d) (D:Presentation (affine W) d) (i:MarkId n d):
    ∃p∈W,tests D i p.2≠0:=by
  have poly:=tests_poly D i
  have large:∃t∈affine W,tests D i t≠0:=by
    cases i with
    | inl i=>obtain ⟨w,hw⟩:=M.irred.1;exact ⟨_,tmem ⟨w,hw,rfl⟩,M.closed.1 _ hw i⟩
    | inr j=>cases j with
      | inl i=>change ∃t∈affine W,D.projection t i≠0;simpa only [MvPolynomial.eval_X] using D.live_poly (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      | inr _=>exact D.live_poly D.L D.live
  obtain ⟨t,ts,nz⟩:=large
  by_contra! van;apply nz;apply ts _ poly
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have id:Toric16.flip (fun _:Fin n=>false) p.2=p.2:=by ext i;simp [Toric16.flip]
  rw [id];exact van _ hp

abbrev Charts (D:Presentation (affine W) d):=SignedChart W (tests D) d
variable {D:Presentation (affine W) d}
def order (c:Charts D):Rows n d:=fun i=>c.order (.inl i)
def units (c:Charts D) (i:Fin n):Vec d→ℂ:=c.unit (.inl i)
def cutOrder (c:Charts D):Rows ((d+d)+1) d:=Fin.cons (c.order (.inr (.inr ())))
  (Fin.append (fun i=>c.order (.inr (.inl i))) (fun i=>-c.order (.inr (.inl i))))
def cutUnit (c:Charts D):Fin ((d+d)+1)→Vec d→ℂ:=Fin.cons (c.unit (.inr (.inr ())))
  (Fin.append (fun i=>c.unit (.inr (.inl i))) (fun i t=>(c.unit (.inr (.inl i)) t)⁻¹))
theorem cutUnit_good (c:Charts D) (i) {t:Vec d} (ht:t∈ball 0 (2*c.rad)):
    AnalyticAt ℂ (cutUnit c i) t ∧ cutUnit c i t≠0:=by
  cases i using Fin.cases with
  | zero=>exact c.unit_at _ _ ht
  | succ j=>cases j using Fin.addCases with
    | left j=>simpa only [cutUnit,Fin.cons_succ,Fin.append_left] using c.unit_at (.inr (.inl j)) t ht
    | right j=>simp only [cutUnit,Fin.cons_succ,Fin.append_right]
               exact ⟨(c.unit_at _ _ ht).1.fun_inv (c.unit_at _ _ ht).2,inv_ne_zero (c.unit_at _ _ ht).2⟩

theorem cx_eq (c:Charts D) {t:Vec d} (ht:t∈ball 0 (2*c.rad)) (tt:Torus t) (i:Fin n):
    c.orig t i=chartMonomial (order c) (units c) i t:=c.mark (.inl i) t ht tt
theorem mark_eq (c:Charts D) {t:Vec d} (ht:t∈ball 0 (2*c.rad)) (tt:Torus t):
    baseMarks D.L (c.base D.projection t)=fun j=>chartMonomial (cutOrder c) (cutUnit c) j t:=by
  funext j;cases j using Fin.cases with
  | zero=>exact c.mark (.inr (.inr ())) t ht tt
  | succ k=>cases k using Fin.addCases with
    | left j=>simp only [marks_coord,chartMonomial,monMap,cutOrder,cutUnit,Fin.cons_succ,Fin.append_left]
              exact c.mark (.inr (.inl j)) t ht tt
    | right j=>
      simp only [marks_inv,chartMonomial,monMap,cutOrder,cutUnit,Fin.cons_succ,Fin.append_right]
      change (D.projection (c.orig t) j)⁻¹=_
      rw [show D.projection (c.orig t) j=_ from c.mark (.inr (.inl j)) t ht tt]
      simp [chi,Finset.prod_inv_distrib,mul_comm]
theorem tor_near (c:Charts D) {t:Vec d} (ht:t∈ball 0 (2*c.rad)) (tt:Torus t):
    ∀ᶠ u in 𝓝 t,u∈ball (0:Vec d) (2*c.rad) ∧ Torus u:=
  inter_mem (isOpen_ball.mem_nhds ht) ((torus_isOpen _).mem_nhds tt)
theorem no_face (_M:Model W (d+1)) {D:Presentation (affine W) (d+1)} (c:Charts D)
    (P:Matrix (Fin (d+1)) (Fin n) ℂ) (no:¬OneFace W P):
    ∀ᶠ z in 𝓝 (0:Vec (d+1)),∀j,z j=0→(∀k,k≠j→z k≠0)→normedVolume P (order c) (units c) z=0:=by
  have h0:0∈ball (0:Vec (d+1)) (2*c.rad):=mem_ball_self (by linarith [c.positive])
  apply eventually_all.mpr;intro j
  by_contra! bad
  apply no
  refine ⟨order c,units c,j,fun i=>(c.unit_at _ _ h0).1,fun i=>(c.unit_at _ _ h0).2,?_,?_⟩
  · filter_upwards [isOpen_ball.mem_nhds h0] with t ht tt
    obtain ⟨p,hp,e⟩:=(c.genuine t ht tt).2
    exact ⟨p,hp,e.trans (funext fun i=>cx_eq c ht tt i)⟩
  · exact bad
end EAC.ResultI.StrictCone.Trace16
end
