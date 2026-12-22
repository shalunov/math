module
public import StrictStarFlags16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Star16
open Count.HP.Path.Relative
variable {n:ℕ} {W Y:Set (Point n)}
def dotZ (r a:Row n):ℤ:=∑i,r i*a i
def direction (a:Row n):WeightCone n:=fun i=>-(a i:ℝ)
theorem order_wt (r a:Row n):wt r (direction a)=-(dotZ r a:ℝ):=by
  simp [wt,direction,dotZ,Finset.sum_neg_distrib]

def rescale (a:Row n) (t:ℂ) (z:Vec n):Vec n:=fun i=>t^(a i)*z i
def family (a:Row n) (W:Set (Point n)):Set (ℂ×Vec n):=
  {x|x.1≠0 ∧ ∃p∈W,p.2=rescale a x.1 x.2}
def initial (a:Row n) (W:Set (Point n)):Set (Vec n):=
  {z|Torus z ∧ ((0:ℂ),z)∈closure (family a W)}
theorem chi_rescale (r a:Row n) {t:ℂ} (nz:t≠0) (z:Vec n):
    chi r (rescale a t z)=t^dotZ r a*chi r z:=by
  simp only [rescale,chi,mul_zpow,Finset.prod_mul_distrib]
  congr 1
  simp only [dotZ,←zpow_mul,Int.mul_comm]
  generalize (Finset.univ:Finset (Fin n))=S
  induction S using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ nz]

theorem small_rows (hc:ClosedG Y) (hi:Irred Y) {I:Type} [Fintype I] (r:I→Row n)
    (w:WeightCone n) (hw:w∈Trop Y) (neg:∀i,wt (r i) w<0):
    ∀δ:ℝ,0<δ→∃q∈Y,∀i,‖chi (r i) q.2‖<δ:=by
  apply with_generic hi;intro K _ _ _ q hq
  let t:=genericCharacter hc hq
  have safe:(1:K)∉Submodule.span ℂ (NegSet t w):=
    (tropAt_iff_negative t w).mp (trop_eq_generic hc hq ▸ hw)
  obtain ⟨V,vc,vs⟩:=cone_dominating_valuation (NegSet t w) (negSet_mul t w) safe
  exact actual_character_small hc hq r V vc (fun j=>vs ⟨⟨r j,neg j⟩,rfl⟩)

theorem chi_at (r:Row n) {z:Vec n} (tz:Torus z):ContinuousAt (chi r) z:=by
  exact (Finset.analyticAt_fun_prod _ (fun j _=>((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt z).fun_zpow (tz j)) : AnalyticAt ℂ (chi r) z).continuousAt

/-- Actual tropical star inclusion for an arbitrary irreducible piece of the
special fibre. There is no Reifenberg, uniform-rate, smoothness or
multiplicity hypothesis at the boundary. -/
theorem initial_star (hc:ClosedG W) (hi:Irred W) (yc:ClosedG Y) (yi:Irred Y) (a:Row n)
    (inc:∀q∈Y,q.2∈initial a W) (w:WeightCone n) (hw:w∈Trop Y):
    ∀ᶠ t:ℝ in atTop,t•direction a+w∈Trop W:=by
  classical
  apply lex_ray hc hi;intro k r lex δ hp
  let I:Type:={j:Fin k//dotZ (r j) a=0}
  letI:Fintype I:=Fintype.ofFinite _
  have lexr (j):0<dotZ (r j) a ∨ dotZ (r j) a=0 ∧ wt (r j) w<0:=by
    simpa [lexNeg,order_wt] using lex j
  have neg (j:I):wt (r j.val) w<0:=by rcases lexr j.val with h|h;exact (h.ne' j.property).elim;exact h.2
  obtain ⟨q,qy,ss⟩:=small_rows yc yi (fun j:I=>r j.val) w hw neg δ hp
  obtain ⟨tz,clo⟩:=inc q qy
  let f (j:Fin k) (p:ℂ×Vec n):=p.1^(dotZ (r j) a).toNat*chi (r j) p.2
  have near(j):∀ᶠ x in 𝓝 ((0:ℂ),q.2),‖f j x‖<δ:=by
    have pick:ContinuousAt (Prod.snd:ℂ×Vec n→Vec n) ((0:ℂ),q.2):=continuous_snd.continuousAt
    have term:ContinuousAt ((chi (r j))∘(Prod.snd:ℂ×Vec n→Vec n)) ((0:ℂ),q.2):=ContinuousAt.comp (f:=Prod.snd) (g:=chi (r j)) (chi_at (r j) tz) pick
    have ct:ContinuousAt (f j) ((0:ℂ),q.2):=
      (continuous_fst.continuousAt.pow _).mul term
    apply ct.norm.eventually_lt_const
    rcases lexr j with h|⟨e,_⟩
    · have hn:(dotZ (r j) a).toNat≠0:=by omega
      simpa [f,zero_pow hn] using hp
    simpa [f,e] using ss ⟨j,e⟩
  obtain ⟨x,hx,mem⟩:=(mem_closure_iff_nhds.mp clo) _ (eventually_all.mpr near)
  obtain ⟨xt,p,pw,eq⟩:=mem
  refine ⟨p,pw,fun j=>?_⟩
  rw [eq,chi_rescale _ _ xt]
  have n:0≤dotZ (r j) a:=by rcases lexr j with h|h;exact h.le;exact h.1.ge
  simpa only [f,←zpow_natCast,Int.toNat_of_nonneg n] using hx j
end EAC.ResultI.StrictCone.Star16
end
