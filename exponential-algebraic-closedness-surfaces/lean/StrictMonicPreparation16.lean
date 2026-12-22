module
public import StrictMonicBase16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def Prep {t:ℕ} (f:Vec t→ℂ) (p:Vec t):Prop:=∀ (I:Type) (F:Ultrafilter I) (x:I→Vec t),Tendsto x F (𝓝 p)→
    ∃h:Vec t→Vec t,h 0=p ∧ AnalyticAt ℂ h 0 ∧ IsMonomial (f∘h) ∧
      ∃v:I→Vec t,Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x
def polyfn (P:BP d) (x:Vec d):=MvPolynomial.eval x P
def vertfn (P:Eqn d) (x:Vec (d+1)):=height P (Fin.tail x,x 0)
theorem vert_an (P:Eqn d) (z:Vec (d+1)):AnalyticAt ℂ (vertfn P) z:=
  (analytic_height P _).comp ((tail_an _).prod (analyticAt_pi_iff.mp
    (show AnalyticAt ℂ (id:Vec (d+1)→_) z from analyticAt_id) 0))

theorem mon_pow {f:Vec d→ℂ} (m:IsMonomial f) (n:ℕ):IsMonomial (fun x=>f x^n):=by
  induction n with
  | zero=>simpa using (mon_const (d:=d) (c:=(1:ℂ)) one_ne_zero)
  | succ n h=>simpa only [pow_succ] using mon_mul h m

/-- Constructive dimension induction at an arbitrary compactification germ:
resolving one base polynomial implies full local resolution of a given monic
polynomial upstairs, including singular, repeated and reducible fibres. -/
theorem monic_over (Q:Eqn d) (qm:Q.Monic) (p:Vec (d+1))
    (base:∀L:BP d,L≠0→Prep (polyfn L) (Fin.tail p)):Prep (vertfn Q) p:=by
  classical
  obtain ⟨H,hm,⟨k,R,dvd⟩,L,nL,U,V,bez⟩:=reduced_majorant Q qm
  intro I F x xp
  obtain ⟨b,b0,ab,mL,w,wt,we⟩:=base L nL I F (fun i=>Fin.tail (x i)) ((tail_an p).continuousAt.tendsto.comp xp)
  obtain ⟨s,sp,m,mp,g,ag,fac,gaps⟩:=bezout_chart H hm L U V bez b ab mL
  let c:=p 0
  let z (i:I):Vec (d+1):=Fin.cons (x i 0) (w i)
  have lim:Tendsto z F (𝓝 (centre c)):=tendsto_pi_nhds.mpr fun j=>Fin.cases (tendsto_pi_nhds.mp xp 0) (fun i=>tendsto_pi_nhds.mp wt i) j
  have near:∀ᶠ t in 𝓝 (0:Vec d),∀y,height H (b (adjusted s m t),y)=∏j,(y-g j t):=by
    filter_upwards [ball_mem_nhds (0:Vec d) (show 0<rad by norm_num [rad])] with t ht;exact fac _ ht
  obtain ⟨h,h0,ah,mH,_,v,vt,ve⟩:=cylindrical_lift F z c lim H b ab s sp m mp g
    (fun i=>ag i _ (mem_ball_self (by norm_num [rad]))) near gaps
  let y:=pack b∘h
  have y0:y 0=p:=by
    change pack b (h 0)=p;rw [h0];change Fin.cons (p 0) (b 0)=p;rw [b0,Fin.cons_self_tail]
  have b_at:AnalyticAt ℂ b (Fin.tail (h 0)):=by rw [h0];exact ab
  have ay:AnalyticAt ℂ y 0:=(pack_an b_at).comp ah
  refine ⟨y,y0,ay,?_,v,vt,?_⟩
  · apply mon_factor (AnalyticAt.comp (f:=y) (vert_an Q _) ay) (AnalyticAt.comp (f:=y) (vert_an R _) ay) (mon_pow mH k)
    apply Eventually.of_forall;intro t
    have eq:=congrArg (fun a:Eqn d=>vertfn a (y t)) dvd
    change vertfn Q (y t)*vertfn R (y t)=vertfn H (y t)^k
    simpa only [vertfn,height,spec,Polynomial.map_mul,Polynomial.map_pow,Polynomial.eval_mul,Polynomial.eval_pow] using eq.symm
  filter_upwards [we,ve] with i e f
  change b (w i)=Fin.tail (x i) at e;change h (v i)=z i at f
  change pack b (h (v i))=x i;rw [f];change Fin.cons (x i 0) (b (w i))=x i;rw [e,Fin.cons_self_tail]

end EAC.ResultI.Toric16.Blow
end
