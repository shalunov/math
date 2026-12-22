module
public import TropicalEntireFactors15
public import StrictBranchProduct16
public import Mathlib.Analysis.Analytic.Polynomial
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15
abbrev PlaneEq := Polynomial (Polynomial ℂ)
def slice (P:PlaneEq) (x:ℂ):Polynomial ℂ:=P.map (evalRingHom x)
def graphEq (P:PlaneEq) (w:Vec 1 × ℂ):ℂ:=(slice P (w.1 0)).eval w.2

theorem analytic_eq (P:PlaneEq) (w:Vec 1 × ℂ):AnalyticAt ℂ (graphEq P) w:=by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    change AnalyticAt ℂ (fun u:Vec 1 × ℂ=>(slice (P+Q) (u.1 0)).eval u.2) w
    simpa only [graphEq,slice,Polynomial.map_add,eval_add,Pi.add_def] using hP.add hQ
  | monomial k c =>
    have v:AnalyticAt ℂ (fun w:Vec 1 × ℂ=>w.1 0) w:=(analyticAt_pi_iff.mp analyticAt_fst) 0
    have h:= (v.aeval_polynomial c).mul (analyticAt_snd (𝕜:=ℂ) (p:=w) |>.pow k)
    change AnalyticAt ℂ (fun u:Vec 1 × ℂ=>(slice ((monomial k) c) (u.1 0)).eval u.2) w
    simpa [slice,aeval_def,Pi.mul_def,Pi.pow_def] using h

theorem local_sheet_bank (P:PlaneEq) (mon:P.Monic) (x:ℂ)
    (reg:∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0):
    ∃g:Fin P.natDegree→ℂ→ℂ,(∀i,AnalyticAt ℂ (g i) x) ∧
      ∀ᶠ z in 𝓝 x,Function.Injective (fun i=>g i z) ∧ ∀y,(slice P z).eval y=∏i,(y-g i z):=by
  classical
  have deg (z:ℂ):(slice P z).natDegree=P.natDegree:=mon.natDegree_map _
  have first:=Toric16.Kummer.all_roots_numbered (slice P x) (mon.map _) reg
  rw [deg x] at first
  obtain ⟨y,yi,yr⟩:=first
  let V:ℂ→Vec 1:=fun z _=>z
  have va:AnalyticAt ℂ V x:=analyticAt_pi_iff.mpr fun _=>analyticAt_id
  have root (i:Fin P.natDegree):∃g:ℂ→ℂ,AnalyticAt ℂ g x ∧ g x=y i ∧
      ∀ᶠ z in 𝓝 x,(slice P z).eval (g z)=0:=by
    obtain ⟨b,ab,bx,eq,_⟩:=analytic_simple_branch (analytic_eq P (V x,y i)) (yr i) ((slice P x).hasDerivAt _) (reg _ (yr i))
    exact ⟨b∘V,ab.comp va,bx, va.continuousAt.tendsto.eventually eq⟩
  choose g ga gx gr using root
  have distinct (i j:Fin P.natDegree):∀ᶠ z in 𝓝 x,i≠j → g i z≠g j z:=by
    by_cases h:i=j
    · exact Eventually.of_forall fun _ n=>False.elim (n h)
    · have ne:g i x≠g j x:=by rw [gx,gx];exact yi.ne h
      filter_upwards [((ga i).continuousAt.sub (ga j).continuousAt).eventually_ne (sub_ne_zero.mpr ne)] with z nz _
      exact sub_ne_zero.mp nz
  refine ⟨g,ga,?_⟩
  filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr (distinct i),eventually_all.mpr gr] with z diff sol
  have inj:Function.Injective (fun i=>g i z):=fun i j h=>by_contra fun ne=>diff i j ne h
  exact ⟨inj,Toric16.Kummer.eval_numbered (slice P z) (mon.map _) _ inj (deg z) sol⟩

def chosenFactor (P:PlaneEq) (L:(ℂ × ℂ) → Prop) (x:ℂ):Polynomial ℂ:=
  ∏y∈(slice P x).roots.toFinset.filter (fun y=>L (x,y)), (X-C y)

theorem factor_germ (P:PlaneEq) (mon:P.Monic) (L:(ℂ × ℂ) → Prop) (x:ℂ)
    (reg:∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0)
    (loc:∀y,(slice P x).eval y=0 → ∀ᶠ w in 𝓝 (x,y),(slice P w.1).eval w.2=0→(L w↔L (x,y))):
    ∃g:Fin P.natDegree→ℂ→ℂ,∃I:Finset (Fin P.natDegree),
      (∀i,AnalyticAt ℂ (g i) x) ∧ ∀ᶠ z in 𝓝 x,chosenFactor P L z=∏i∈I,(X-C (g i z)):=by
  classical
  obtain ⟨g,ga,bank⟩:=local_sheet_bank P mon x reg
  have root (z:ℂ) (dec:∀y,(slice P z).eval y=∏i,(y-g i z)) (i:Fin P.natDegree):(slice P z).eval (g i z)=0:=by rw [dec];exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have color (i):∀ᶠ z in 𝓝 x,L (z,g i z) ↔ L (x,g i x):=by
    have c:Tendsto (fun z=>(z,g i z)) (𝓝 x) (𝓝 (x,g i x)):=tendsto_id.prodMk_nhds (ga i).continuousAt
    filter_upwards [bank,c.eventually (loc _ (root _ bank.self_of_nhds.2 i))] with z bz cz
    exact cz (root _ bz.2 i)
  let I:=Finset.univ.filter fun i=>L (x,g i x)
  refine ⟨g,I,ga,?_⟩
  filter_upwards [bank,eventually_all.mpr color] with z bz cz
  let a:Fin P.natDegree ↪ ℂ:=⟨fun i=>g i z,bz.1⟩
  have mem (y:ℂ):y∈(slice P z).roots.toFinset ↔ ∃i,y=g i z:=by simp only [Multiset.mem_toFinset,mem_roots (show slice P z≠0 from (mon.map _).ne_zero),IsRoot.def,bz.2,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  have eq: (slice P z).roots.toFinset.filter (fun y=>L (z,y))=I.map a:=by
    ext y;simp only [Finset.mem_filter,mem,Finset.mem_map]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩;exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cz i).mp h⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,(cz i).mpr (Finset.mem_filter.mp hi).2⟩
  rw [chosenFactor,eq,Finset.prod_map];rfl

end EAC.ResultI.StrictCone.Curve15
end
