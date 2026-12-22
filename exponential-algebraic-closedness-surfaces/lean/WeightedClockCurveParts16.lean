module
public import WeightedTrueCoordinateBank16
public import ECCountPhysicalDarg16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {p n b:ℕ}
def fixedRoot (t:ℂ)(f:Plane→ℂ)(v:Vec 3):Prop:=v 0=t ∧ f (v 1,v 2)=0
theorem fixedRoot_eq (f:Vec 3→Vec n)(H:Rows b n)(c a:Fin b→Fin p)(q:Vec p)(t:ℂ)(P:MvPolynomial (Vars p 3 n b) ℂ):
    cutRoot f H (Fin.succ∘c) (Fin.succ∘a) (Fin.cons t q) (fixOld P)=fixedRoot t (fiberValue f H c a q t P):=by
  ext z;rw [cutRoot,Fin.forall_fin_two]
  have a0:value f H (Fin.succ∘c) (Fin.succ∘a) (Fin.cons t q) z (fixOld P 0)=z 0-t:=by simp [value,fixOld,env]
  have a1:fixOld P 1=rename upVar P:=rfl
  rw [a0,a1,read_up f H c a q t z P,sub_eq_zero];change (z 0=t ∧ _)↔(z 0=t ∧ _)
  apply and_congr_right;intro tz
  have same:vecClock (t,(z 1,z 2))=z:=by rw [←tz];exact vecClock.apply_symm_apply z
  change (value f H c a q z P=0) ↔ (value f H c a q (vecClock (t,(z 1,z 2))) P=0)
  rw [same]
def liftChart (t:ℂ)(φ:ℂ→Plane)(z:ℂ):Vec 3:=vecClock (t,φ z)
def bankDom {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(G:Plane→ℂ)(i:ℕ):Set ℂ:=
    (B.C i).D∩(B.C i).φ ⁻¹' {q|AnalyticAt ℂ G q}
def bankPart {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(T:Set Plane)(i:ℕ):Set ℂ:=B.piece i∩(B.C i).φ ⁻¹' T
theorem lift_analytic {φ:ℂ→Plane}{z:ℂ}(ag:AnalyticAt ℂ φ z)(t:ℂ):AnalyticAt ℂ (liftChart t φ) z:=by
  apply analyticAt_pi_iff.mpr;intro j;fin_cases j
  · exact analyticAt_const
  · exact analyticAt_fst.comp ag
  · exact analyticAt_snd.comp ag
theorem lift_parts {F G:Plane→ℂ}{S T:Set Plane}(B:PatchBank F S)
    (coords:∀i,∀q∈B.P i,∃j:Bool,(B.C i).τ=coordL j)(mt:MeasurableSet T)
    (ag:∀x∈S∩T,AnalyticAt ℂ G x)(t:ℂ):
    CurveParts (fixedRoot t F) (fun i=>liftChart t (B.C i).φ) (bankDom B G) (bankPart B T):=by
  have pr(i:ℕ):B.P i⊆S:=(subset_iUnion B.P i).trans B.total.subset
  have atp(i z)(m:z∈bankPart B T i):AnalyticAt ℂ G ((B.C i).φ z):=ag _ ⟨pr i m.1.2,m.2⟩
  have vin:Injective (fun x:Plane=>vecClock (t,x)):=fun _ _ h=>congrArg Prod.snd (vecClock.injective h)
  refine ⟨fun i=>(B.C i).φa.continuousOn.isOpen_inter_preimage (B.C i).od (isOpen_analyticAt ℂ G),
    fun i=>meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) mt,
    fun i z m=>⟨m.1.1,atp i z m⟩,?_,?_,?_⟩
  · intro i z zi y yi eq
    have same: (B.C i).φ z=(B.C i).φ y:=vin eq
    exact ((B.C i).reads z zi.1.1).2.symm.trans ((congrArg (B.C i).τ same).trans ((B.C i).reads y yi.1.1).2)
  · intro i j ne;apply Set.disjoint_left.mpr
    rintro _ ⟨z,m,rfl⟩ ⟨u,n,e⟩
    exact Set.disjoint_left.mp (B.sep ne) m.1.2 (vin e ▸ n.1.2)
  · intro i z m;obtain ⟨b,cb⟩:=coords i _ m.1.2
    let j:Fin 3:=if b then 2 else 1
    have coord(v:Plane):(vecClock (t,v)) j=coordL b v:=by cases b <;>rfl
    have coord'(v:Vec 3):coordL b (v 1,v 2)=v j:=by cases b <;>rfl
    let y:=(B.C i).φ z
    have inO:y∈(B.C i).O:=B.sub i m.1.2
    have ev:∀ᶠv in 𝓝 (liftChart t (B.C i).φ z),(v 1,v 2)∈(B.C i).O:=
      ((continuous_apply (1:Fin 3)).prodMk (continuous_apply (2:Fin 3))).continuousAt.eventually ((B.C i).oo.mem_nhds inO)
    refine ⟨j,(coord y).trans (cb ▸ ((B.C i).reads z m.1.1).2),⟨rfl,((B.C i).reads z m.1.1).1⟩,?_⟩
    filter_upwards [ev] with v vm;intro root
    have back:=(B.C i).back _ vm root.2
    rw [cb,coord'] at back
    change v=vecClock (t,(B.C i).φ (v j));rw [back,←root.1];exact (vecClock.apply_symm_apply v).symm
end EAC.ResultI.Weighted15.Divisor16
end
