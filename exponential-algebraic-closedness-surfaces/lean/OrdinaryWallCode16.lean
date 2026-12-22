module
public import OrdinaryDisplacedBox16
public import StrictSlopeContact14
public import TropicalActualFan15
public import StrictActualBoundary16
public import NativeChartInput14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Count Count.HP Count.HP.Local Count.HP.Uniform.SurfaceSigns
variable {n:ℕ} {X:Set (Vec n)} {W:Set (Point n)} {A:Rows 2 n}
variable {α:Type} {U:Set (α→ℂ)}
theorem wt_term (a:Row n) {x:α→Space n} (h:Tuple U x):Term U (fun z=>wt a (x z)):=by
  unfold wt Term
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  exact Expr.sum Finset.univ _ fun i=>(Expr.const _).mul (h i)

theorem fan_def {S:Set (Space n)} (f:SignFan S):Def S:=by
  classical
  obtain ⟨k,B,h⟩:=f
  let C:Finset (Fin k→Fin 3):=Finset.univ.filter (fun s=> ∃v∈S,∀i,sgn3 (wt (B i) v)=s i)
  have eqv (x:Space n):x∈S ↔ ¬∀s∈C,¬∀i,sgn3 (wt (B i) x)=s i:=by
    constructor
    · intro hx no
      exact no _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,fun _=>rfl⟩) (fun _=>rfl)
    intro yes;push_neg at yes
    obtain ⟨s,hs,t⟩:=yes
    obtain ⟨v,vs,sv⟩:=(Finset.mem_filter.mp hs).2
    exact (h x v (fun j=>(t j).trans (sv j).symm)).mpr vs
  exact ((Form.every C _ (fun s=>(Form.all _ (fun i=>Uniform.Trace14.sign_form_b (s i) (wt_term (B i) (identity n)))).neg)).neg).congr fun x=>(eqv x).symm

theorem regular_def (f:SignFan (Trop W)) (A:Rows 2 n):Def (RegularFlat W A):=by
  let B:Set (Space n):={x| x∈Trop W ↔ ∀i,wt (A i) x=0}
  have h:=fan_def f
  have k:Def {x:Space n|∀i,wt (A i) x=0}:=Form.all _ fun i=>Local.eq (wt_term (A i) (identity n)) (lit 0)
  have b:Def B:=((impl h k).conj (impl k h)).congr fun x=>Iff.intro (fun p=>Iff.intro p.1 p.2) (fun p=>⟨p.mp,p.mpr⟩)
  exact (h.conj (interior_form b)).congr fun x=>and_congr_right fun _=>mem_interior_iff_mem_nhds

theorem closed_regular_def (f:SignFan (Trop W)) (A:Rows 2 n):Def (closure (RegularFlat W A)):=by
  let B:=RegularFlat W A
  have h:=regular_def f A
  have b:Def Bᶜ:=h.neg
  exact (interior_form b).neg.congr fun x=>by simp [interior_compl,B]

theorem variety_form (hx:ClosedPrime X) {x:α→Vec n}
    (h:∀j,Expr true U (fun a=>x a j)):Pred U (fun a=>x a∈X):=by
  obtain ⟨L,_,hL⟩:=Toric16.Blow.finite_eqns X
  exact (Form.every L _ fun P=> Form.eq (Expr.poly (poly_eval P) h) (.const 0)).congr fun a=>
    (hL _).symm.trans ⟨fun hz=>hx.2.1 _ hz,fun hz=>Toric16.to_hull hz⟩
theorem physical_form (hx:ClosedPrime X) (f:SignFan (Trop W)) (A:Rows 2 n)
    {v:α→Space 2} (hv:Tuple U v):Pred U (fun a=>v a∈physicalContact W X A):=by
  let P:=fun (z:α×Point n)=>z.2.1∈X ∧ addMap A z.2.1=imaginaryBase (v z.1) ∧ realVector z.2.1∈closure (RegularFlat W A)
  have u (j:Fin n):Expr true (extra U n) (fun z=>z.2.1 j):=.var (.inr ⟨.inl j,rfl⟩)
  have test:Pred (extra U n) P:=by
    refine (variety_form hx u).conj (Form.conj ?_ (at_tuple (closed_regular_def f A) (fun i=>(u i).re)))
    simp_rw [funext_iff]
    exact Form.all _ fun i=>Form.eq (Expr.sum Finset.univ _ fun j=>(Expr.const _).mul (u j)) ((Expr.const Complex.I).mul (wc (hv i) n))
  exact (Form.ex test).congr fun a=> ⟨fun ⟨p,h⟩=>⟨p.1,h⟩,fun ⟨x,h⟩=>⟨(x,0),h⟩⟩

theorem finite_wall_slopes (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀ x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (A:Rows 2 n) (hi:Indep A) (dom:Dominant X (addMap A))
    (a:ℝ) (ha:a≠0):{t:ℝ|![a,t]∈physicalContact W X A}.Finite:=by
  let P:=fun (_:Space 0) (t:ℝ)=>![a,t]∈physicalContact W X A
  have form:Binary P:=by
    intro α U x t _ ht
    apply physical_form hx (actual_trop_fan wc wi) A
    intro i;fin_cases i
    · exact lit a
    exact ht
  apply fiber_finite Path.native_unary form (0:Space 0)
  by_contra hn
  obtain ⟨b,c,lt,sub⟩:=isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr hn)
  exact no ((ordinary_iff_slope_interval hx dim conic).mpr ⟨A,hi,dom,a,ha,b,c,lt,fun t h=>show t∈{t|P 0 t} from interior_subset (sub h)⟩)
end EAC.ResultI.StrictCone.Ordinary16
end
