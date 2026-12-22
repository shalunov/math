module
public import OrdinaryVisibleSyntax16
public import StrictSelectedLift15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone StrictCone.Freeze15
variable {n d k:ℕ}{α:Type}{U:Set (α→ℂ)}
theorem scaled_syntax {G:Set (Space k)}(gd:Local.Def G){x:α→Space k}{l:α→ℝ}(lt:T true U l)(xt:V true U x):
    Form true U (fun t=>x t∈Tropical.scale (l t) G):=by
  have h:Form true U (fun t=>∃v:Space k,v∈G ∧ ∀i,l t*v i=x t i):=by
    apply Uniform.exV (fun t v=>v∈G ∧ ∀i,l t*v i=x t i)
    exact (Local.at_tuple gd (freshV true U k)).conj (Form.all _ (fun i=>Uniform.eq (ttimes (old lt k) (freshV true U k i)) (old (xt i) k)))
  apply h.congr;intro t
  exact ⟨fun ⟨v,hv,eq⟩=>⟨v,hv,funext eq⟩, fun ⟨v,hv,eq⟩=>⟨v,hv,fun i=>congrFun eq i⟩⟩
theorem Correction.search_visible (D:Correction n d k) {S:Set (Vec (d+1)×Vec n)} (sc:ComplexCode S){G:Set (Space k)}(gdef:Local.Def G):
    ManyCapture14.VectorRel true (fun _:Fin 0→ℝ=>fun R v=>∃y,(D.arg R v,y)∈S ∧D.level R v y ∧ StrictCone.realVector (addMap D.A y)∈Tropical.scale (Real.log R) G):=by
  intro α U x R v _ ht hv
  apply complex_ex
  let y (a:α×Point n):=a.2.1
  have yf (i):Expr true (extra U n) (fun a=>y a i):=.var (.inr ⟨.inl i,rfl⟩)
  have rf:=old ht n
  have vf:=fun i=>old (hv i) n
  exact (code_plug sc (path_form D.M D.C D.b rf vf) yf).conj ((D.level_form rf vf yf).conj (scaled_syntax gdef (tlog rf) (fun j=>(add_terms D.A yf j).re)))
theorem Correction.select_visible (D:Correction n d k) {f:Vec (d+1)→Vec n} (fc:CodedPuncturedAt f (Freeze15.center D.b))
    {G:Set (Space k)}(gdef:Local.Def G)
    (feas:∀ᶠ R:ℝ in atTop,∃v,inBox v ∧ D.level R v (f (D.arg R v)) ∧ StrictCone.realVector (addMap D.A (f (D.arg R v)))∈Tropical.scale (Real.log R) G):
    ∃g:ℝ→Space d,unaryCurve g ∧
    (∀ᶠ R in atTop,inBox (g R) ∧D.level R (g R) (f (D.arg R (g R))) ∧ StrictCone.realVector (addMap D.A (f (D.arg R (g R))))∈Tropical.scale (Real.log R) G) ∧
    Tendsto (fun R=>D.arg R (g R)) atTop (𝓝 (Freeze15.center D.b)):=by
  obtain ⟨S,sc,unique⟩:=coded_args D.M D.positive D.C D.b fc
  obtain ⟨g₀,cg,sel⟩:=ManyCapture14.sample_vector (of_unary Count.HP.Path.native_unary) d (R:=fun _:Fin 0→ℝ=>fun R v=>∃y,(D.arg R v,y)∈S ∧D.level R v y ∧ StrictCone.realVector (addMap D.A y)∈Tropical.scale (Real.log R) G) (D.search_visible sc gdef)
  have coords:unaryCurve (g₀ 0):=by
    intro j α U x t y _ ht hy
    exact cg j (x:=fun _=>0) (fun i=>Fin.elim0 i) ht hy
  have good:∀ᶠ R:ℝ in atTop,inBox (g₀ 0 R) ∧ D.level R (g₀ 0 R) (f (D.arg R (g₀ 0 R))) ∧ StrictCone.realVector (addMap D.A (f (D.arg R (g₀ 0 R))))∈Tropical.scale (Real.log R) G:=by
    filter_upwards [unique,feas] with R eq any
    obtain ⟨v,bv,p⟩:=any
    obtain ⟨b,w,iw,pw⟩:=sel 0 R ⟨v,bv,_,(eq v bv _).2 rfl,p⟩
    exact ⟨b,(eq _ b w).1 iw ▸ pw⟩
  refine ⟨g₀ 0,coords,good,?_⟩
  intro E hE
  change ∀ᶠ t:ℝ in atTop, D.arg t (g₀ 0 t)∈E
  filter_upwards [all_args_near D.M D.positive D.C D.b hE,good] with R all ok
  exact all _ ok.1
end EAC.ResultI.Phase15
end
