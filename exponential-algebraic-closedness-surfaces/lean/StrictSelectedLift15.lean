module
public import StrictCorrectedPath15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone StrictCone.Freeze15
variable {n d k m:ℕ} {α:Type} {U:Set (α→ℂ)}
theorem Correction.lift (D:Correction n d k) {f:Vec (d+1)→Vec n} (fc:CodedPuncturedAt f (Freeze15.center D.b))
    (g:ℝ→Space d) (cg:unaryCurve g) (gb:∀ᶠ R in atTop,inBox (g R)) (A:Rows m n):
    ∃F:ℝ→Vec m,(F=ᶠ[atTop]fun R=>addMap A (f (D.arg R (g R)))) ∧unaryCurve (fun R i=>(F R i).im):=by
  obtain ⟨S,sc,unique⟩:=coded_args D.M D.positive D.C D.b fc
  obtain ⟨T₀,hT⟩:=eventually_atTop.mp (unique.and gb)
  let F (R:ℝ):Vec m:=if T₀≤R then addMap A (f (D.arg R (g R))) else 0
  refine ⟨F,(eventually_ge_atTop T₀).mono fun R h=>ite_eq_left h,?_⟩
  intro i α U x R y hx ht hy
  let Z a:Vec (d+1):=D.arg (R a) (g (R a))
  let good (a:α):Prop:=∃v,(Z a,v)∈S ∧(addMap A v i).im=y a
  have hg:Form true U good:=by
    apply Ruled.plug_curve (f:=fun _:Fin 0→ℝ=>g) cg hx ht (fun a v=>∃w,(D.arg (R a) v,w)∈S ∧(addMap A w i).im=y a)
    apply complex_ex
    let v (a:(α×Point d)×Point n):=a.2.1
    have fv (j):Expr true (extra (extra U d) n) (fun a=>v a j):=.var (.inr ⟨.inl j,rfl⟩)
    have harg:=path_form D.M D.C D.b (old (old ht d) n) (fun j=>old (freshV true U d j) n)
    exact (code_plug sc harg fv).conj (Uniform.eq (im_form (add_terms A fv i)) (old (old hy d) n))
  have ge:=tle (c T₀) ht
  exact (either (ge.conj hg) (ge.neg.conj (Uniform.eq (c 0) hy))).congr fun a=>by
    by_cases ok:T₀≤R a
    · have here:=hT (R a) ok
      have correct:good a ↔ (addMap A (f (Z a)) i).im=y a:=by
        constructor
        · rintro ⟨v,vs,eq⟩
          have ev:v=f (Z a):=(here.1 _ here.2 v).1 vs
          rwa [ev] at eq
        · intro h;exact ⟨_,(here.1 _ here.2 _).2 rfl,h⟩
      simp only [F,ite_eq_left ok,ok,true_and,not_true_eq_false,false_and,or_false]
      exact correct
    · simp only [F,ite_eq_right ok,ok,false_and,not_false_eq_true,true_and,false_or,Pi.zero_apply,Complex.zero_im]

theorem Correction.coded_path (D:Correction n d k) {f:Vec (d+1)→Vec n} (fc:CodedPuncturedAt f (Freeze15.center D.b))
    (feas:D.feasible f) (A:Rows m n):
    ∃g:ℝ→Space d,unaryCurve g ∧ (∀ᶠ R in atTop,inBox (g R) ∧D.level R (g R) (f (D.arg R (g R)))) ∧
      Tendsto (fun R=>D.arg R (g R)) atTop (𝓝 (Freeze15.center D.b)) ∧
      ∃F:ℝ→Vec m,(F=ᶠ[atTop]fun R=>addMap A (f (D.arg R (g R)))) ∧ unaryCurve (fun R i=>(F R i).im):=by
  obtain ⟨g,cg,good,lim⟩:=D.select fc feas
  exact ⟨g,cg,good,lim,D.lift fc g cg (good.mono fun R h=>h.1) A⟩
end EAC.ResultI.Phase15
end
