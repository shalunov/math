module
public import OrdinaryCountTomography16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16
variable {d n:ℕ} {P:Fin d→BP n} {S:Set (Vec n)}
def FibreData (h:Weighted15.RootChart S P) (v:Vec d) (Y:Fin h.m.natDegree→Vec n):Prop:=
  Function.Injective Y ∧ range Y=S∩(fun x i=>MvPolynomial.eval x (P i)) ⁻¹' {v} ∧
    ∀a:Fin n→ℕ,∃lead:ℂ,lead≠0 ∧ spec (observant h a) v=C lead*bankPoly (fun i=>observed a (Y i))

theorem active_coefficient (h:Weighted15.RootChart S P) (a:Fin n→ℕ):(observant h a).coeff h.m.natDegree≠0:=by
  obtain ⟨v,vnz⟩:∃v,MvPolynomial.eval v h.D≠0:=by by_contra! bad;exact h.nz (MvPolynomial.funext (fun x=>(bad x).trans (map_zero _).symm))
  obtain ⟨Y,_,_,cert⟩:=observed_fibre h v vnz
  obtain ⟨c,cn,eq⟩:=cert a
  have cmp:=congrArg (fun f:ℂ[X]=>f.coeff h.m.natDegree) eq
  simp only [spec,coeff_map,coeff_C_mul,bank_full,mul_one] at cmp
  intro zero;rw [zero,map_zero] at cmp;exact cn cmp.symm

theorem observed_chi (a:Fin n→ℕ) (y:Vec n):observed a y=chi (fun j=>(a j:ℤ)) y:=by simp [observed,chi]

/-- Fixed, phase-independent readout at the parameter w; all inputs are
actual polynomial coefficients. -/
def profile (h:Weighted15.RootChart S P) (a:Fin n→ℕ) (w:WeightCone d) (s:ℝ):ℝ:=
  let P:=observant h a
  let nz:=active_coefficient h a
  newtonHeight P (by intro z;apply nz;change P.coeff _=0;rw [z,Polynomial.coeff_zero]) w s-maxRate (P.coeff h.m.natDegree) w nz

theorem matching_profile {I:Type*} {l:Filter I} [l.NeBot] (h:Weighted15.RootChart S P)
    (v:I→Vec d) (tor:∀t,Torus (v t)) (b:I→ℝ) (bp:∀t,0<b t) (small:Tendsto b l (𝓝 0))
    (w:WeightCone d) (gen:w∈genericRates d) (base:Tendsto (fun t=>b t • logvec (v t)) l (𝓝 w))
    (Y:I→Fin h.m.natDegree→Vec n) (trueY:∀t,FibreData h (v t) (Y t)) (live:∀t j,Torus (Y t j))
    (U:Fin h.m.natDegree→WeightCone n) (lim:∀j,Tendsto (fun t=>b t • logvec (Y t j)) l (𝓝 (U j)))
    (a:Fin n→ℕ):hinge (probe a ∘ U)=profile h a w:=by
  choose c cn factor using fun t=>(trueY t).2.2 a
  let A:Row n:=fun i=>(a i:ℤ)
  have nz (t:I) (j):observed a (Y t j)≠0:=by rw [observed_chi];exact mon_torus (fun _:Fin 1=>A) (live t j) 0
  have cont:Continuous (fun z=>wt A z):=by unfold wt;fun_prop
  have rates (j):Tendsto (fun t=>b t*Real.log ‖observed a (Y t j)‖) l (𝓝 ((probe a ∘ U) j)):=by
    have tt:=cont.continuousAt.tendsto.comp (lim j)
    simpa only [Function.comp_def,observed_chi,probe,A,log_chi _ _ (live _ _),wt_smul] using tt
  exact normalized_hinge v tor b bp small w gen base _ _ (active_coefficient h a) _ nz c (Eventually.of_forall factor) _ rates

theorem profile_uniqueness (h:Weighted15.RootChart S P) (w:WeightCone d)
    (u v:Fin h.m.natDegree→WeightCone n) (hu:∀a,hinge (probe a ∘ u)=profile h a w)
    (hv:∀a,hinge (probe a ∘ v)=profile h a w) (z:WeightCone n):
    (Finset.univ.filter (fun i=>u i=z)).card=(Finset.univ.filter (fun i=>v i=z)).card:=
  vector_counts u v (fun a=>(hu a).trans (hv a).symm) z
end EAC.ResultI.StrictCone.Newton16
end
