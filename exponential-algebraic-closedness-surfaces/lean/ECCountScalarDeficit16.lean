module
public import WeightedPhysicalChargeScale16
@[expose] public section
noncomputable section
open Filter Set Topology Metric Real MeromorphicOn
open scoped Classical NNReal
namespace EACJensen16
open EAC.ResultI.Weighted15.Wronskian16
theorem scalar_charge (J:ℕ):
    ∃a>1,∃q>0,∀ᶠD:ℝ in atTop,∀(f:ℂ→ℂ)(r:ℝ≥0),
      exp (-D)≤(r:ℝ)→AnalyticOnNhd ℂ f (closedBall 0 r)→‖f 0‖≤exp (-q*D)→
      (∀z∈sphere (0:ℂ) r,‖f z‖≤exp D)→
      (∃i:Fin (J+1),exp (-D)≤‖iteratedDeriv i.val f 0/(i.val.factorial:ℂ)‖)→
      ∃e∈Icc a (a+1),(1:ℤ)≤∑ᶠz,divisor f (closedBall 0 (exp (-e*D))) z:=by
  obtain ⟨a,ap,q,qp,bound⟩:=wide_charge 0 J 1 zero_le_one
  refine ⟨a,ap,q,qp,?_⟩
  filter_upwards [bound,eventually_ge_atTop (0:ℝ)] with D bd dp
  intro f r rad an sm cap hi
  let cols(_:Fin 1):=f
  have eq:(fun x:ℂ=>(1:ℂ)*actual cols x)=f:=by
    funext x;rw [one_mul,actual];apply (Matrix.det_fin_one _).trans;change iteratedDeriv 0 f x=f x;simp
  have out:=bd cols (fun _=>1) r rad (fun _=>an) (fun _ _=>analyticAt_const) (fun _=>sm)
    (fun _ _ _ j=>j.elim0) (fun x _=>by simpa only [norm_one,one_mul] using (one_le_exp dp))
    (fun x hx=>by simpa only [congrFun eq x,one_mul] using cap x hx) (by simpa only [eq,neg_one_mul] using hi)
  rw [eq] at out;exact_mod_cast out
theorem charge_root {c:ℂ}{r:ℝ}{f:ℂ→ℂ}(an:AnalyticOnNhd ℂ f (closedBall c r))
    (n:(1:ℤ)≤∑ᶠz,divisor f (closedBall c r) z):
    ∃z∈closedBall c r,f z=0 ∧ analyticOrderAt f z≠⊤:=by
  by_contra no
  have zro:∀z,divisor f (closedBall c r) z=0:=by
    intro z
    by_cases hz:z∈closedBall c r
    · rw [an.divisor_apply hz]
      by_cases fz:f z=0
      · have top:analyticOrderAt f z=⊤:=by by_contra nt;exact no ⟨z,hz,fz,nt⟩
        simp [top]
      · simp [(an z hz).analyticOrderAt_eq_zero.mpr fz]
    · exact (divisor f _).apply_eq_zero_of_notMem hz
  simp only [zro,finsum_zero] at n;omega
end EACJensen16
end
