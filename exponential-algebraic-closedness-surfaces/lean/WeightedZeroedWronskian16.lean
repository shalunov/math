module
public import WeightedWronskianFactor16
public import StrictArcFields15
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
open StrictCone.Mero
variable {N:ℕ}
def actual (z:Fin N→ℂ→ℂ)(x:ℂ):ℂ:=det (fun i (j:Fin N)=>iteratedDeriv j.val (z i) x)
theorem derivatives {f:ℂ→ℂ}{x:ℂ}(hf:AnalyticAt ℂ f x)(n:ℕ):AnalyticAt ℂ (iteratedDeriv n f) x:=by
  induction n with
  | zero=>simpa using hf
  | succ n ih=>rw [iteratedDeriv_succ];exact ih.deriv
theorem actual_analytic {x:ℂ}(z:Fin N→ℂ→ℂ)(hz:∀i,AnalyticAt ℂ (z i) x):AnalyticAt ℂ (actual z) x:=by
  have expn:actual z=fun w=>∑σ:Equiv.Perm (Fin N),((Equiv.Perm.sign σ:ℤ):ℂ)*∏j:Fin N,iteratedDeriv j.val (z (σ j)) w:=funext fun w=>Matrix.det_apply' _
  rw [expn];apply Finset.analyticAt_fun_sum;intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun j _=>derivatives (hz _) _
theorem actual_germ (z:Fin N→ℂ→ℂ)(hz:∀i,AnalyticAt ℂ (z i) 0):
    StrictCone.Mero.raw (actual z)=(ordinaryWronskian D (fun i=>germ (z i) (hz i).meromorphicAt)).det.val:=by
  let T:Matrix (Fin N) (Fin N) (ℂ→ℂ):=fun i j=>iteratedDeriv j.val (z i)
  have ev:actual z=det T:=by
    funext x;exact (RingHom.map_det (Pi.evalRingHom (fun _:ℂ=>ℂ) x) T).symm
  let e:=Germ.coeRingHom (R:=ℂ) (𝓝[≠] (0:ℂ))
  have jet (i)(n:ℕ):(D^[n] (germ (z i) (hz i).meromorphicAt)).val=StrictCone.Mero.raw (iteratedDeriv n (z i)):=by
    induction n with
    | zero=>simp [germ]
    | succ n ih=>rw [Function.iterate_succ_apply',iteratedDeriv_succ];exact congrArg draw ih
  rw [ev,show StrictCone.Mero.raw (det T)=_ from RingHom.map_det e T]
  have eq:=RingHom.map_det ringAt.subtype (ordinaryWronskian D (fun i=>germ (z i) (hz i).meromorphicAt))
  change _=ringAt.subtype _;rw [eq];congr 1;ext i j;exact (jet i j.val).symm

theorem actual_factor {g:ℂ→ℂ}(z:Fin N→ℂ→ℂ)(hg:AnalyticAt ℂ g 0)(hz:∀i,AnalyticAt ℂ (z i) 0):
    actual (fun i x=>g x*z i x)=ᶠ[𝓝 (0:ℂ)] fun x=>g x^N*actual z x:=by
  let y:=fun i x=>g x*z i x
  have hy(i):AnalyticAt ℂ (y i) 0:=hg.mul (hz i)
  apply ((actual_analytic y hy).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (((hg.pow _).mul (actual_analytic z hz)).continuousAt)).mp
  apply eq_germ.mp;rw [actual_germ y hy]
  have eq:(fun i=>germ (y i) (hy i).meromorphicAt)=(fun i=>germ g hg.meromorphicAt*germ (z i) (hz i).meromorphicAt):=rfl
  rw [eq,wronskian_factor]
  change (StrictCone.Mero.raw g)^N*(ordinaryWronskian D _).det.val=_
  rw [←actual_germ z hz]
  rfl

theorem common_zero_order (z:Fin N→ℂ→ℂ)(hz:∀i,AnalyticAt ℂ (z i) 0)(zero:∀i,z i 0=0):
    (N:ℕ∞)≤analyticOrderAt (actual z) 0:=by
  obtain ⟨g,hg,rep⟩:∃g:Fin N→ℂ→ℂ,(∀i,AnalyticAt ℂ (g i) 0)∧∀i,z i=ᶠ[𝓝 0] fun x=>x*g i x:=by
    have fct (i:Fin N):∃u,AnalyticAt ℂ u 0 ∧ z i=ᶠ[𝓝 0] fun x=>x*u x:=by
      have pos:(1:ℕ∞)≤analyticOrderAt (z i) 0:=Order.one_le_iff_ne_zero.mpr ((hz i).analyticOrderAt_ne_zero.mpr (zero i))
      obtain ⟨u,hu,t⟩:=(natCast_le_analyticOrderAt (hz i) (n:=1)).mp pos
      exact ⟨u,hu,by simpa only [Filter.EventuallyEq,sub_zero,pow_one,smul_eq_mul] using t⟩
    choose g hg rep using fct;exact ⟨g,hg,rep⟩
  have reps (i j:Fin N):iteratedDeriv j.val (z i)=ᶠ[𝓝 0] iteratedDeriv j.val (fun x=>x*g i x):=(rep i).eventuallyEq_nhds.mono (fun _ hx=>hx.iteratedDeriv_eq j.val)
  have both:∀ᶠ x in 𝓝 (0:ℂ),∀i j:Fin N,iteratedDeriv j.val (z i) x=iteratedDeriv j.val (fun x=>x*g i x) x:=
    eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>reps i j))
  apply (natCast_le_analyticOrderAt (actual_analytic z hz)).mpr
  refine ⟨actual g,actual_analytic g hg,?_⟩
  filter_upwards [both,actual_factor (g:=id) g analyticAt_id hg] with x h comp
  simpa only [sub_zero,smul_eq_mul,id_eq] using (show actual z x=actual (fun i x=>x*g i x) x from congrArg Matrix.det (funext (fun i=>funext (h i)))).trans comp
end EAC.ResultI.Weighted15.Wronskian16
end
