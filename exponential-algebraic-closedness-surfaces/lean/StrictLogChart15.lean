module
public import StrictGenericIsolation15
public import StrictGenericRankPoint15
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Metric
namespace EAC.ResultI.StrictCone
variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analytic_eval_family {ι:Type} {u:E} {f:E → ι → ℂ} (h : ∀ i,AnalyticAt ℂ (fun z=>f z i) u)
    (P:MvPolynomial ι ℂ) : AnalyticAt ℂ (fun z=>eval (f z) P) u := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const : AnalyticAt ℂ (fun _:E=>c) u)
  | add a b ha hb => simpa only [map_add,Pi.add_def] using ha.add hb
  | mul_X a i ha => simpa only [map_mul,eval_X,Pi.mul_def] using ha.mul (h i)

theorem analytic_signal {u:E} {φ:E→Point n} (h:AnalyticAt ℂ φ u) (t:Torus (φ u).2) (j:Signals n) :
    AnalyticAt ℂ (fun z=>signals (φ z) j) u := by
  have ad (i) := (analyticAt_pi_iff.mp (analyticAt_fst.comp h)) i
  have tor (i) := (analyticAt_pi_iff.mp (analyticAt_snd.comp h)) i
  rcases j with (i|i)|(i|a|a)
  · exact ad i
  · exact tor i
  · exact (tor i).inv (t i)
  · exact Finset.univ.analyticAt_fun_sum (fun i _ => analyticAt_const.mul (ad i))
  · exact Finset.univ.analyticAt_fun_prod (fun i _ => (tor i).zpow (t i))

def sheetLog (w : Point n) (p : Point n) : Vec n := fun j=>Complex.log (p.2 j / w.2 j)

theorem sheetLog_analytic {u:E} {φ:E → Point n} (h : AnalyticAt ℂ φ u) (t:Torus (φ u).2) :
    AnalyticAt ℂ (fun z=>sheetLog (φ u) (φ z)) u := by
  apply AnalyticAt.pi
  intro j
  have tor := (analyticAt_pi_iff.mp (analyticAt_snd.comp h)) j
  apply (tor.div analyticAt_const (t j)).clog
  simp [div_self (t j)]

theorem sheetLog_moved (a b c : Point n) (ta:Torus a.2) (tb:Torus b.2) (tc:Torus c.2)
    (e:b.1=c.1) : Mero.moved b (sheetLog a b) (sheetLog a c)=c := by
  refine Prod.ext e (funext fun j=>?_)
  change b.2 j*Complex.exp (Complex.log (c.2 j/a.2 j)-Complex.log (b.2 j/a.2 j))=c.2 j
  rw [Complex.exp_sub,Complex.exp_log (div_ne_zero (tc j) (ta j)),Complex.exp_log (div_ne_zero (tb j) (ta j))]
  field_simp [ta j,tb j]

theorem rank_eq_iff_injective {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] (L : E →L[ℂ] F) : linearRank L = finrank ℂ E ↔ Function.Injective L := by
  have eq := L.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℂ L.toLinearMap.range = _ ↔ Function.Injective L.toLinearMap
  rw [← LinearMap.ker_eq_bot (f:=L.toLinearMap),← Submodule.finrank_eq_zero]
  omega

end EAC.ResultI.StrictCone
end
