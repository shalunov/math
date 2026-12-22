module
public import OrdinaryLayerJump16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
def hard {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y U V x:WeightCone n):ℝ:=
   transverse L (D.mass (label D.walls (realRows L.frame x))) l₀ l₁ τ X Y U V x
theorem Catalogue.ae_regular {L:Layout W d}(D:Catalogue L)(m:Model W e):
    ∀ᵐx:WeightCone n,regular D.walls (realRows L.frame x):=by
  have each (j:↥D.walls):∀ᵐx:WeightCone n,j.val (realRows L.frame x)≠0:=by
    let P:=j.val.comp (realRows L.frame)
    have nz:P≠0:=by
      intro zero;apply D.reduced;convert j.2 using 1;symm;apply LinearMap.ext;intro v
      obtain ⟨z,hit⟩:=L.project_onto m v;rw [←hit];exact LinearMap.congr_fun zero z
    exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume P.ker (fun e=>nz (LinearMap.ker_eq_top.mp e)))
  filter_upwards [ae_all_iff.mpr each] with x h
  exact fun f hf=>h ⟨f,hf⟩

theorem mixture_ae {L:Layout W d}(D:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y A B:WeightCone n)
    (ε:ℕ→ℝ)(pos:∀k,0<ε k)(sm:Tendsto ε atTop (𝓝 0)):
    ∀ᵐx:WeightCone n,∀ᶠk in atTop,mixture D l₀ l₁ τ (ε k) X Y A B x=hard D l₀ l₁ τ X Y A B x:=by
  filter_upwards [D.ae_regular m] with x rx
  let v:=realRows L.frame x
  let code:=label D.walls v
  have each (i:↥D.walls)(b:Bool):∀ᶠk in atTop,door b (i.val v/ε k)=(if b=code i then 1 else 0):=
     door_eventual pos (tendsto_const_nhds (x:=i.val v)) sm (rx _ i.2) b
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (each i))] with k all
  let P:=fun i:↥D.walls=>i.val.comp (realRows L.frame)
  have term (s:Code D.walls):weight P (ε k) s x=(if s=code then (1:ℝ) else 0):=by
    by_cases eq:s=code
    · rw [if_pos eq];apply Finset.prod_eq_one;intro i _;simpa [P,v,eq] using all i (s i)
    rw [if_neg eq];obtain ⟨i,ne⟩:∃i,s i≠code i:=by by_contra! h;exact eq (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i);simpa [P,v,ne] using all i (s i)
  unfold mixture;change (∑s:Code D.walls,weight P (ε k) s x*_) = _
  simp_rw [term,ite_mul,one_mul,zero_mul];simp [hard,code,v]

theorem mix_bound {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y A B x:WeightCone n)(ε:ℝ):
    |mixture D l₀ l₁ τ ε X Y A B x| ≤∑s:Code D.walls,|transverse L (D.mass s) l₀ l₁ τ X Y A B x|:=by
  apply (Finset.abs_sum_le_sum_abs _ _).trans;apply Finset.sum_le_sum;intro s hs;rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _);have b:=blend_bound Finset.univ s (fun i:↥D.walls=>i.val (realRows L.frame x)/ε)
  exact (abs_of_nonneg b.1).le.trans b.2

theorem mixture_cont {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(X Y A B:WeightCone n)(ε:ℝ):
    Continuous (mixture D l₀ l₁ τ ε X Y A B):=by
  apply continuous_finsetSum;intro s _
  exact (weight_diff _ _ s).continuous.mul (transverse_diff _ _ _ _ _ sf _ _ _ _).continuous

theorem mixture_test {L:Layout W d}(D:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(X Y A B:WeightCone n)
    (Ψ:WeightCone n→ℝ)(pc:Continuous Ψ)(ks:HasCompactSupport Ψ)(ε:ℕ→ℝ)(pos:∀k,0<ε k)(sm:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun k=>∫x,Ψ x*mixture D l₀ l₁ τ (ε k) X Y A B x) atTop (𝓝 (∫x,Ψ x*hard D l₀ l₁ τ X Y A B x)):=by
  let G:=fun x:WeightCone n=>|Ψ x| *(∑s:Code D.walls,|transverse L (D.mass s) l₀ l₁ τ X Y A B x|)
  have cont:Continuous G:=pc.abs.mul (continuous_finsetSum _ (fun s _=>(transverse_diff L _ _ _ τ sf _ _ _ _).continuous.abs))
  have ig:Integrable G:=cont.integrable_of_hasCompactSupport ks.abs.mul_right
  apply tendsto_integral_of_dominated_convergence G (fun k=>(pc.mul (mixture_cont _ _ _ τ sf _ _ _ _ _)).aestronglyMeasurable) ig
  · exact fun k=>ae_of_all _ fun x=>by rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul];exact mul_le_mul_of_nonneg_left (mix_bound ..) (abs_nonneg _)
  filter_upwards [mixture_ae D m l₀ l₁ τ X Y A B ε pos sm] with x eq
  exact tendsto_const_nhds.congr' (eq.mono fun k h=>by simp only [Pi.mul_apply,h])
end EAC.ResultI.StrictCone.Newton16
end
