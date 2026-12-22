module
public import WeightedTrueSquarefree16
public import WeightedSquareImplicit15
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem local_distinct_sheets {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ Metric.closedBall c R))
    (gap:∀b∈U,∀z∈Metric.closedBall c R,z∉Metric.ball c r→F (b,z)≠0){b:ℂ}(hb:b∈U)
    (same:∀ᶠw in 𝓝 b,(bank (fun z=>F (w,z)) c R).card=(bank (fun z=>F (b,z)) c R).card):
    ∃ g:(bank (fun z=>F (b,z)) c R)→ℂ→ℂ,
      (∀i,g i b=i.val) ∧ ∀ᶠw in 𝓝 b,
       (∀i,AnalyticAt ℂ (g i) w) ∧ Function.Injective (fun i=>g i w) ∧
       ∀z,z∈bank (fun z=>F (w,z)) c R ↔ ∃i,g i w=z:=by
  let S:=fun w=>bank (fun z=>F (w,z)) c R
  let m:=(S b).card
  let p:=fun k=>moment F c R (fun z=>z^k)
  have ap(k):AnalyticAt ℂ (p k) b:=analytic_moment op rp lt an gap (fun z _=>analyticAt_id.pow _) b hb
  let d:=fun w z=>(orderAt (fun u=>F (w,u)) c R z:ℂ)
  have nz(w)(z)(hz:z∈S w):d w z≠0:=by dsimp [d];exact_mod_cast (show orderAt (fun u=>F (w,u)) c R z≠0 from (Set.Finite.mem_toFinset _).mp hz)
  have det:(hankel (fun k=>p k b) m).det≠0:=(hankel_finset (S b) (d b) (nz b)).1
  let G:=fun v:ℂ × ℂ=>v.2^m+∑i:Fin m,recovery (fun k=>p k v.1) m i*v.2^i.val
  have ag(z):AnalyticAt ℂ G (b,z):=by
    apply AnalyticAt.fun_add (analyticAt_snd.pow m)
    apply Finset.analyticAt_fun_sum;intro i _
    apply AnalyticAt.fun_mul (f:=fun v:ℂ × ℂ=>recovery (fun k=>p k v.1) m i) (g:=fun v:ℂ × ℂ=>v.2^i.val)
    · exact (analytic_recovery ap m i det).comp (analyticAt_fst (𝕜:=ℂ) (p:=(b,z)))
    · exact analyticAt_snd.pow _
  have read(w)(hw:(S w).card=m)(z):G (w,z)=(squareBank (S w)).eval z:=(square_read (S w) hw (d w) (nz w) z).symm
  have choose(i:S b):∃g:ℂ→ℂ,AnalyticAt ℂ g b ∧ g b=i.val ∧ ∀ᶠw in 𝓝 b,g w∈S w:=by
    have eq:(fun z=>G (b,z))=(fun z=>(squareBank (S b)).eval z):=funext (read b rfl)
    have dv:HasDerivAt (fun z=>G (b,z)) ((squareBank (S b)).derivative.eval i.val) i.val:=by rw [eq];exact Polynomial.hasDerivAt _ _
    have inj:Function.Injective (fderiv ℂ (fun z=>G (b,z)) i):=by
      rw [dv.hasFDerivAt.fderiv];intro x y xy
      change x*_=y*_ at xy;exact mul_right_cancel₀ (square_simple _ i.2) xy
    obtain ⟨g,a,v,ok,_⟩:=analytic_square_implicit (ag i) ((read b rfl i).trans ((square_root _ i).mpr i.2)) inj
    refine ⟨g,a,v,?_⟩
    filter_upwards [ok,same] with w hit sz;exact (square_root _ _).mp ((read w sz _).symm.trans hit)
  choose g aa gg good using choose
  refine ⟨g,gg,?_⟩
  have sep(i j:S b):∀ᶠw in 𝓝 b,g i w=g j w→i=j:=by
    by_cases eq:i=j
    · exact .of_forall (fun _ _=>eq)
    · have no:g i b≠g j b:=by rw [gg,gg];exact Subtype.coe_ne_coe.mpr eq
      exact (((aa i).continuousAt.sub (aa j).continuousAt).eventually_ne (sub_ne_zero.mpr no)).mono (fun _ ne h=>(ne (sub_eq_zero.mpr h)).elim)
  filter_upwards [eventually_all.mpr (fun i=>(aa i).eventually_analyticAt),eventually_all.mpr good,eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>sep i j)),same] with w ha hg sep sw
  refine ⟨ha,sep,fun z=>?_⟩
  have sub:(Finset.univ.image (fun i=>g i w))⊆S w:=by intro v hv;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv;exact hg i
  have eq:=Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ sep,Finset.card_univ,Fintype.card_coe];exact sw.le)
  change z∈S w ↔ _
  rw [←eq];simp [S]
end EAC.ResultI.Weighted15.Divisor16
end
