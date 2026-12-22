module
public import StrictFirstDegreeCollar16
public import StrictFirstClearedDivisor16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](v:Fin 2→ℝ)(B:Rows k n)
theorem uniform_clear (sf:Surface V)(wb:w.onBase)(vi:imagCenter v∈w.O)(ord:∀i j,(B*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃δ>0,∀c:ℂ,∀P:LaurentRing (Jfield V) k,∀extra:Ring w,extra≠0→
      ∃h:Ring w,h≠0 ∧∀m:ℕ,∃q:ℕ,∀a:ℝ,0<a→∀ᶠt:ℂ in 𝓝[≠] 0,∀z∈ball (center v) δ,z 0=t→
        exp (-(m:ℝ)*depth t)≤‖atom w c z h 0‖→exp (-(q:ℝ)*depth t)≤‖atom w c z extra 0‖ ∧
        ∀e≥a,divisor (clearedLine w c z B P) (closedBall 0 (exp (-e*lineScale w.a t)))=
          divisor (physicalValue w c z B P) (closedBall 0 (exp (-e*lineScale w.a t))):=by
  classical
  obtain ⟨R,rp,collar⟩:=first_collar w v vi B ord
  obtain ⟨O,on,oo,arc⟩:=physical_line_arc sf w wb v vi
  obtain ⟨l,lp,inside⟩:=Metric.mem_nhds_iff.mp on
  refine ⟨min R l,lt_min rp lp,?_⟩;intro c P extra en
  let pol:=insert extra (P.coeff.support.image (fun i=>(Qread w (P.coeff i)).den))
  obtain ⟨ρ,pp,hol,bd,_⟩:=collar c
  obtain ⟨h,hn,go⟩:=finite_clock_disc w c pp (ball (center v) R) bd (fun z hz nt ts s hs=>(hol z hz nt ts s (ball_subset_ball (by linarith) hs)).1) pol
  refine ⟨h,hn,?_⟩;intro m
  obtain ⟨T,tp,disk⟩:=go m;obtain ⟨q,qq⟩:=exists_nat_ge T
  refine ⟨q,?_⟩;intro a ap
  obtain ⟨ltop,dtop,rate⟩:=time_separation w.pos (T/a)
  filter_upwards [ltop.eventually disk,rate] with t data rate
  intro z hz e ld;have reach:=ball_subset_ball (min_le_left R l) hz
  have nz:z 0≠0:=e ▸ rate.1;have ts:‖z 0‖≤1:=e ▸ rate.2.1
  have center:=arc z (inside (ball_subset_ball (min_le_right R l) hz)) nz c
  have dl:lineLog z=depth t:=by unfold lineLog depth;rw [e]
  obtain ⟨r,rpos,rr,cr,floor⟩:=data z reach nz ts dl center ld
  have pos:0<depth t:=by rw [←dl];linarith [lineLog_ge nz ts]
  have wid:T*depth t≤a*lineScale w.a t:=by
    calc _=((T/a)*depth t)*a:=by field_simp
         _≤lineScale w.a t*a:=mul_le_mul_of_nonneg_right rate.2.2 ap.le
         _= _:=mul_comm ..
  have lq:= (floor 0 (mem_closedBall_self (by linarith)) extra (Finset.mem_insert_self ..)).2 en
  refine ⟨le_trans (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right qq pos.le])) lq,?_⟩
  intro ej aj
  have top:exp (-ej*lineScale w.a t)≤r:=le_trans (exp_le_exp.mpr (by have g:=mul_le_mul_of_nonneg_right aj (show 0≤lineScale w.a t from inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _));linarith)) rr
  have sub:ball (0:ℂ) (2*r)⊆ball 0 (4*ρ):=ball_subset_ball (by linarith)
  apply clear_disc w c z B P (show exp (-ej*lineScale w.a t)<2*r by linarith)
    (fun s hs=>(hol z reach nz ts s (sub hs)).1) (fun s hs=>(hol z reach nz ts s (sub hs)).2)
  intro s hs j hj
  have mem:(Qread w (P.coeff j)).den∈pol:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
  exact norm_ne_zero_iff.mp ((exp_pos _).trans_le ((floor s (ball_subset_closedBall hs) _ mem).2 (Qread w (P.coeff j)).den_ne)).ne'
end EAC.ResultI.Weighted15.Leaf16.First
end

