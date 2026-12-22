module
public import StrictFastLeviPositive16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan StrictCone StrictCone.Freeze15 Block16
variable {n:ℕ}{V:Set (Point n)}{J:Type*}[Fintype J][Nonempty J]
def principalHeight (w:WeightedContact V)(A:J→Row n)(x:Plane):ℝ:=Finset.univ.sup' Finset.univ_nonempty fun i=>(lin (A i) (sheet w (pairVec x))).re
theorem soft_distance (w:WeightedContact V)(A:J→Row n){ε:ℝ}(ep:0<ε)(x:Plane):
    |localHeight w A ε (pairVec x)-principalHeight w A x|≤ε*Real.log (Fintype.card J):=by
  obtain ⟨i,_,e⟩:=Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (fun i=>(lin (A i) (sheet w (pairVec x))).re)
  have bound:=potential_bounds (imaginary (rotRows A)) ep (sheet w (pairVec x)) i (fun j=>by simp only [rot_read];rw [←e];exact Finset.le_sup' (fun i=>(lin (A i) (sheet w (pairVec x))).re) (Finset.mem_univ j))
  simp only [rot_read] at bound
  change |potential (imaginary (rotRows A)) ε (sheet w (pairVec x))-principalHeight w A x|≤_
  rw [principalHeight,e,abs_of_nonneg (sub_nonneg.mpr bound.1)]
  linarith [bound.2]
theorem pair_dist_eq (x y:Plane):dist (pairVec x) (pairVec y)=dist x y:=by
  apply le_antisymm (pairVec_dist ..);rw [Prod.dist_eq];exact max_le (dist_le_pi_dist (pairVec x) (pairVec y) (0:Fin 2)) (dist_le_pi_dist (pairVec x) (pairVec y) (1:Fin 2))
theorem pair_sm:ContDiff ℝ ∞ pairVec:=by apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_fst;exact contDiff_snd
theorem smooth_actual_gain (w:WeightedContact V){v:Fin 2→ℝ}(vb:v∈w.box){r:ℝ}(rp:0<r)
    (ib:closedBall (imagCenter v) (8*r)⊆w.O)(c:ℂ):
    letI:Nonempty (Fin w.P.m):=⟨w.i⟩;letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
    let C:=planeCenter v;let K:=closedBall C (r/2);let W:=closedBall C (2*r)
    ∃χ:Plane→ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧(∀x,0≤χ x)∧(∀x,χ x≤1)∧tsupport χ⊆K ∧
    ∃p q:ℝ→Plane→ℝ,(∀ε,ContDiff ℝ ∞ (p ε)∧ContDiff ℝ ∞ (q ε)) ∧
    (∀ε>0,∀x∈W,|p ε x-principalHeight w w.P.row x|≤ε*Real.log (Fintype.card (Fin w.P.m)) ∧
      |q ε x-principalHeight w w.Q.row x|≤ε*Real.log (Fintype.card (Fin w.Q.m)) ∧∀u,0≤curveLevi (p ε) x u) ∧
    ∃a>0,∀ᶠε:ℝ in 𝓝[>]0,a≤∫x:Plane, q ε x*∑j:Fin 4,coeff c χ x j*curveLevi (p ε) x (-(steps c j),1):=by
  classical
  letI:Nonempty (Fin w.P.m):=⟨w.i⟩;letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
  intro C K W
  let χ₀:ContDiffBump (imagCenter v):=⟨r/4,r/2,by positivity,by linarith⟩
  let χ:Plane→ℝ:=χ₀∘pairVec
  have cs:ContDiff ℝ ∞ χ:=χ₀.contDiff.comp pair_sm
  have sk:tsupport χ⊆K:=by
    apply closure_minimal _ isClosed_closedBall;intro x nx;by_contra no
    have hdist:dist (pairVec x) (imagCenter v)=dist x C:=by rw [←pairVec_center v,pair_dist_eq]
    have outside:pairVec x∉tsupport (χ₀:Vec 2→ℝ):=by rw [χ₀.tsupport_eq];change ¬dist (pairVec x) (imagCenter v)≤r/2;rw [hdist];exact no
    exact nx (show χ₀ (pairVec x)=0 from image_eq_zero_of_notMem_tsupport outside)
  have cc:HasCompactSupport χ:=(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sk
  refine ⟨χ,cs,cc,fun _=>χ₀.nonneg,fun _=>χ₀.le_one,sk,?_⟩
  have inc:closedBall (imagCenter v) (2*(4*r))⊆w.O:=by convert ib using 2 <;>ring
  have supp:tsupport (χ₀:Vec 2→ℝ)⊆ball (imagCenter v) (4*r):=by rw [χ₀.tsupport_eq];apply closedBall_subset_ball;dsimp [χ₀];linarith
  have plat:∀ᶠx in 𝓝 (imagCenter v),1≤χ₀ x:=χ₀.eventuallyEq_one.mono fun _ h=>h.ge
  obtain ⟨b,bo,sm⟩:=extend_height w (imagCenter v) (show 0<4*r from by positivity) inc
  obtain ⟨l,lo,a,ap,lower⟩:=Flat16.gain w vb (4*r) (by positivity) inc χ₀ χ₀.contDiff χ₀.hasCompactSupport (fun _=>χ₀.nonneg) supp plat
  let P:=fun ε x=>b x*localHeight w w.P.row ε x;let Q:=fun ε x=>b x*localHeight w w.Q.row ε x
  let p:=fun ε=>(P ε)∘pairVec;let q:=fun ε=>(Q ε)∘pairVec
  refine ⟨p,q,fun ε=>⟨(sm _ ε).comp pair_sm,(sm _ ε).comp pair_sm⟩,?_,a,ap,?_⟩
  · intro ε ep x hx
    have m:pairVec x∈ball (imagCenter v) (4*r):=by rw [←pairVec_center v,mem_ball,pair_dist_eq];exact lt_of_le_of_lt (show dist x C≤2*r from hx) (by linarith)
    have inner:pairVec x∈w.O:=inc (ball_subset_closedBall (ball_subset_ball (by linarith) m))
    exact ⟨by simpa only [p,P,Function.comp_apply,(bo _ m).self_of_nhds,Pi.one_apply,one_mul] using soft_distance w w.P.row ep x,
      by simpa only [q,Q,Function.comp_apply,(bo _ m).self_of_nhds,Pi.one_apply,one_mul] using soft_distance w w.Q.row ep x,slow_psh w _ ep inner b (bo _ m)⟩
  · filter_upwards [lower] with ε low
    have same(x:Vec 2):((l x*localHeight w w.Q.row ε x:ℝ):ℂ)*Flat16.mix χ₀ (fun u=>l u*localHeight w w.P.row ε u) x=(Q ε x:ℂ)*Flat16.mix χ₀ (P ε) x:=by
      by_cases h:x∈tsupport (χ₀:Vec 2→ℝ)
      · have eq:l=ᶠ[𝓝 x]b:=(lo x (supp h)).trans (bo x (supp h)).symm
        rw [eq.self_of_nhds];apply congrArg ((Q ε x:ℂ)*·);unfold Flat16.mix
        exact mixed_germ (EventuallyEq.rfl) (eq.mul (EventuallyEq.rfl)) _ _
      · rw [Flat16.mix_off _ h,Flat16.mix_off _ h];simp
    simp_rw [show ∀x,((l x*localHeight w w.Q.row ε x:ℝ):ℂ)*Flat16.mix χ₀ (fun u=>l u*localHeight w w.P.row ε u) x=(Q ε x:ℂ)*Flat16.mix χ₀ (P ε) x from fun x=>by simpa using same x] at low
    rw [←pair_change (fun x=>(Q ε x:ℂ)*Flat16.mix χ₀ (P ε) x)] at low
    let F:=fun x:Plane=>q ε x*∑j:Fin 4,coeff c χ x j*curveLevi (p ε) x (-(steps c j),1)
    have eq(x:Plane):(Q ε (pairVec x):ℂ)*Flat16.mix χ₀ (P ε) (pairVec x)=(F x:ℂ):=by
      have f₂:ContDiffAt ℝ 2 (χ₀:Vec 2→ℝ) (pairVec x):=χ₀.contDiffAt
      have g₂:ContDiffAt ℝ 2 (P ε) (pairVec x):=(sm _ ε).contDiffAt.of_le (by decide)
      have f'₂:ContDiffAt ℝ 2 χ x:=cs.contDiffAt.of_le (by decide)
      have g'₂:ContDiffAt ℝ 2 (p ε) x:=((sm _ ε).comp pair_sm).contDiffAt.of_le (by decide)
      rw [←mix_pair x f₂ g₂,mixed_pencils f'₂ g'₂ c]
      exact (Complex.ofReal_mul ..).symm
    simp_rw [eq] at low;rw [integral_complex_ofReal,ofReal_re] at low;exact low
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end


