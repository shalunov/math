module
public import StrictFirstClockCollar16
public import StrictUniformRows16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows Block16
variable {n k:ℕ}{V:Set (Point n)}
def lineLog (z:Vec 3):ℝ:=1+Real.log ‖z 0‖⁻¹
theorem lineLog_ge {z:Vec 3}(nz:z 0≠0)(small:‖z 0‖≤1):1≤lineLog z:=by
  dsimp [lineLog];have l:=Real.log_nonneg ((one_le_inv₀ (norm_pos_iff.mpr nz)).mpr small);linarith
theorem pole_to_log {m:ℕ}{C:ℝ}(cp:0<C):∃M>0,∀z:Vec 3,z 0≠0→‖z 0‖≤1→C/‖z 0‖^m ≤exp (M*lineLog z):=by
  let M:=|log C|+m+1
  refine ⟨M,by dsimp [M];positivity,?_⟩;intro z nz small
  have lp:=lineLog_ge nz small
  have one:0≤log ‖z 0‖⁻¹:=by dsimp [lineLog] at lp;linarith
  have ee:C/‖z 0‖^m=exp (log C + (m:ℝ)*log ‖z 0‖⁻¹):=by
    rw [exp_add,exp_nat_mul,exp_log cp,exp_log (inv_pos.mpr (norm_pos_iff.mpr nz)),div_eq_mul_inv,inv_pow]
  rw [ee];apply exp_le_exp.mpr
  have a:log C≤|log C|:=le_abs_self _
  have b:0≤|log C| * log ‖z 0‖⁻¹:=mul_nonneg (abs_nonneg _) one
  dsimp [M,lineLog];nlinarith
theorem phase_row (w:WeightedContact V)(c:ℂ)(z:Vec 3)(B:Rows k n)(r:Row k)(s:ℂ):
    phase w c z B r s=lin r (addMap B (jointPhysical w (line c z s))):=by
  let A:Rows 1 k:=fun _=>r
  exact congrFun (add_comp A B (jointPhysical w (line c z s))) 0
def PriorCollar (w:WeightedContact V)(v:Fin 2→ℝ)(B:Rows k n)(δ:ℝ)(c:ℂ):Prop:=
  ∃ρ>0,∀z∈ball (center v) δ,z 0≠0→‖z 0‖≤1→
     (∀s∈ball (0:ℂ) (4*ρ),(∀h,AnalyticAt ℂ (atom w c z h) s) ∧(∀r,AnalyticAt ℂ (phase w c z B r) s))
-- The outer aperture is fixed before slopes, degrees or polynomial marks.
theorem first_collar (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(B:Rows k n)
    (ord:∀i j,(B*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃δ>0,∀c:ℂ,∃ρ>0, (∀z∈ball (center v) δ,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) (4*ρ),
        (∀p,AnalyticAt ℂ (atom w c z p) s)∧(∀r,AnalyticAt ℂ (phase w c z B r) s)) ∧
      (∀p:Ring w,∃K>0,∀z∈ball (center v) δ,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) ρ,
        ‖atom w c z p s‖≤exp (K*lineLog z) ∧‖fderiv ℂ (atom w c z p) s‖≤exp (K*lineLog z)) ∧
      ∀r:Row k,∃S>0,∀z∈ball (center v) δ,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) (4*ρ),
        ‖phase w c z B r s‖≤S*(‖z 0‖^w.a)⁻¹:=by
  obtain ⟨O,on,oo,U,up,an,poles⟩:=fixed_ring_neighborhood w v vi
  obtain ⟨δ,dp,go⟩:=line_collar on
  obtain ⟨K,kp,sz⟩:=EACJensen16.Raw16.size_on_box w B w.a ord U up
  refine ⟨δ,dp,?_⟩;intro c;obtain ⟨ρ,rp,rad⟩:=go c
  have hol(z:Vec 3)(hz:z∈ball (center v) δ)(nz:z 0≠0)(s)(hs:s∈ball (0:ℂ) (4*ρ)):
      (∀p,AnalyticAt ℂ (atom w c z p) s)∧(∀r,AnalyticAt ℂ (phase w c z B r) s):=by
    have h:=(an _ (rad _ hz _ hs)).1;exact ⟨atom_analytic w c z s nz h,phase_analytic w c z s nz h B⟩
  refine ⟨ρ,rp,fun z hz nz _ s hs=>hol z hz nz s hs,?_,?_⟩
  · intro p;obtain ⟨m,C,cp,bd⟩:=poles p
    let T:=C*(1+2/ρ)
    obtain ⟨M,mp,cost⟩:=pole_to_log (m:=m) (C:=T) (by dsimp [T];positivity)
    refine ⟨M,mp,?_⟩;intro z hz nz ts s hs
    have pv:0<‖z 0‖^m:=pow_pos (norm_pos_iff.mpr nz) _
    have bound(t)(ht:t∈ball (0:ℂ) (4*ρ)):‖atom w c z p t‖≤C/‖z 0‖^m:=(le_div_iff₀ pv).mpr (by rw [mul_comm];exact bd _ (rad _ hz _ ht) nz ts)
    have a(t)(ht:t∈ball (0:ℂ) (2*ρ)):= (hol z hz nz t (ball_subset_ball (by linarith) ht)).1 p
    have u(t)(ht:t∈ball (0:ℂ) (2*ρ)):=bound t (ball_subset_ball (by linarith) ht)
    have der:=EACJensen16.OldGrowth.bounded_derivative rp a u s hs
    have p₁:C≤T:=by dsimp [T];nlinarith [div_pos (by norm_num : (0:ℝ)<2) rp]
    have p₂:2*C/ρ≤T:=by dsimp [T];rw [mul_add,mul_one];ring_nf;linarith
    refine ⟨(bound s (ball_subset_ball (by linarith) hs)).trans ((div_le_div_of_nonneg_right p₁ pv.le).trans (cost z nz ts)),der.trans ?_⟩
    rw [show 2*(C/‖z 0‖^m)/ρ=(2*C/ρ)/‖z 0‖^m by ring];exact (div_le_div_of_nonneg_right p₂ pv.le).trans (cost z nz ts)
  · intro r;let L:=1+(∑i,‖(r i:ℂ)‖)*K
    have sm:0≤∑i,‖(r i:ℂ)‖:=Finset.sum_nonneg fun _ _=>norm_nonneg _
    refine ⟨L,by dsimp [L];positivity,?_⟩
    intro z hz nz ts s hs
    have b:=sz (unpack (line c z s)) (an _ (rad _ hz _ hs)).2 nz ts
    rw [phase_row];unfold lin
    apply (norm_sum_le ..).trans
    calc _≤∑i,‖(r i:ℂ)‖*(K*(‖z 0‖^w.a)⁻¹):=by
          apply Finset.sum_le_sum;intro i _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (b i) (norm_nonneg _)
         _≤_:=by rw [←Finset.sum_mul];dsimp [L];nlinarith [inv_nonneg.mpr (pow_nonneg (norm_nonneg (z 0)) w.a)]
end EAC.ResultI.Weighted15.Leaf16.First
end

