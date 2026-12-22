module
public import WeightedFramedDiscs16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:ℂ × ℂ → ℂ}{b c:ℂ}
def DiscAtlas.φ (A:DiscAtlas F b c)(i:Fin A.size)(t:ℂ):ℂ × ℂ:=parametrization (A.f i) b (A.e i) t
theorem DiscAtlas.analytic_φ (A:DiscAtlas F b c)(i:Fin A.size):AnalyticOnNhd ℂ (A.φ i) (rootDisc A.h (A.e i)):=
  fun z hz=>(analyticAt_const.add (analyticAt_id.pow _)).prod (A.analytic i z hz)
theorem inner_power (h:ℝ){m:ℕ}(mp:0<m):(Real.exp (h/(m:ℝ)))^m=Real.exp h:=by
  rw [←Real.exp_nat_mul];congr 1;field_simp
theorem inner_mem {h:ℝ}{m:ℕ}(mp:0<m)(z:ℂ):z∈rootDisc h m ↔ ‖z^m‖<Real.exp h:=by
  rw [rootDisc,mem_ball,dist_zero_right,norm_pow,←inner_power h mp]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le mp.ne').symm
/-- At a punctured normalized point, every raw zero nearby comes from the
same branch and lies in an arbitrarily prescribed parameter neighborhood.
All other finite sheets are excluded using compactness on a smaller collar. -/
theorem DiscAtlas.local_inverse (A:DiscAtlas F b c)(i:Fin A.size){t:ℂ}
    (t0:t∈rootDisc A.h (A.e i) \ {0}){N:Set ℂ}(no:IsOpen N)(nt:t∈N):
    ∀ᶠp in 𝓝 (A.φ i t),p.2∈closedBall c A.R→ F p=0→∃u∈N,A.φ i u=p:=by
  let q:=A.φ i t
  have small:‖t^(A.e i)‖<Real.exp A.h:=(inner_mem (A.epos i) t).mp t0.1
  obtain ⟨θ,lower,upper⟩:=exists_between small
  have θp:0<θ:=(norm_nonneg _).trans_lt lower
  let γ:=Real.log θ
  have gl:γ<A.h:=(Real.exp_lt_exp).mp ((Real.exp_log θp).trans_lt upper)
  let K:=fun j:Fin A.size=>closedBall (0:ℂ) (Real.exp (γ/(A.e j:ℝ)))
  have smallK(j):K j ⊆ rootDisc A.h (A.e j):=by
    apply closedBall_subset_ball
    exact Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right (show (0:ℝ)<A.e j by exact_mod_cast A.epos j)).mpr gl)
  let G:=fun j:Fin A.size=>if j=i then N else ∅
  let bad:=⋃j:Fin A.size,A.φ j '' (K j \ G j)
  have closed:IsClosed bad:=by
    apply IsCompact.isClosed;apply isCompact_iUnion;intro j
    apply IsCompact.image_of_continuousOn
    · exact (isCompact_closedBall _ _).diff (by dsimp [G];split <;> simp_all)
    · exact (A.analytic_φ j).continuousOn.mono (sdiff_subset.trans (smallK j))
  have outside:q∉bad:=by
    rintro eq;obtain ⟨j,u,⟨hu,ng⟩,hit⟩:=mem_iUnion.mp eq
    have un:u≠0:=by
      intro v;subst u
      have e:=congrArg Prod.fst hit
      change b+(0:ℂ)^(A.e j)=b+t^(A.e i) at e
      rw [zero_pow (A.epos j).ne',add_zero] at e
      exact pow_ne_zero (A.e i) (show t≠0 from t0.2) (by linear_combination -e)
    obtain ⟨e,f⟩:=A.distinct j i u t ⟨smallK j hu,un⟩ t0 hit
    subst j;subst u;simpa [G,nt] using ng
  have inside:q.1∈punctDisc b θ:=by
    change b+t^(A.e i)∈ball b θ \ {b}
    refine ⟨?_,?_⟩
    · simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left] using lower
    · exact fun e=>pow_ne_zero (A.e i) (show t≠0 from t0.2) (by change b+t^(A.e i)=b at e;linear_combination e)
  filter_upwards [closed.isOpen_compl.mem_nhds outside,((punctDisc_open b θ).preimage continuous_fst).mem_nhds inside] with p nb pin
  intro hR zp
  have pn:p.1∈punctDisc b (Real.exp A.h):=⟨ball_subset_ball upper.le pin.1,pin.2⟩
  obtain ⟨j,u,hu,eq⟩:=A.total p.1 pn p.2 hR zp
  have hK:u∈K j:=by
    have v:=pin.1
    change dist p.1 b<θ at v
    change A.φ j u=p at eq
    rw [←eq] at v;change dist (b+u^(A.e j)) b<θ at v
    rw [dist_eq_norm,add_sub_cancel_left,norm_pow] at v
    change dist u 0≤_;rw [dist_zero_right]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (A.epos j).ne').mp
    rw [inner_power γ (A.epos j),Real.exp_log θp];exact v.le
  have ug:u∈G j:=by by_contra notin;exact nb (mem_iUnion.mpr ⟨j,u,⟨hK,notin⟩,eq⟩)
  by_cases ji:j=i
  · subst j;exact ⟨u,by simpa [G] using ug,eq⟩
  · simp [G,ji] at ug
end EAC.ResultI.Weighted15.Divisor16
end
