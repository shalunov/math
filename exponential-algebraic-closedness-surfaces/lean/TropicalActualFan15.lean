module
public import TropicalAngular15
public import TropicalBoxCriterion15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n:ℕ} {W:Set (Point n)}

/-- Every actual Laurent-relation tropical weight is an asymptotic
direction of ordinary complex points of W, with correct radial scale and
arbitrarily small error in all coordinates at all large radii. -/
theorem trop_subset_boxLimits (hc:ClosedG W) (hi:Irred W) : Trop W ⊆ BoxLimits W := by
  intro w hw
  apply eventually_nhdsWithin_of_forall
  intro ε ep
  change 0<ε at ep
  by_cases zero:w=0
  · subst w
    obtain ⟨p,pp⟩:=hi.1
    have small (i:Fin n):∀ᶠ t:ℝ in atTop, |logvec p.2 i / t| < ε:=by
      have lim:Tendsto (fun t:ℝ=>logvec p.2 i/t) atTop (𝓝 0):=by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (logvec p.2 i)
      simpa using lim.abs.eventually_lt_const (by simpa using ep)
    filter_upwards [eventually_all.mpr small,eventually_gt_atTop (0:ℝ)] with t near tp
    apply (box_iff hc 0 ε t tp).mpr
    exact ⟨p,pp,fun i=>by simpa using (near i).le⟩
  obtain ⟨h,hpos,k,A,neg,cover⟩:=angular_bank zero ε ep
  apply eventual_ray_of_frequent (boxProfile_semipoly hc)
  apply frequently_atTop.mpr
  intro R
  let M:=max 1 ((max R 0)*wt h w)
  have mp:0<M:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
  apply with_generic hi
  intro K _ _ _ q hq
  let t:=genericCharacter hc hq
  have proper: (1:K)∉Submodule.span ℂ (NegSet t w):=
    (tropAt_iff_negative t w).mp (trop_eq_generic hc hq ▸ hw)
  obtain ⟨V,vc,vs⟩:=cone_dominating_valuation (NegSet t w) (negSet_mul t w) proper
  have va (i):t.val (A i)∈V.nonunits:=vs ⟨⟨A i,neg i⟩,rfl⟩
  obtain ⟨p,pp,all⟩:=actual_character_small hc hq A V vc va _ (Real.exp_pos (-M))
  have tests (i):wt (A i) (logvec p.2)< -M:=by
    have nz:0<‖chi (A i) p.2‖:=norm_pos_iff.mpr (mon_torus (fun _:Fin 1=>A i) (hc.1 p pp) 0)
    rw [←log_chi _ _ (hc.1 p pp),Real.log_lt_iff_lt_exp nz];exact all i
  obtain ⟨scale,near⟩:=cover (logvec p.2) M mp.le tests
  let s:=wt h (logvec p.2)/wt h w
  have sp:0<s:=lt_trans (div_pos mp hpos) scale
  refine ⟨s,?_,(box_iff hc w ε s sp).mpr ⟨p,pp,fun i=>(near i).le⟩⟩
  have bound:=le_max_right 1 ((max R 0)*wt h w)
  dsimp only [s]
  exact (le_max_left R 0).trans ((le_div_iff₀ hpos).mpr bound) |>.trans scale.le

theorem boxLimits_eq_trop (hc:ClosedG W) (hi:Irred W) : BoxLimits W=Trop W :=
  Set.Subset.antisymm (boxLimits_subset_trop hc) (trop_subset_boxLimits hc hi)

/-- Native rational finite fan for the checkpoint's original ALL-Laurent
relation definition of tropicalization. No tropical basis or resolution
assumption. -/
theorem actual_trop_fan (hc:ClosedG W) (hi:Irred W) : SignFan (Trop W) :=
  boxLimits_eq_trop hc hi ▸ boxLimits_fan hc

end EAC.ResultI.StrictCone
end
