module
public import ECCountPhysicalNewtonHeight16
public import WeightedTruncatedL1Cost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15
variable {n k:ℕ}{V:Set (Point n)}
theorem original_height_uniform (w:WeightedContact V)(e:Fin k↪Fin n)(m:ℕ)(wt:∀i,scaleWeights w (e i)=m)
    (S:Finset (Row k))(ne:S.Nonempty)(K:Set (Vec 2))(ck:IsCompact K)(inc:K⊆w.O):
    TendstoUniformlyOn (fun t:ℝ=>fun z=>newtonMax S ne (addMap (selectRows e*w.U) (restored w t z))/(t⁻¹)^m)
      (fun z=>newtonMax S ne (selectedSignal w e 0 z)) (𝓝[>] 0) K:=by
  apply (selected_newton_uniform w e S ne K ck inc).congr
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t tp
  intro x hx
  have ht:0<t:=tp
  unfold newtonMax
  dsimp only
  rw [Finset.sup'_div₀ (show 0≤(t⁻¹)^m by positivity)]
  congr 1;funext a
  exact (principal_slot_height w e m wt t ht x a).symm
theorem lin_abs_width (r:Row k)(z:Vec k){B:ℝ}(bound:∀i,‖z i‖≤B):
    |(lin r z).re|≤(∑i,|(r i:ℝ)|)*B:=by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro i _
  rw [norm_mul,Complex.norm_intCast];gcongr;exact bound i
theorem uniform_width_on (w:WeightedContact V)(K:Set (Vec 2))(ck:IsCompact K)(inc:K⊆w.O):
    ∃B≥0,∀{k:ℕ}(e:Fin k↪Fin n)(S:Finset (Row k))(ne:S.Nonempty){d N C:ℕ},
    (∀u∈S,(∑j,|u j|) *((d+1:ℕ):ℤ)≤(C:ℤ)*N)→∀x∈K,
      |newtonMax S ne (selectedSignal w e 0 x)| * (d+1:ℕ)≤B*(C:ℝ)*N:=by
  have cont:ContinuousOn (fun z:Vec 2=>w.s (0,z)) K:=by
    intro x xin;apply ContinuousAt.continuousWithinAt
    exact (w.hol _ (inc xin)).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨b,bound⟩:=ck.exists_bound_of_continuousOn cont
  refine ⟨max b 0,le_max_right ..,?_⟩;intro k e S ne d N C width x xin
  obtain ⟨a,ai,eq⟩:=Finset.exists_mem_eq_sup' ne (fun r:Row k=>(lin r (selectedSignal w e 0 x)).re)
  have bnd(i):‖selectedSignal w e 0 x i‖≤max b 0:=(norm_le_pi_norm (w.s (0,x)) (e i)).trans ((bound _ xin).trans (le_max_left ..))
  have wid: (∑j,|(a j:ℝ)|)*(d+1:ℕ)≤(C:ℝ)*N:=by exact_mod_cast width a ai
  unfold newtonMax;rw [eq]
  calc _≤((∑j,|(a j:ℝ)|)*max b 0)*(d+1:ℕ):=by gcongr;exact lin_abs_width _ _ bnd
       _=max b 0*((∑j,|(a j:ℝ)|)*(d+1:ℕ)):=by ring
       _≤max b 0*((C:ℝ)*N):=by gcongr
       _=_:=by ring
end EAC.ResultI.Weighted15.Block16
end
