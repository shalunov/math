module
public import StrictGeometricAtlas15
public import StrictAtlasPartition15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {d n:ℕ}
theorem crossing_atlas (e:M→Chart M d) (src:∀m,m∈(e m).source) (origin:∀m,e m m=0)
    (tr:∀i j x,x∈(e j).target→(e j).symm x∈(e i).source→ContDiffAt ℝ 1 ((e i) ∘ (e j).symm) x)
    (R:Set M) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (C:M→Rows n (d+1)) (u:M→Fin n→E d→ℂ)
    (rc:RegularCharts e R P (fun m=>chartMonomial (C m) (u m)))
    (an:∀m i,AnalyticAt ℂ (u m i) 0) (nz:∀m i,u m i 0≠0)
    (zero:∀m,∀ᶠ z in 𝓝 (0:E d), ∀ j,z j=0→(∀k,k≠j→z k≠0)→normedVolume P (C m) (u m) z=0):
    ∃s:Finset M,∃ρ:s→M→ℝ,∃T:FluxAtlas P (fun i:s=>chartMonomial (C i) (u i)),
      (∀i,Continuous (ρ i)) ∧ (∀i k,T.w i k=weight (e k) (fun m=>(ρ i m:ℂ))) ∧
      (∀i m,0≤ρ i m ∧ ρ i m≤1) ∧ (∀m,∑i,ρ i m=1) ∧
      (∀i,tsupport (ρ i)⊆(e i).source) ∧
      (∀i,Integrable (fun x=>T.w i i x*(‖invariantForm P (chartMonomial (C i) (u i)) x axis‖^2:ℝ))) ∧
      ∑i, (∫x,T.w i i x*(‖invariantForm P (chartMonomial (C i) (u i)) x axis‖^2:ℝ))=0:=by
  classical
  choose U near weak using fun m=>crossing_weak_stokes P (C m) (u m) (an m) (nz m) (zero m)
  obtain ⟨s,ρ,co,bd,su,sub,smooth⟩:=finite_weights e src U (fun m=>origin m ▸ near m) tr
  let w (i:s) (x:M):ℂ:=ρ i x
  have ws (i:s):tsupport (w i)⊆tsupport (ρ i):=by
    apply closure_mono;intro x h hx;exact h (by simp [w,hx])
  have sb (i:s):tsupport (w i)⊆(e i).source:=(ws i).trans ((sub i).trans inter_subset_left)
  have cc (i:s):Continuous (w i):=Complex.continuous_ofReal.comp (co i)
  have cr (i j:s) (x:E d) (hx:x∈(e j).target):ContDiffAt ℝ 1 (w i ∘ (e j).symm) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (smooth i j x hx)
  let S:RegularCharts (fun i:s=>e i) R P (fun i:s=>chartMonomial (C i) (u i)) :=
    ⟨rc.op,fun i=>rc.full i,fun i j=>rc.trans i j,fun i j=>rc.charts i j⟩
  let T:=from_weights (fun i:s=>e i) R P _ S w cc
    (fun i m=>by simpa [w,abs_of_nonneg (bd i m).1] using (bd i m).2)
    (fun m=>by dsimp only [w];exact_mod_cast su m) sb (fun i j x hx=>(cr i j x hx).differentiableAt (by simp))
  have tw (i j:s):T.w i j=weight (e j) (w i):=rfl
  have supp (i:s):tsupport (T.w i i) ⊆ (e i) '' tsupport (w i):=(weight_compact (e i) _ (sb i)).1
  have glob (i:s):ContDiff ℝ 1 (T.w i i):=by
    rw [contDiff_iff_contDiffAt];intro x;by_cases hx:x∈(e i).target
    · exact (cr i i x hx).congr_of_eventuallyEq (weight_at _ _ hx)
    have h:x∉tsupport (T.w i i):=by
      intro p;obtain ⟨m,hm,rfl⟩:=supp i p;exact hx ((e i).map_source (sb i hm))
    exact contDiffAt_const.congr_of_eventuallyEq (zero_near_of_not_tsupport h)
  have ck (i:s):HasCompactSupport (T.w i i):=
    (weight_compact (e i) _ (sb i)).2.of_isClosed_subset (isClosed_tsupport _) (supp i)
  have ss (i:s):tsupport (T.w i i)⊆U i:=by
    intro x hx;obtain ⟨m,hm,rfl⟩:=supp i hx;exact (sub i (ws i hm)).2
  have take (i:s):=weak i (T.w i i) (glob i) (ck i) (ss i)
  exact ⟨s,ρ,T,co,tw,bd,su,fun i=>(sub i).trans inter_subset_left,fun i=>(take i).1,
    T.mass_zero (fun i=>(take i).2.1) (fun i=>(take i).2.2)⟩
end EAC.ResultI.StrictCone.Atlas15
end
