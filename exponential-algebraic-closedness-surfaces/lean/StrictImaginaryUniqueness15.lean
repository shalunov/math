module
public import StrictJointAxisOrder15
public import StrictImaginaryIdentity14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.Freeze15

def imagCenter {d} (v:Fin d→ℝ) : Vec d := fun i=>imagScalar (v i)

theorem imag_ball_identity (d:ℕ) (v:Fin d→ℝ) (r:ℝ) (rp:0<r) (f:Vec d→ℂ)
    (an:AnalyticOnNhd ℂ f (ball (imagCenter v) r))
    (van:∀t∈ball v r,f (imagCenter t)=0) : ∀z∈ball (imagCenter v) r,f z=0 := by
  induction d with
  | zero =>
    intro z _;convert van v (mem_ball_self rp) using 2
  | succ d IH =>
    let b:Fin d→ℝ:=fun i=>v i.succ
    have real_mem (s:ℝ) (t:Fin d→ℝ) (hs:s∈ball (v 0) r) (ht:t∈ball b r) :
        Fin.cons s t∈ball v r := by
      apply (dist_pi_lt_iff rp).2
      intro k;cases k using Fin.cases with
      | zero=>exact hs
      | succ k=>exact (dist_pi_lt_iff rp).1 ht k
    have mem (p:ℂ) (t:Vec d) (hp:p∈ball (imagScalar (v 0)) r) (ht:t∈ball (imagCenter b) r) :
        Fin.cons p t∈ball (imagCenter v) r := by
      apply (dist_pi_lt_iff rp).2
      intro k;cases k using Fin.cases with
      | zero=>exact hp
      | succ k=>exact (dist_pi_lt_iff rp).1 ht k
    have i_mem {t:Fin d→ℝ} (ht:t∈ball b r):imagCenter t∈ball (imagCenter b) r := by
      apply (dist_pi_lt_iff rp).2;intro k;rw [imagCenter,imagCenter,imagScalar_dist];exact (dist_pi_lt_iff rp).1 ht k
    have ex0 (t:Fin d→ℝ) (ht:t∈ball b r) : ∀p∈ball (imagScalar (v 0)) r,f (Fin.cons p (imagCenter t))=0 := by
      apply imag_line_identity rp
      · intro p hp
        let ins (w:ℂ):Vec (d+1):=Fin.cons w (imagCenter t)
        have ai:AnalyticAt ℂ ins p:=by
          apply AnalyticAt.pi;intro k;cases k using Fin.cases with
          | zero=>exact analyticAt_id
          | succ k=>exact analyticAt_const
        exact (show AnalyticAt ℂ f (ins p) from an _ (mem p _ hp (i_mem ht))).comp ai
      · intro s hs
        have eq:Fin.cons (imagScalar s) (imagCenter t)=imagCenter (Fin.cons s t):=by
          funext k;cases k using Fin.cases <;> rfl
        rw [eq];exact van _ (real_mem s t hs ht)
    intro z hz
    have hp : z 0∈ball (imagScalar (v 0)) r := (dist_pi_lt_iff rp).1 hz 0
    let t:Vec d:=fun k=>z k.succ
    have ht:t∈ball (imagCenter b) r := (dist_pi_lt_iff rp).2 fun k=>(dist_pi_lt_iff rp).1 hz k.succ
    have h:=IH b (fun y=>f (Fin.cons (z 0) y)) (by
      intro y hy
      let ins (w:Vec d):Vec (d+1):=Fin.cons (z 0) w
      have ai:AnalyticAt ℂ ins y:=by
        apply AnalyticAt.pi;intro k;cases k using Fin.cases with
        | zero=>exact analyticAt_const
        | succ k=>exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) k).analyticAt _
      exact (show AnalyticAt ℂ f (ins y) from an _ (mem _ _ hp hy)).comp ai) (fun y hy=>ex0 y hy _ hp) _ ht
    have eq : (Fin.cons (z 0) t : Vec (d+1))=z := by funext i;cases i using Fin.cases <;> rfl
    exact eq ▸ h

theorem imaginary_germ {d} (v:Fin d→ℝ) {f:Vec d→ℂ} (an:AnalyticAt ℂ f (imagCenter v))
    (van:∀ᶠ t in 𝓝 v, f (imagCenter t)=0) : f=ᶠ[𝓝 (imagCenter v)] fun _=>0 := by
  obtain ⟨r,hr,ar⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
  obtain ⟨s,hs,zs⟩:=Metric.mem_nhds_iff.mp van
  let q:=min r s
  have qp:0<q:=lt_min hr hs
  have near:∀ᶠ z in 𝓝 (imagCenter v), z∈ball (imagCenter v) q:=ball_mem_nhds _ qp
  exact near.mono fun z hz=>
    imag_ball_identity d v q qp f (fun t ht=>ar (ball_subset_ball (min_le_left _ _) ht))
      (fun t ht=>zs (ball_subset_ball (min_le_right _ _) ht)) z hz

end EAC.ResultI.StrictCone.Freeze15
end
