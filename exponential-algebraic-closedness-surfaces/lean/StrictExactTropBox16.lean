module
public import StrictSignedConeCover16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
/-- Genuine chart points with a bounded logarithmic remainder at the
specified time; no replacement of the prescribed rate by a nearby rate. -/
theorem cone_box (c:SignedChart W (marks f) d) (u:Space n) (hit:u∈negativeImage (realRows (atlasOrder c)).toContinuousLinearMap):
    ∃M:ℝ,∀t:ℝ,0≤t→∃p∈W,‖logvec p.2-t • u‖≤M:=by
  obtain ⟨v,neg,rfl⟩:=hit
  let a:=c.rad/2
  have ap:0<a:=by dsimp [a];linarith [c.positive]
  let D:Space d:=fun _=>Real.log a
  let A:=realRows (atlasOrder c)
  have incl:closedBall (0:Vec d) c.rad⊆ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive])
  obtain ⟨M,un⟩:=(isCompact_closedBall (0:Vec d) c.rad).exists_bound_of_continuousOn
    (show ContinuousOn (fun z=>logUnit c z+A D) (closedBall 0 c.rad) from fun _ hz=>((unit_ct c (incl hz)).add continuousAt_const).continuousWithinAt)
  refine ⟨M,fun t tp=>?_⟩
  let z:Vec d:=fun i=>((a*Real.exp (t*v i):ℝ):ℂ)
  have pos(i):0<a*Real.exp (t*v i):=mul_pos ap (Real.exp_pos _)
  have tor:Torus z:=fun i=>Complex.ofReal_ne_zero.mpr (pos i).ne'
  have nz(i):‖z i‖=a*Real.exp (t*v i):=by rw [show z i=((a*Real.exp (t*v i):ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos i)]
  have zb:z∈closedBall 0 c.rad:=by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg c.positive.le];intro i;rw [nz]
    have e:Real.exp (t*v i)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos tp (neg i))
    exact (mul_le_of_le_one_right ap.le e).trans (by dsimp [a];linarith [c.positive])
  have val:logvec z=D+t • v:=by
    funext i;change Real.log ‖z i‖=_;rw [nz,Real.log_mul ap.ne' (Real.exp_ne_zero _),Real.log_exp];rfl
  obtain ⟨p,pw,ep⟩:=(c.genuine z (incl zb) tor).2
  have orig:logvec p.2=logUnit c z+A (logvec z):=by
    funext i;have q:p.2 i=c.unit (.inl i) z*chi ((atlasOrder c) i) z:=by
      rw [ep];exact c.mark (.inl i) z (incl zb) tor
    change Real.log ‖p.2 i‖=Real.log ‖c.unit (.inl i) z‖+A (logvec z) i
    have cn:chi ((atlasOrder c) i) z≠0:=mon_torus (fun _:Fin 1=>(atlasOrder c) i) tor 0
    rw [q,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (c.unit_at (.inl i) z (incl zb)).2) (norm_ne_zero_iff.mpr cn),log_chi _ _ tor];exact congrArg (fun s=>Real.log ‖c.unit (.inl i) z‖+s) (realRows_coord _ _ _).symm
  refine ⟨p,pw,?_⟩
  change ‖logvec p.2-t • A v‖≤M
  rw [orig,val,map_add,map_smul,←add_assoc,add_sub_cancel_right]
  exact un _ zb

/-- Every actual Laurent tropical weight of an irreducible toric fibre
has bounded-error representatives at every specified positive scale. -/
theorem exact_box (fib:Model W d) {u:Space n} (hu:u∈Trop W):
    ∃M:ℝ,∀t:ℝ,0≤t→∃p∈W,‖logvec p.2-t • u‖≤M:=by
  let f:Fin 0→Vec n→ℂ:=Fin.elim0
  have live(i:Fin n⊕Fin 0):∃p∈W,marks f i p.2≠0:=by
    cases i with
    | inl j=>obtain ⟨p,mem⟩:=fib.irred.1;exact ⟨p,mem,fib.closed.1 _ mem j⟩
    | inr j=>exact j.elim0
  obtain ⟨S,cov⟩:=global_signed_gen fib (marks f) (fun i=>by cases i with | inl j=>exact .x j | inr j=>exact j.elim0) live
  obtain ⟨c,_,cap⟩:=cone_cover fib S cov u hu
  exact cone_box c u cap
end EAC.ResultI.Phase15
end
