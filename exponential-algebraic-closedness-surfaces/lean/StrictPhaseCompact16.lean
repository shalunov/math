module
public import StrictRealLogProper16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ} {W:Set (Point n)}
theorem compact_log_annulus (M:ℝ):IsCompact {y:Vec n|∀i,Real.exp (-M)≤‖y i‖∧‖y i‖≤Real.exp M}:=by
  let S(i:Fin n):Set ℂ:={z|Real.exp (-M)≤‖z‖∧‖z‖≤Real.exp M}
  have cs(i:Fin n):IsCompact (S i):=by
    apply (isCompact_closedBall (0:ℂ) (Real.exp M)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro z hz;rw [mem_closedBall,dist_zero_right];exact hz.2
  have eq:univ.pi S={y:Vec n|∀i,Real.exp (-M)≤‖y i‖∧‖y i‖≤Real.exp M}:=by ext y;simp [Set.pi,S]
  exact eq ▸ isCompact_univ_pi cs

theorem keep_modulus_limit (cl:ClosedG W) (a:Vec n) (F:Space n→L[ℝ]Space d) (ker:∀w∈Trop W,F w=0→w=0)
    (r:Space d) (G:ℕ→Space n→L[ℝ]Space d) (lim:Tendsto G atTop (𝓝 F))
    (witness:∀ᶠ j:ℕ in atTop,∃y:Vec n,(a,y)∈W ∧ G j (logvec y)=r):
    ∃y:Vec n,(a,y)∈W∧F (logvec y)=r:=by
  classical
  obtain ⟨C,cp,bd⟩:=eventual_equi_proper cl F ker
  have both:∀ᶠ j:ℕ in atTop,∃y:Vec n,(a,y)∈W∧G j (logvec y)=r∧
      ∀i,Real.exp (-(C*(1+‖r‖)))≤‖y i‖∧‖y i‖≤Real.exp (C*(1+‖r‖)):=by
    filter_upwards [witness,lim.eventually bd] with j hj bj
    obtain ⟨y,yw,eq⟩:=hj
    have size:=bj (a,y) yw
    change ‖logvec y‖≤C*(1+‖G j (logvec y)‖) at size;rw [eq] at size
    refine ⟨y,yw,eq,fun i=>?_⟩
    have abs:|Real.log ‖y i‖|≤C*(1+‖r‖):=(norm_le_pi_norm (logvec y) i).trans size
    have pos:0<‖y i‖:=norm_pos_iff.mpr (cl.1 (a,y) yw i)
    exact ⟨(Real.le_log_iff_exp_le pos).mp (abs_le.mp abs).1,(Real.log_le_iff_le_exp pos).mp (abs_le.mp abs).2⟩
  obtain ⟨J,all⟩:=eventually_atTop.mp both
  choose y yW eq ann using fun j:ℕ=>all (j+J) (Nat.le_add_left ..)
  obtain ⟨z,hz,φ,mono,zt⟩:=(compact_log_annulus (n:=n) (C*(1+‖r‖))).tendsto_subseq ann
  have tor:Torus z:=fun i=>norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans_le (hz i).1))
  have mem:(a,z)∈W:=by
    apply cl.2 _ tor;intro f pf van
    have ct:Continuous (fun y:Vec n=>f (coords (a,y))):=by
      obtain ⟨P,hP⟩:=as_polynomial pf
      have coordsC:Continuous (fun y:Vec n=>coords (a,y)):=continuous_pi (fun k=>by cases k with | inl i=>exact continuous_const | inr i=>exact continuous_apply _)
      exact (P.continuous_eval.comp coordsC).congr (fun x=>(hP _).symm)
    exact tendsto_nhds_unique (ct.continuousAt.tendsto.comp zt) (tendsto_const_nhds.congr (fun j=>(van _ (yW (φ j))).symm))
  have lg:Tendsto (fun j=>logvec (y (φ j))) atTop (𝓝 (logvec z)):=tendsto_pi_nhds.mpr fun i=>(((continuous_apply i).tendsto z).comp zt).norm.log (norm_ne_zero_iff.mpr (tor i))
  have gj:Tendsto (fun j=>G (φ j+J)) atTop (𝓝 F):=lim.comp ((tendsto_atTop_mono (fun j=>Nat.le_add_right j J) tendsto_id).comp mono.tendsto_atTop)
  have fl:Tendsto (fun j=>G (φ j+J) (logvec (y (φ j)))) atTop (𝓝 (F (logvec z))):=(continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (gj.prodMk_nhds lg)
  exact ⟨z,mem,tendsto_nhds_unique fl (tendsto_const_nhds.congr (fun j=>(eq (φ j)).symm))⟩
end EAC.ResultI.Phase15
end
