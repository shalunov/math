module
public import OrdinaryAnnularBound16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Normal14
variable {n d:ℕ} {W:Set (Point n)} {B:Rows d n}
/-- A genuine missing tropical readout on a compact base region excludes a
full exponentially widening radial shell on ALL ordinary complex fibres,
including fibres above discriminant points and arbitrarily varying phases. -/
theorem compact_gap (hc:ClosedG W) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (K:Set (WeightCone d)) (compact:IsCompact K) (a:Fin n→ℕ) (s:ℝ)
    (avoid:∀z∈Trop W,realRows B z∈K→probe a z≠s):
    ∃δ:ℝ,0<δ ∧ ∀b:ℝ,0<b→b<δ→∀p∈W,b • logvec (monMap B p.2)∈K→
        δ≤|b*Real.log ‖observed a p.2‖-s|:=by
  by_contra! bad
  choose b bp bsmall p ins base near using fun j:ℕ=>bad (1/((j:ℝ)+1)) (by positivity)
  obtain ⟨D,bd⟩:=compact.isBounded.exists_norm_le
  have bl:Tendsto b atTop (𝓝 0):=squeeze_zero (fun j=>(bp j).le) (fun j=>(bsmall j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have b1 (j):b j≤1:=(bsmall j).le.trans (by apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) j])
  let U:=fun j=>b j • logvec (p j).2
  have bnd (j):U j∈closedBall 0 (C*(1+D)):=by
    have q:=bd _ (base j)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (bp j)] at q
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (bp j)]
    calc
      _ ≤ b j*(C*(1+‖logvec (monMap B (p j).2)‖)):=mul_le_mul_of_nonneg_left (proper _ (ins j)) (bp j).le
      _ = C*(b j+b j*‖logvec (monMap B (p j).2)‖):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (add_le_add (b1 j) q) cp.le
  obtain ⟨z,_,φ,mono,lim⟩:=(isCompact_closedBall _ _).tendsto_subseq bnd
  have tor (j):Torus (p j).2:=hc.1 _ (ins j)
  have zt:z∈Trop W:=log_limit (p∘φ) (fun j=>ins _) (fun j=>tor _) (b∘φ) (fun j=>bp _) (bl.comp mono.tendsto_atTop) _ lim
  have image:realRows B z∈K:=compact.isClosed.mem_of_tendsto ((realRows B).continuous_of_finiteDimensional.continuousAt.tendsto.comp lim) (Eventually.of_forall fun j=>by
    change realRows B (b _ • logvec (p _).2)∈K
    rw [map_smul,←log_mon _ (tor _)];exact base _)
  apply avoid _ zt image
  have cont:Continuous (probe a):=by unfold probe wt;fun_prop
  have zz:Tendsto (fun j=>probe a (U j)) atTop (𝓝 s):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _=>dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j;simpa only [U,Real.dist_eq,probe,wt_smul,observed_chi,log_chi _ _ (tor _)] using (near j).le
  exact tendsto_nhds_unique (cont.continuousAt.tendsto.comp lim) (zz.comp mono.tendsto_atTop)

def lineBase (v:WeightCone d) (t:ℝ) (r:Fin d→ℕ) (arg:ℂ):Vec d:=
   fun i=>(Real.exp (t*v i):ℂ)*arg^(r i)
def baseRate (v:WeightCone d) (r:Fin d→ℕ) (u:ℝ):WeightCone d:=fun i=>v i+(r i:ℝ)*u
theorem line_torus (v:WeightCone d) (t:ℝ) (r:Fin d→ℕ) {y:ℂ} (ne:y≠0):Torus (lineBase v t r y):=by
  intro i;exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (pow_ne_zero _ ne)
theorem line_rate (v:WeightCone d) (t:ℝ) (tn:t≠0) (r:Fin d→ℕ) {y:ℂ} (ne:y≠0):
    t⁻¹ • logvec (lineBase v t r y)=baseRate v r (t⁻¹*Real.log ‖y‖):=by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,logvec,lineBase,baseRate,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr ne)),Real.log_exp,Real.log_pow]
  field_simp [tn]
end EAC.ResultI.StrictCone.Newton16
end
