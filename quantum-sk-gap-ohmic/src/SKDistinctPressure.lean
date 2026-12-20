module
public import SKOscillatorSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def padBonds (J : Bonds n) : Sample n := fun i =>
  if h : i.1 < i.2 then Real.sqrt 2 * J ⟨i,h⟩ else 0

theorem pad_meas (n : ℕ) : Measurable (padBonds (n:=n)) := by
  apply measurable_pi_lambda
  intro i
  unfold padBonds
  split <;> fun_prop

theorem pad_energy (J : Bonds n) : energy (padBonds J) = potential J := by
  have e : (fun i => coupling i (padBonds J)) = J := by
    funext i
    simp only [coupling,padBonds,dif_pos i.property,Prod.fst_swap,Prod.snd_swap,
      dif_neg (not_lt_of_ge i.property.le),add_zero]
    exact inv_mul_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0) _
  funext x
  rw [decomposition,e]
  simp [offset,padBonds]

def bondZ (Γ β l a : ℝ) (K : Kern) (J : Bonds n) :=
  ∫ p, Real.exp (l*(∫ u, -β * potential J (spinPath p (β*u)) ∂clock) +
    n * markTerm β a K p) ∂freeLoops n Γ β

def bondQuenched (n : ℕ) (Γ β l a : ℝ) (K : Kern) :=
  ∫ J : Bonds n, Real.log (bondZ Γ β l a K J) / n ∂bondLaw n

theorem pad_z (Γ β l a : ℝ) (K : Kern) (J : Bonds n) :
    volumeZ Γ β l a K (padBonds J) = bondZ Γ β l a K J := by
  simp only [volumeZ,pathWeight,action_integral,pad_energy,bondZ]

theorem offset_act (β : ℝ) (g : Sample n) (p : History n) :
    Gaction β g p = Gaction β (padBonds (fun i => coupling i g)) p + -β * offset g := by
  rw [action_integral,action_integral,pad_energy]
  let f := fun u => -β * potential (fun i => coupling i g) (spinPath p (β*u))
  have i : Integrable f clock := by
    have a : Tame (fun x : Cube n => -β * potential (fun i => coupling i g) x) :=
      ⟨measurable_of_finite _,(Finset.univ.sup' Finset.univ_nonempty
        (fun x => |-β * potential (fun i => coupling i g) x|)),fun x => le_sup' (fun x => |-β * potential (fun i => coupling i g) x|) (Finset.mem_univ x)⟩
    exact tame_int (pair_tame (r:=fun u => spinPath p (β*u)) (f:=fun x => -β * potential (fun i => coupling i g) x) a (time_path p β))
  simp_rw [decomposition,mul_add]
  erw [integral_add i (integrable_const _)]
  simp [f]

theorem offset_volume (Γ β l a : ℝ) (K : Kern) (g : Sample n) :
    volumeZ Γ β l a K g =
      Real.exp (l*(-β * offset g)) * bondZ Γ β l a K (fun i => coupling i g) := by
  rw [← pad_z,volumeZ,volumeZ,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [pathWeight,offset_act β g,← Real.exp_add]
    congr 1
    ring)

theorem offset_int (n : ℕ) : Integrable (offset (n:=n)) (disorder n) :=
  (integrable_finsetSum _ (fun i _ => white_int (i,i))).const_mul _

theorem offset_mean (n : ℕ) : (∫ g, offset g ∂disorder n) = 0 := by
  unfold offset
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (ltwo (i,i)).integrable (by norm_num))]
  simp [mean_zero]

theorem bond_quenched_exact (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) (K : Kern) :
    bondQuenched n Γ β l a K = quenched n Γ β l a K := by
  have c : Measurable (fun J : Bonds n => Real.log (bondZ Γ β l a K J) / n) := by
    simp_rw [← pad_z]
    exact (((volume_meas hg hb n l a K).comp (pad_meas n)).log.div_const _)
  rw [bondQuenched,← original_law,integral_map (measurable_pi_lambda _ coupling_meas).aemeasurable
    c.aestronglyMeasurable]
  have e (g : Sample n) : Real.log (bondZ Γ β l a K (fun i => coupling i g)) / n =
      samplePressure Γ β l a g K - l*(-β * offset g) / n := by
    have b : 0 < bondZ Γ β l a K (fun i => coupling i g) := by
      rw [← pad_z];exact volume_pos hg hb ..
    rw [samplePressure,offset_volume,Real.log_mul (Real.exp_pos _).ne' b.ne',Real.log_exp]
    ring
  simp_rw [e]
  rw [integral_sub (pressure_int hg hb ..) ((((offset_int _).const_mul _).const_mul _).div_const _),
    integral_div,integral_const_mul,integral_const_mul,offset_mean]
  simp [quenched]


theorem distinct_block_comparison (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (hm : 0 < m) (hn : 0 < n) :
    m * bondQuenched m Γ β 1 (-(β^2/4)) K + n * bondQuenched n Γ β 1 (-(β^2/4)) K ≤
      ((m+n : ℕ) : ℝ) * bondQuenched (m+n) Γ β 1 (-(β^2/4)) K := by
  simp only [bond_quenched_exact hg hb]
  simpa only [totalW,correctedPressure,one_pow,one_mul] using original_block_comparison hg hb K m n hm hn

theorem distinct_limits (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    Tendsto (fun n => bondQuenched n Γ β 1 (-(β^2/4)) K) atTop (𝓝 (physicalF Γ β K)) ∧
    Tendsto (fun n => bondQuenched n Γ β 1 0 K) atTop (𝓝 (envelope β (physicalF Γ β) K)) := by
  simp only [bond_quenched_exact hg hb]
  constructor
  · simpa only [correctedPressure,one_pow,one_mul] using physicalF_exact hg hb K
  · exact marked_pressure_limit hg hb (physicalF_exact hg hb) K

-- REPORTS
end SK
end
end
#check SK.pad_meas
#print axioms SK.pad_meas
#check SK.pad_energy
#print axioms SK.pad_energy
#check SK.pad_z
#print axioms SK.pad_z
#check SK.offset_act
#print axioms SK.offset_act
#check SK.offset_volume
#print axioms SK.offset_volume
#check SK.offset_int
#print axioms SK.offset_int
#check SK.offset_mean
#print axioms SK.offset_mean
#check SK.bond_quenched_exact
#print axioms SK.bond_quenched_exact
#check SK.distinct_block_comparison
#print axioms SK.distinct_block_comparison
#check SK.distinct_limits
#print axioms SK.distinct_limits
