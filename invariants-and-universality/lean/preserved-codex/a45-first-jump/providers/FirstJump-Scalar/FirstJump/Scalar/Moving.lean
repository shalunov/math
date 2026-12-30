import FirstJump.Scalar.Binary
import PrintedRawMissingFairSplit841

open Set MeasureTheory Filter
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (split split_continuous split_measurePreserving)
open scoped ENNReal Classical Topology

namespace FirstJump.Scalar
noncomputable section

def coeff (r : Tape) := (val (split r).1, val (split r).2)

theorem coeff_law : MeasurePreserving coeff fairHaar (uniform01.prod uniform01) :=
  (val_preserving.prod val_preserving).comp split_measurePreserving

def ψ (r : Tape) := poly (coeff r).1 (coeff r).2
def Rel (r w m : Tape) : Prop := val m = ψ r (val w)
def T (r w : Tape) : Tape := expand (ψ r (val w))
def strip (l : ℕ) : Set Tape := val ⁻¹' Icc (1 / (l:ℝ)) (1 - 1 / l)
def A (w z : Tape) : ℝ := density (val w) (val z)

theorem ψ_formula (r : Tape) (b : ℝ) :
    ψ r b = b + 1/8 * (b*(1-b)) * (val (split r).1 + b*val (split r).2) := rfl

theorem ψ_deriv_bounds (r : Tape) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    deriv (ψ r) b ∈ Icc (3/4:ℝ) (5/4) := deriv_bounds (val_mem _) (val_mem _) hb

theorem ψ_strictMonoOn (r : Tape) : StrictMonoOn (ψ r) (Icc 0 1) :=
  poly_strictMonoOn (val_mem _) (val_mem _)

theorem ψ_bijOn (r : Tape) : BijOn (ψ r) (Icc 0 1) (Icc 0 1) :=
  poly_bijOn (val_mem _) (val_mem _)

theorem ψ_lipschitz (r : Tape) : LipschitzOnWith (5/4) (ψ r) (Icc 0 1) :=
  poly_lipschitz (val_mem _) (val_mem _)

@[fun_prop] theorem continuous_coeff : Continuous coeff :=
  (continuous_val.comp split_continuous.fst).prodMk (continuous_val.comp split_continuous.snd)

@[fun_prop] theorem continuous_ψ : Continuous (fun p : Tape × ℝ => ψ p.1 p.2) := by
  unfold ψ poly g
  fun_prop

theorem continuous_scalar : Continuous (fun p : Tape × Tape => ψ p.1 (val p.2)) :=
  by unfold ψ poly g; fun_prop

theorem closed_Rel : IsClosed {p : Tape × Tape × Tape | Rel p.1 p.2.1 p.2.2} := by
  unfold Rel ψ poly g
  apply isClosed_eq <;> fun_prop

theorem measurable_T : Measurable (fun p : Tape × Tape => T p.1 p.2) := by
  unfold T ψ poly g
  fun_prop

theorem measurable_T_left (w : Tape) : Measurable (fun r => T r w) := by
  unfold T ψ poly g
  fun_prop

theorem T_rel (r w : Tape) : Rel r w (T r w) :=
  val_expand ((ψ_bijOn r).mapsTo (val_mem w))

theorem strip_interior {l : ℕ} (hl : 3 ≤ l) {w : Tape} (hw : w ∈ strip l) :
    val w ∈ Ioo (0:ℝ) 1 := by
  have lp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp : 0 < 1 / (l:ℝ) := by positivity
  exact ⟨hp.trans_le hw.1,lt_of_le_of_lt hw.2 (sub_lt_self _ hp)⟩

theorem marginal_rate {w : Tape} (hw : val w ∈ Ioo (0:ℝ) 1) :
    fairHaar.map (fun r => T r w) ≤ ENNReal.ofReal (rate (val w)) • fairHaar := by
  apply Measure.le_iff.mpr
  intro U hu
  rw [Measure.map_apply (measurable_T_left w) hu,Measure.smul_apply,smul_eq_mul,
    ← expand_preserving.measure_preimage hu.nullMeasurableSet]
  exact (coeff_law.measure_preimage_le
    ((fun p : ℝ × ℝ => poly p.1 p.2 (val w)) ⁻¹' (expand ⁻¹' U))).trans
      (marginal_real hw (hu.preimage measurable_expand))

theorem marginal {l : ℕ} {w : Tape} (hl : 3 ≤ l) (hw : w ∈ strip l) :
    fairHaar.map (fun r => T r w) ≤ ENNReal.ofReal (c l) • fairHaar := by
  refine (marginal_rate (strip_interior hl hw)).trans (Measure.le_iff.mpr fun U _ => ?_)
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (rate_le_c hl hw)) _

theorem joint {w z : Tape} (hw : val w ∈ Ioo (0:ℝ) 1) (hz : val z ∈ Ioo (0:ℝ) 1)
    (hne : val w ≠ val z) :
    fairHaar.map (fun r => (T r w,T r z)) ≤
      ENNReal.ofReal (A w z) • (fairHaar.prod fairHaar) := by
  apply Measure.le_iff.mpr
  intro U hu
  rw [Measure.map_apply ((measurable_T_left w).prodMk (measurable_T_left z)) hu,
    Measure.smul_apply,smul_eq_mul,
    ← (expand_preserving.prod expand_preserving).measure_preimage hu.nullMeasurableSet]
  exact (coeff_law.measure_preimage_le
    ((fun p : ℝ × ℝ => (poly p.1 p.2 (val w),poly p.1 p.2 (val z))) ⁻¹'
      (Prod.map expand expand ⁻¹' U))).trans (joint_real hw hz hne _)

theorem ae_irrational_T {w : Tape} (hw : val w ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ r ∂fairHaar, Irrational (val (T r w)) := by
  rw [ae_iff]
  have h := ae_iff.mp ae_irrational
  refine le_zero_iff.mp ((Measure.le_map_apply (measurable_T_left w).aemeasurable
    {w | ¬ Irrational (val w)}).trans ((marginal_rate hw _).trans ?_))
  rw [Measure.smul_apply,smul_eq_mul,h,mul_zero]

theorem ae_unique_T {w : Tape} (hw : val w ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ r ∂fairHaar, ∀ m, Rel r w m → m = T r w := by
  filter_upwards [ae_irrational_T hw] with r h
  exact fun m hm => expansion_unique h (hm.trans (T_rel _ _).symm)

def pullback (r : Tape) (K : Set Tape) : Set Tape := {w | ∃ m ∈ K, Rel r w m}

theorem closed_pullback {r : Tape} {K : Set Tape} (hk : IsClosed K) :
    IsClosed (pullback r K) := by
  have h : IsClosed {p : Tape × Tape | p.2 ∈ K ∧ Rel r p.1 p.2} :=
    (hk.preimage continuous_snd).inter
      (closed_Rel.preimage (continuous_const.prodMk continuous_id))
  convert (h.isCompact.image continuous_fst).isClosed using 1
  ext w
  simp [pullback]

def allIn (r : Tape) (U : Set Tape) : Set Tape := {m | ∀ w, Rel r w m → w ∈ U}

theorem open_allIn {r : Tape} {U : Set Tape} (hu : IsOpen U) :
    IsOpen (allIn r U) := by
  have h : IsClosed {p : Tape × Tape | p.1 ∈ Uᶜ ∧ Rel r p.1 p.2} :=
    (hu.isClosed_compl.preimage continuous_fst).inter
      (closed_Rel.preimage (continuous_const.prodMk continuous_id))
  convert (h.isCompact.image continuous_snd).isClosed.isOpen_compl using 1
  ext m
  simp [allIn]
  exact forall_congr' fun _ => not_imp_not.symm

/-- Work with the chosen input expansion. This gives the bound for every set,
including those containing precisely one of a pair of dyadic names. -/
theorem allIn_mass (r : Tape) (U : Set Tape) :
    fairHaar (allIn r U) ≤ ENNReal.ofReal (5/4) * fairHaar U := by
  let V := (expand ⁻¹' U) ∩ Icc (0:ℝ) 1
  have hV : volume V ≤ fairHaar U := by
    simpa only [uniform01,Measure.restrict_apply' measurableSet_Icc,V] using
      expand_preserving.measure_preimage_le U
  have sub : allIn r U ⊆ val ⁻¹' (ψ r '' V) := by
    intro m hm
    obtain ⟨b,hb,he⟩ := (ψ_bijOn r).surjOn (val_mem m)
    exact ⟨b,⟨hm (expand b) (by rw [Rel,val_expand hb,he]),hb⟩,he⟩
  calc
    _ ≤ uniform01 (ψ r '' V) := (measure_mono sub).trans (val_preserving.measure_preimage_le _)
    _ ≤ volume (ψ r '' V) := Measure.restrict_le_self _
    _ ≤ ENNReal.ofReal (5/4) * volume V :=
      poly_image_le (val_mem _) (val_mem _) inter_subset_right
    _ ≤ _ := by gcongr

end
end FirstJump.Scalar
