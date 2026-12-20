module
public import SKRInsert

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

variable {ν : Measure SingleLoop} [IsProbabilityMeasure ν] {W : SingleLoop → ℝ}

theorem clock_signal (β : ℝ) : Tame (fun z : SingleLoop × ℝ => spin z.1 0 (β*z.2)) :=
  ⟨(spin_joint 1 0).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)),
    1,fun _ => (abs_spin ..).le⟩

theorem insert_mean (hb : 0 < β) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : Tame W) (u : cutInvariant ν β (β*a) W) :
    cutInvariant ν β (β*a) (fun p => W p * timeMean β 0 p) := by
  have e (t : ℝ) (p : SingleLoop) : (1:ℝ) * pinWord [β*t] p = spin p 0 (β*t) := by simp [pinWord]
  have k : Tame (fun z : SingleLoop × ℝ => 1 * pinWord [β*z.2] z.1) := by
    simp_rw [e];exact clock_signal _
  have i := cut_insert (ν:=ν) _ (cut_preserves ha) (fun t => [β*t]) (fun _ => 1)
    (β:=β) (a:=β*a) (mem_unit_clock.mono fun t ht => by simp [cut_scale hb]; exact clock_duration hb ht) k h u
  simp_rw [e] at i
  exact i

def markedPair (Γ : ℝ) (hb : 0 < β) (w : GridSpace β) (q : ℝ) (v : ℝ × ℝ) :=
  max (-1) (min 1 (profile Γ hb w |β*v.1-β*v.2|)) - q

def pairTerm (Γ : ℝ) (hb : 0 < β) (w : GridSpace β) (q : ℝ) (z : SingleLoop × ℝ × ℝ) :=
  markedPair Γ hb w q z.2 * pinWord [β*z.2.1,β*z.2.2] z.1

theorem pairTerm_tame (hg : 0 ≤ Γ) (hb : 0 < β) (w : GridSpace β) (q : ℝ) :
    Tame (pairTerm Γ hb w q) := by
  have k : Tame (fun z : SingleLoop × ℝ × ℝ => markedPair Γ hb w q z.2) := by
    apply tame_sub _ (tame_const q)
    have c := (profile_cont hg hb w).measurable
    refine ⟨?_,1,?_⟩
    · exact measurable_const.max (measurable_const.min (c.comp (by fun_prop)))
    · intro z
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  unfold pairTerm
  simp only [pinWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact tame_mul k (tame_mul
    (pair_tame (r:=fun z : SingleLoop × ℝ × ℝ => (z.1,z.2.1)) (clock_signal β) (by fun_prop))
    (pair_tame (r:=fun z : SingleLoop × ℝ × ℝ => (z.1,z.2.2)) (clock_signal β) (by fun_prop)))

theorem insert_pair (hg : 0 ≤ Γ) (j : GridGood Γ hb w) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (q : ℝ) (h : Tame W) (u : cutInvariant ν β (β*a) W) :
    cutInvariant ν β (β*a) (fun p => W p * (∫ v, pairTerm Γ hb w q (p,v) ∂clock2)) := by
  apply cut_insert _ ((cut_preserves ha).prod (cut_preserves ha))
    (fun v => [β*v.1,β*v.2]) (markedPair Γ hb w q) _ (pairTerm_tame hg hb w q) h u
  filter_upwards [ae_clock] with v hv
  have b := clock_duration hb hv.1
  have c := clock_duration hb hv.2
  simp only [List.map_cons,List.map_nil,cut_scale hb]
  refine ⟨by simp; exact ⟨b,c⟩,rfl,?_⟩
  change markedPair Γ hb w q (cutAt 1 a v.1,cutAt 1 a v.2) = _
  simp only [markedPair,← cut_scale hb,cut_profile hg j (clock_duration hb ha) b c]

theorem pair_exponent (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : unitProfile Γ hb w =ᵐ[clock2] D) (q y : ℝ) (p : SingleLoop) :
    spinExp β (shiftedMark (β^2/4) 0 D) q y p =
      y * timeMean β 0 p + β^2/2 * (∫ v, pairTerm Γ hb w q (p,v) ∂clock2) := by
  have e := residual_exponent hb d q (y/β) p
  rw [mul_div_cancel₀ _ hb.ne',← mul_assoc,div_mul_cancel₀ _ hb.ne'] at e
  rw [e]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_clock] with v hv
  obtain ⟨b,c⟩ := clock_duration hb hv.1
  obtain ⟨b',c'⟩ := clock_duration hb hv.2
  obtain ⟨l,r⟩ := profile_bound hg j (x:=|β*v.1-β*v.2|)
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  simp [pairTerm,markedPair,pinWord,min_eq_right r,max_eq_right l]

-- REPORTS
end SK
end
end
#check SK.clock_signal
#print axioms SK.clock_signal
#check SK.insert_mean
#print axioms SK.insert_mean
#check SK.pairTerm_tame
#print axioms SK.pairTerm_tame
#check SK.insert_pair
#print axioms SK.insert_pair
#check SK.pair_exponent
#print axioms SK.pair_exponent
