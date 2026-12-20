module
public import SKTicks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

def profile (Γ : ℝ) (hb : 0 < β) (z : GridSpace β) (t : ℝ) : ℝ :=
  ⨅ a : Tick β, readQ z (origin hb) a + 2*Γ*|t-a.val|

variable {z : GridSpace β}

theorem profile_meas (Γ : ℝ) (hb : 0 < β) (t : ℝ) :
    Measurable (fun z => profile Γ hb z t) :=
  Measurable.iInf (fun a => ((read_cont (origin hb) a).add continuous_const).measurable)

theorem profile_upper (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) (t : ℝ) (a : Tick β) :
    profile Γ hb z t ≤ readQ z (origin hb) a + 2*Γ*|t-a.val| := by
  apply ciInf_le _ a
  refine ⟨-1,?_⟩
  rintro _ ⟨b,rfl⟩
  exact (z (origin hb,b)).property.1.trans (le_add_of_nonneg_right (by positivity))

theorem profile_tick (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) (a : Tick β) :
    profile Γ hb z a.val = readQ z (origin hb) a := by
  have : Nonempty (Tick β) := ⟨a⟩
  refine le_antisymm (by simpa using profile_upper hg hb z a.val a) (le_ciInf fun b => ?_)
  have h := hz.lip a b (origin hb)
  rw [hz.sym a, hz.sym b] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

theorem profile_lip (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) (t v : ℝ) :
    |profile Γ hb z t-profile Γ hb z v| ≤ 2*Γ*|t-v| := by
  have : Nonempty (Tick β) := ⟨origin hb⟩
  have one (x y : ℝ) : profile Γ hb z x - 2*Γ*|x-y| ≤ profile Γ hb z y := by
    refine le_ciInf fun a => ?_
    have w := mul_le_mul_of_nonneg_left (abs_sub_le x y a.val) (show 0 ≤ 2*Γ by positivity)
    linarith [profile_upper hg hb z x a]
  have e := one v t
  rw [abs_sub_comm v] at e
  exact abs_le.mpr ⟨by linarith,by linarith [one t v]⟩

theorem profile_cont (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) :
    Continuous (profile Γ hb z) := by
  have l : LipschitzWith ⟨2*Γ,by positivity⟩ (profile Γ hb z) :=
    lipschitzWith_iff_dist_le_mul.mpr (fun x y => by
      rw [Real.dist_eq,Real.dist_eq];exact profile_lip hg hb z x y)
  exact l.continuous

theorem read_tendsto (hz : GridGood Γ hb z) (a b : Tick β) :
    Tendsto (fun m => readQ z (lowerTick hb m b.val) a) atTop (𝓝 (readQ z b a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (lower_tendsto hb b.property.1).sub (tendsto_const_nhds (x := b.val))
  have t := h.abs.const_mul (2*Γ)
  rw [sub_self,abs_zero,mul_zero] at t
  simp only [Real.dist_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => abs_nonneg _) (fun _ => hz.lip _ _ _)

-- REPORTS
end SK
end
end
#check SK.profile_meas
#print axioms SK.profile_meas
#check SK.profile_upper
#print axioms SK.profile_upper
#check SK.profile_tick
#print axioms SK.profile_tick
#check SK.profile_lip
#print axioms SK.profile_lip
#check SK.profile_cont
#print axioms SK.profile_cont
#check SK.read_tendsto
#print axioms SK.read_tendsto
