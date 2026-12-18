module

public import PhysicalTwoCrop
public import Paper3.ActiveSites
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels Paper3.Cut
variable {n : ℕ}

def bareFeatureMean (p : ℕ) (L : ℝ) (ω : Paths n) : EuclideanSpace ℝ (Word n p) :=
  L⁻¹ • ∫ t in Set.Icc (0:ℝ) L, FrozenUpper.physical_feature p (state ω t)

theorem bareFeatureMean_meas (p : ℕ) (L : ℝ) :
    Measurable (bareFeatureMean (n:=n) p L) := by
  have hm : Measurable (fun z : Paths n × ℝ => FrozenUpper.physical_feature p (state z.1 z.2)) :=
    (measurable_of_countable (FrozenUpper.physical_feature (n:=n) p)).comp measurable_state
  unfold bareFeatureMean
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable.const_smul (L⁻¹)

def warmFeatureCrop (p : ℕ) (L α e : ℝ) : Set (Paths n) :=
  {ω | (active ω:ℝ) ≤ (n:ℝ)*α ∧ 1-‖bareFeatureMean p L ω‖^2 ≤ e}

theorem warmFeatureCrop_meas (p : ℕ) (L α e : ℝ) :
    MeasurableSet (warmFeatureCrop (n:=n) p L α e) := by
  apply MeasurableSet.inter
  · exact measurableSet_le ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (active_meas n)) measurable_const
  · exact measurableSet_le (measurable_const.sub ((bareFeatureMean_meas p L).norm.pow_const 2)) measurable_const

theorem featureMean_pack (q : Profile n) (x : Spin n) (w : Slots q → ℝ) (p : ℕ) (L : ℝ) :
    bareFeatureMean p L (pack x q (nest q w)) = openFeatureMean p L (twice q) x w := by
  unfold bareFeatureMean openFeatureMean
  simp_rw [actual_pack_state]

theorem active_pack (q : Profile n) (x : Spin n) (w : Slots q → ℝ) :
    active (pack x q (nest q w)) = activeCount (twice q) := by
  unfold active activeCount
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change (0 < q i) ↔ 0 < 2*q i
  omega

/-- The shorter-circle restriction is literally the same physical feature and jumping-site
    test on the original bareN loop. The inclusion is a.e. because raw records outside clock
    support need not represent physical loops. -/
theorem original_two_hits_shorter (hn : 0<n) (p : ℕ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 < δ) (α η : ℝ) (hη : η ≤ 1) :
    ∀ᵐ ω ∂bareN n (2*δ) Γ, ω ∈ frozenManyEvent p δ α η 1 →
      ω ∈ warmFeatureCrop p (2*δ) (2*α) (2*η-η^2) := by
  filter_upwards [bareN_validClock n (T:=2*δ) (Γ:=Γ) (by positivity) hΓ] with ω hw
  intro he
  let q : Profile n := fun i => (ω i).2.1
  let x : Spin n := fun i => (ω i).1
  let w := rawSlots q ω
  have hp : pack x q (nest q w) = ω := reconstruct_clock hw
  have he' : pack x q (nest q w) ∈ frozenManyEvent p δ α η 1 := hp.symm ▸ he
  have hmask := (pack_mem_frozenMany q x w p δ α η 1).mp he'
  have hh := two_mask_good_crop p hδ α η hη hn (twice q) x w hmask
  rw [← hp]
  unfold warmFeatureCrop
  simp only [Set.mem_ofPred_eq,active_pack,featureMean_pack]
  exact hh

#print axioms warmFeatureCrop_meas
#print axioms original_two_hits_shorter
end Paper3.OpenGlue

