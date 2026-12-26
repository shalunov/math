import IU13BBase
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
§13.B.1, lines 3423–3427. Decoding an arbitrary stream of continuous finite maps.
The fallback applies to the whole output if even one bit fails to stabilize.
The closed-set extensions are explicit bit lookups.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Uniformity Classical
namespace IU13B

/-- Pad the n-bit string in the stem by zeroes. -/
def padded (r : Stream) (n : ℕ) (x : C) (i : ℕ) : Bool :=
  if i < n then bits (r n x) i else false

theorem eval_continuous (n : ℕ) :
    Continuous (fun p : Stream × C => p.1 n p.2) := by
  have ht : Continuous (fun p : Stream × C => p.1 n) :=
    (continuous_apply n).comp continuous_fst
  exact continuous_eval.comp (ht.prodMk continuous_snd)

theorem padded_continuous (n : ℕ) :
    Continuous (fun p : Stream × C => padded p.1 n p.2) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology
    (f := fun v : Fin (2^n) => if i < n then bits v i else false)).comp (eval_continuous n)

/-- An observable condition on a single bit of the input. -/
def Settles (r : Stream) (x : C) (i : ℕ) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, padded r n x i = b

def Stable (r : Stream) (x : C) : Prop := ∀ i, ∃ b, Settles r x i b

def g (r : Stream) (x : C) : C :=
  fun i => decide (Stable r x ∧ Settles r x i true)

theorem settles_iff {r : Stream} {x y : C} :
    (∀ i, Settles r x i (y i)) ↔ Tendsto (fun n => padded r n x) atTop (𝓝 y) := by
  rw [tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure, eventually_atTop, Settles]

theorem stable_iff {r : Stream} {x : C} :
    Stable r x ↔ ∃ y : C, Tendsto (fun n => padded r n x) atTop (𝓝 y) := by
  constructor
  · intro hs
    choose y hy using (show ∀ i, ∃ b, Settles r x i b from hs)
    exact ⟨y, settles_iff.mp hy⟩
  · rintro ⟨y, hy⟩ i
    exact ⟨y i, settles_iff.mpr hy i⟩

theorem g_of_tendsto {r : Stream} {x y : C}
    (hy : Tendsto (fun n => padded r n x) atTop (𝓝 y)) : g r x = y := by
  have hs := stable_iff.mpr ⟨y, hy⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [g, decide_eq_true_eq, hs, true_and]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := settles_iff.mpr hy i
    exact (hN (max M N) (le_max_right _ _)).symm.trans (hM _ (le_max_left _ _))
  · intro he
    exact he ▸ settles_iff.mpr hy i

theorem g_default {r : Stream} {x : C}
    (hf : ¬ ∃ y : C, Tendsto (fun n => padded r n x) atTop (𝓝 y)) :
    g r x = fun _ => false := by
  have hn : ¬ Stable r x := mt stable_iff.mp hf
  funext i
  simp [g, hn]

theorem g_of_eventual {r : Stream} {x y : C}
    (he : ∀ i, ∃ N : ℕ, ∀ n ≥ N, bits (r n x) i = y i) : g r x = y := by
  apply g_of_tendsto
  apply settles_iff.mp
  intro i
  obtain ⟨N, hN⟩ := he i
  refine ⟨max N (i+1), fun n hn => ?_⟩
  obtain ⟨hl, hu⟩ := max_le_iff.mp hn
  exact (ite_eq_left (show i < n from hu)).trans (hN n hl)

theorem settles_measurable (i : ℕ) (b : Bool) :
    Measurable (fun p : Stream × C => Settles p.1 p.2 i b) := by
  unfold Settles
  refine Measurable.exists fun N => Measurable.forall fun n => ?_
  exact Measurable.imp measurable_const
    (((continuous_apply i).comp (padded_continuous n)).measurable.eq_const b)

theorem stable_measurable : Measurable (fun p : Stream × C => Stable p.1 p.2) :=
  Measurable.forall fun i => Measurable.exists (settles_measurable i)

theorem g_measurable : Measurable (fun p : Stream × C => g p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_to_bool
  change MeasurableSet {p : Stream × C | decide (Stable p.1 p.2 ∧ Settles p.1 p.2 i true) = true}
  simp only [decide_eq_true_eq]
  exact (stable_measurable.and (settles_measurable i true)).setOf

/-- From j on, each n-bit observation agrees with all longer observations. -/
def K (r : Stream) (j : ℕ) : Set C :=
  {x | ∀ n ≥ j, ∀ l ≥ n, ∀ i < n, bits (r l x) i = bits (r n x) i}

theorem K_closed (r : Stream) (j : ℕ) : IsClosed (K r j) := by
  simp only [K, Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun v : Fin (2^l) => bits v i)).comp (r l).continuous)
    ((continuous_of_discreteTopology (f := fun v : Fin (2^n) => bits v i)).comp (r n).continuous)

/-- Read each bit from the first term of the chosen tail long enough to contain it. -/
def h (r : Stream) (j : ℕ) (x : C) : C :=
  fun i => bits (r (max j (i+1)) x) i

theorem h_continuous (r : Stream) (j : ℕ) : Continuous (h r j) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun v : Fin (2^(max j (i+1))) => bits v i)).comp
    (r (max j (i+1))).continuous

theorem h_eq_g {r : Stream} {j : ℕ} {x : C} (hx : x ∈ K r j) : h r j x = g r x := by
  symm
  apply g_of_eventual
  intro i
  exact ⟨max j (i+1), fun n hn =>
    hx _ (le_max_left _ _) n hn i (le_max_right j (i+1))⟩

theorem g_continuousOn (r : Stream) (j : ℕ) : ContinuousOn (g r) (K r j) :=
  (h_continuous r j).continuousOn.congr fun _ hx => (h_eq_g hx).symm

theorem K_uniform (r : Stream) (j : ℕ) :
    TendstoUniformlyOn (padded r) (g r) atTop (K r j) := by
  rw [tendstoUniformlyOn_iff_tendsto, Pi.uniformity, tendsto_iInf]
  intro i
  rw [tendsto_comap_iff]
  intro u hu
  change ∀ᶠ p : ℕ × C in atTop ×ˢ 𝓟 (K r j), (g r p.2 i, padded r p.1 p.2 i) ∈ u
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_ge_atTop (max j (i+1))] with n hn
  intro x hx
  refine mem_uniformity_of_eq hu ?_
  rw [← h_eq_g hx, padded, ite_eq_left (show i < n from (max_le_iff.mp hn).2)]
  exact (hx _ (le_max_left _ _) n hn i (le_max_right j (i+1))).symm

end IU13B

