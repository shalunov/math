module
public import IU1183Clipped
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cap (p : Y × MetricCone E) := (p.1, ceiling p.2)

def Band (d : ℝ) (k : ℕ) (t : unitInterval) : Prop :=
  min ((k:ℝ)*d) 1 ≤ t.val ∧ t.val ≤ min ((k:ℝ)*d) 1 + 2*d

/-- A single neighborhood of each upper point controls *all* strips,
and sufficiently late strips there have reached the endpoint. -/
theorem strips (R : Set ((Y × MetricCone E) × (Y × MetricCone E)))
    (hR : ∀ x, R ∈ 𝓝 (x,x))
    (f : (Y × MetricCone E) × unitInterval → Y × MetricCone E) (cf : Continuous f) :
    let A := Y × MetricCone E
    ∃ d : A → ℝ, Continuous d ∧ (∀ z, 0 < d z) ∧
      ∀ z : A, z.2.val.1 = 1 → ∃ (V : Set A) (N : ℕ), V ∈ 𝓝 z ∧
        (∀ p ∈ V, 1 ≤ (N:ℝ) * d (cap p)) ∧
        ∀ k : ℕ, ∀ p ∈ V, ∀ q ∈ V, ∀ t w, Band (d (cap p)) k t →
          Band (d (cap q)) k w → (f (p,t),f (q,w)) ∈ R := by
  obtain ⟨d,cd,pd,h⟩ := segment_control R hR f cf
  refine ⟨d,cd,pd,fun z hz => ?_⟩
  let D := d ∘ cap
  have cp : ContinuousAt D z :=
    cd.continuousAt.comp (continuousAt_ceiling z (by rw [hz]; norm_num))
  have cz : cap z = z := Prod.ext rfl (point_eq ⟨zero_le_one,le_rfl⟩ hz.symm)
  have ez : D z = d z := congrArg d cz
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / D z)
  have late : ∀ᶠ p in 𝓝 z, 1 < (N:ℝ) * D p :=
    (continuousAt_const.mul cp).eventually (lt_mem_nhds ((div_lt_iff₀ (pd _)).mp hN))
  let V := ball z (d z) ∩ ({p | 1 < (N:ℝ)*D p} ∩
    {p | D p < 2*D z ∧ ∀ k : ℕ, |min ((k:ℝ)*D z) 1 - min ((k:ℝ)*D p) 1| < D z})
  have hv : V ∈ 𝓝 z :=
    inter_mem (ball_mem_nhds z (pd z)) (inter_mem late (clipped (pd _) cp))
  refine ⟨V,N,hv,fun _ hp => le_of_lt hp.2.1,?_⟩
  intro k p hp q hq t w ht hw
  let s : unitInterval := ⟨min ((k:ℝ)*D z) 1,
    le_min (mul_nonneg (by positivity) (pd _).le) zero_le_one,min_le_right _ _⟩
  have near (x : Y × MetricCone E) (hx : x ∈ V) (b : unitInterval)
      (hb : Band (d (cap x)) k b) : |s.val-b.val| < 6*d z := by
    have a : D x < 2*D z := hx.2.2.1
    have c : |s.val - min ((k:ℝ)*D x) 1| < D z := hx.2.2.2 k
    have l : min ((k:ℝ)*D x) 1 ≤ b.val := hb.1
    have u : b.val ≤ min ((k:ℝ)*D x) 1 + 2*D x := hb.2
    rw [abs_lt] at c ⊢
    constructor <;> linarith [pd z]
  exact h z p q s t w (by rw [dist_comm]; exact hp.1) (by rw [dist_comm]; exact hq.1)
    (near p hp t ht) (near q hq w hw)

#print axioms strips
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

