module
public import IU1183Strips
public import IU1183BlendCone
public import IU1183Layers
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
variable {X : Type w} [MetricSpace X]

def RimOver (r : Y × MetricCone E → X) (K : Set X) : Prop :=
  IsClosed K ∧ Continuous r ∧
  (∀ p, p.2.val.1 = 1 → r p ∈ K) ∧
  ∀ x ∈ K, ∃ z : Y × MetricCone E, z.2.val.1 = 1 ∧
    ∀ V ∈ 𝓝 z, ∃ U ∈ 𝓝 x, r ⁻¹' U ⊆ V

omit [NormedSpace ℝ E] in
theorem RimOver.basis {r : Y × MetricCone E → X} {K : Set X} (h : RimOver r K)
    (V : Set (Y × MetricCone E)) (op : IsOpen V)
    (top : ∀ p : Y × MetricCone E, p.2.val.1 = 1 → p ∈ V) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ r ⁻¹' U ⊆ V := by
  refine ⟨interior (r '' Vᶜ)ᶜ,isOpen_interior,?_,fun p hp => ?_⟩
  · intro x hx
    obtain ⟨z,ht,hz⟩ := h.2.2.2 x hx
    obtain ⟨U,hu,e⟩ := hz V (op.mem_nhds (top z ht))
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset hu
    rintro _ hy ⟨p,hp,rfl⟩
    exact hp (e hy)
  · exact Classical.byContradiction fun hn =>
      (show r p ∈ (r '' Vᶜ)ᶜ from interior_subset (show r p ∈ interior (r '' Vᶜ)ᶜ from hp))
        ⟨p,hn,rfl⟩

omit [MetricSpace Y] in
/-- A single strip works on a whole inverse neighborhood, even at
points belonging to all the P n, by saturation at a finite index. -/
theorem common_strip (r : Y × MetricCone E → X)
    (P : ℕ → Set X) (op : ∀ n, IsOpen (P n))
    (nest : ∀ n, closure (P (n+1)) ⊆ P n)
    (u : ℕ → Y × MetricCone E → ℝ) (bu : ∀ n p, u n p ∈ Icc (0:ℝ) 1)
    (off : ∀ n p, r p ∉ P n → u n p = 0) (oneAt : ∀ n p, r p ∈ P (n+1) → u n p = 1)
    (d : Y × MetricCone E → ℝ) (pd : ∀ p, 0 < d p)
    (b : Y × MetricCone E → unitInterval)
    (eb : ∀ p, (b p).val = blend (d (cap p)) (fun n => u n p))
    (x : X) (N : ℕ) :
    ∃ (k : ℕ) (U : Set X), U ∈ 𝓝 x ∧ ∀ p, r p ∈ U → 1 ≤ (N:ℝ)*d (cap p) →
      Band (d (cap p)) k (b p) := by
  rcases layers P op nest x with hx | ⟨k,V,hv,e⟩
  · refine ⟨N,P N,(op N).mem_nhds (hx N),fun p hp hl => ?_⟩
    refine ⟨?_,?_⟩
    · rw [eb]
      exact blend_lower (pd _) (fun n => bu n p) N
        (fun n h => oneAt n p (before P nest N _ hp n h))
    · rw [min_eq_right hl]
      linarith [(b p).property.2,pd (cap p)]
  · refine ⟨k,V,hv,fun p hp _ => ?_⟩
    unfold Band
    rw [eb]
    exact blend_range (pd _) (fun n => bu n p) k (fun n h => oneAt n p ((e _ hp).1 n h))
      (fun n h => off n p ((e _ hp).2 n h))

#print axioms RimOver.basis
#print axioms common_strip
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

