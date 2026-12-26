import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Polish

/-! §9.3.1, orbit arm. A local orbit closure contained in the orbit
gives a countable closed cover by translating along a dense sequence. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace

universe u w

def orbitRel (G : Type w) [Group G] {X : Type u} [MulAction G X] : Setoid X :=
  ⟨fun x y => ∃ g : G, g • x = y, by
    constructor
    · exact fun x => ⟨1, one_smul G x⟩
    · rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, inv_smul_smul g x⟩
    · rintro x _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨k * g, mul_smul k g x⟩⟩

def AdmitsTSI (G : Type w) [Group G] [t : TopologicalSpace G] : Prop :=
  ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
    (∀ a b c : G, m.dist (a * b) (a * c) = m.dist b c) ∧
    (∀ a b c : G, m.dist (b * a) (c * a) = m.dist b c)

def GBounded (G : Type w) [Group G] [TopologicalSpace G]
    (X : Type u) [MeasurableSpace X] [MulAction G X] : Prop :=
  ∃ t : TopologicalSpace X, @PolishSpace X t ∧ @BorelSpace X t ‹MeasurableSpace X› ∧
    @ContinuousSMul G X _ ‹TopologicalSpace G› t ∧
    ∀ x : X, ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      closure ((fun g : G => g • x) '' V) ⊆ {y | orbitRel G x y}

def IsFσ {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

theorem orbit_fsigma {G : Type w} {X : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X]
    (h : ∀ x : X, ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      closure ((fun g : G => g • x) '' V) ⊆ {y | orbitRel G x y}) (x : X) :
    IsFσ {y | orbitRel G x y} := by
  obtain ⟨V, ho, h1, hV⟩ := h x
  let C := closure ((fun g : G => g • x) '' V)
  let d := denseSeq G
  let F (n : ℕ) := (fun y : X => (d n)⁻¹ • y) ⁻¹' C
  refine ⟨F, fun n => isClosed_closure.preimage (continuous_const_smul (d n)⁻¹), ?_⟩
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨g, rfl⟩
    have hU : IsOpen ((fun a : G => a⁻¹ * g) ⁻¹' V) :=
      ho.preimage (continuous_id.inv.mul continuous_const)
    have hg : g ∈ (fun a : G => a⁻¹ * g) ⁻¹' V := by
      change g⁻¹ * g ∈ V
      rw [inv_mul_cancel]
      exact h1
    obtain ⟨n, hn⟩ := (denseRange_denseSeq G).exists_mem_open hU ⟨g, hg⟩
    exact ⟨n, subset_closure ⟨(d n)⁻¹ * g, hn, mul_smul _ _ x⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨g, hg⟩ := hV (show (d n)⁻¹ • y ∈ C from hn)
    exact ⟨d n * g, (mul_smul _ _ _).trans (eq_inv_smul_iff.mp hg)⟩

end InvariantsUniversality.ProductsAndOrbit931
