import HostCategory
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Log

/-!
Compact lower bound for Theorem 17.10.1. We retain the binary grids of the
printed proof as finite groups, with the first-difference product metric.
The varying blocks suffice for the lower bound on the joint number.
-/

namespace IU17101

open scoped Cardinal Topology
open Filter

namespace BinaryGrid

abbrev Bit := Multiplicative (ZMod 2)
abbrev Block (m : ℕ) := Fin m → Bit
abbrev Grid (f : ℕ → ℕ) := ∀ n, Block (f n)

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩
attribute [local instance] PiNat.metricSpace

theorem block_card (m : ℕ) : Fintype.card (Block m) = 2 ^ m := by
  simp [Block, Bit, ZMod.card]

/-- The distance depends only on the set of coordinates at which the points differ. -/
private theorem dist_congr {f : ℕ → ℕ} {x y u v : Grid f}
    (h : ∀ i, x i = y i ↔ u i = v i) : dist x y = dist u v := by
  by_cases hxy : x = y
  · have huv : u = v := funext fun i => (h i).mp (congrFun hxy i)
    simp [hxy, huv]
  have huv : u ≠ v := fun he => hxy (funext fun i => (h i).mpr (congrFun he i))
  rw [PiNat.dist_eq_of_ne hxy, PiNat.dist_eq_of_ne huv]
  congr 1
  apply le_antisymm
  · by_contra! hlt
    exact PiNat.apply_firstDiff_ne huv ((h _).mp (PiNat.apply_eq_of_lt_firstDiff hlt))
  · by_contra! hlt
    exact PiNat.apply_firstDiff_ne hxy ((h _).mpr (PiNat.apply_eq_of_lt_firstDiff hlt))

/-- A compact group in the metric category. The distance is the largest
dyadic weight of any block at which its two arguments differ. -/
noncomputable def guest (f : ℕ → ℕ) : MG where
  carrier := Grid f
  grp := inferInstance
  met := PiNat.metricSpace
  eligible := by
    refine ⟨inferInstance, inferInstance, inferInstance, PiNat.dist_le_one, ?_, ?_⟩
    · intro a x y
      apply dist_congr
      intro i
      simp
    · intro a x y
      apply dist_congr
      intro i
      simp

theorem compact_guest (f : ℕ → ℕ) : CompactSpace (guest f) := by
  change CompactSpace (Grid f)
  infer_instance

/-- Vary only block `n`. -/
def point (f : ℕ → ℕ) (n : ℕ) (x : Block (f n)) : Grid f :=
  Function.update (1 : Grid f) n x

theorem point_near (f : ℕ → ℕ) (n : ℕ) (x : Block (f n)) :
    dist (point f n x) 1 ≤ (1 / 2 : ℝ) ^ n := by
  apply PiNat.mem_cylinder_iff_dist_le.mp
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  exact Function.update_of_ne hi.ne _ _

theorem point_separated (f : ℕ → ℕ) (n : ℕ) (x y : Block (f n))
    (h : dist (point f n x) (point f n y) < (1 / 2 : ℝ) ^ n) : x = y := by
  simpa only [point, Function.update_self] using PiNat.apply_eq_of_dist_lt h le_rfl

/-- At each positive scale a finite half-scale cover bounds the size of any
separated finite grid in the compact set. -/
theorem packing_bound {X : Type} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (r : ℝ) (hr : 0 < r) :
    ∃ m : ℕ, ∀ (A : Type) [Fintype A] (u : A → X), (∀ a, u a ∈ K) →
      (∀ a b, dist (u a) (u b) < r → a = b) → Fintype.card A ≤ m := by
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (half_pos hr)
  let _ := hs.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro A _ u hu sep
  have hnear (a : A) : ∃ c : s, dist (u a) c.val < r / 2 := by
    obtain ⟨z, hz, he⟩ := Set.mem_iUnion₂.mp (hcover (hu a))
    exact ⟨⟨z, hz⟩, Metric.mem_ball.mp he⟩
  choose c hc using hnear
  apply Fintype.card_le_of_injective c
  intro a b hab
  apply sep
  calc
    dist (u a) (u b) ≤ dist (u a) (c a).val + dist (u b) (c a).val :=
      dist_triangle_right _ _ _
    _ < r / 2 + r / 2 := add_lt_add (hc a) (by rw [hab]; exact hc b)
    _ = r := add_halves _

/-- One compact neighborhood of the identity gives one eventual bound on
all the grids received by this host. The bound depends only on the host. -/
theorem profile (H : MG) {K : Set H} (hK : IsCompact K) (h1 : K ∈ 𝓝 (1 : H)) :
    ∃ g : ℕ → ℕ, ∀ f : ℕ → ℕ, Receives H (guest f) → ∀ᶠ n in atTop, f n ≤ g n := by
  choose m hm using fun n : ℕ =>
    packing_bound hK ((1 / 2 : ℝ) ^ n) (pow_pos one_half_pos n)
  refine ⟨fun n => Nat.log 2 (m n), ?_⟩
  intro f hrec
  change ∃ e : Grid f →* H, Isometry e at hrec
  obtain ⟨e, he⟩ := hrec
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (one_half_pos.le : (0 : ℝ) ≤ 1 / 2) one_half_lt_one
  refine (ht.eventually_lt_const hε).mono fun n hn => ?_
  apply Nat.le_log_of_pow_le (by decide)
  rw [← block_card]
  apply hm n _ (fun x => e (point f n x))
  · intro x
    apply hsub
    rw [Metric.mem_ball, ← map_one e, he.dist_eq]
    exact (point_near f n x).trans_lt hn
  · intro x y h
    rw [he.dist_eq] at h
    exact point_separated f n x y h

theorem local_profile (H : MG) :
    ∃ g : ℕ → ℕ, ∀ f : ℕ → ℕ, Receives H (guest f) → ∀ᶠ n in atTop, f n ≤ g n := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : H)
  exact profile H hK h1

end BinaryGrid

/-- A covering family of compact hosts yields a dominating family no larger
than the host index set. Embeddings run from each binary grid to its host. -/
theorem compact_lower {I : Type} (H : I → MG) (hc : ∀ i, CompactSpace (H i))
    (hcov : ∀ G : MG, CompactSpace G → ∃ i, Receives (H i) G) :
    ∃ D : Set (ℕ → ℕ), #D ≤ #I ∧ Dominates D := by
  have profiles (i : I) :
      ∃ g : ℕ → ℕ, ∀ f : ℕ → ℕ, Receives (H i) (BinaryGrid.guest f) →
        ∀ᶠ n in atTop, f n ≤ g n := by
    let _ := hc i
    exact BinaryGrid.profile (H i) isCompact_univ Filter.univ_mem
  choose g hg using profiles
  refine ⟨Set.range g, Cardinal.mk_range_le, ?_⟩
  intro f
  obtain ⟨i, hi⟩ := hcov (BinaryGrid.guest f) (BinaryGrid.compact_guest f)
  exact ⟨g i, Set.mem_range_self i, hg i f hi⟩

end IU17101
