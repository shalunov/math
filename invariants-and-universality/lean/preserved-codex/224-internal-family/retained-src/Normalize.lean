import Compact
import Supports
import Insertion
import Mathlib.Order.Filter.CountableInter

namespace RMatching
open Equiv Set Filter
variable {I J D Ω : Type*} {H : Subgroup (Perm J)} {R : D → D → Prop}

abbrev Orbit (H : Subgroup (Perm J)) (D : Type*) := Quotient (orbitSetoid H D)
def orb (H : Subgroup (Perm J)) (y : J → D) : Orbit H D := Quotient.mk _ y

def Normal (R : D → D → Prop) (F : J → Finset I) (X : I → D) (q : Orbit H D)
    (y : J → D) := orb H y = q ∧ Function.Injective y ∧ Realizes R X y F

def OnStage (H : Subgroup (Perm J)) (S L : Set J) (y z : J → D) :=
  ∃ h : H, ∀ j ∈ S, j ∈ L → z (h.val j) = y j

theorem pattern_countable [Countable I] (s : Stages H) (n : ℕ) :
    (range fun F : J → Finset I => {E | OnStage H (s.seq n) univ F E}).Countable := by
  let C := fun f : s.seq n → Finset I =>
    {E : J → Finset I | ∃ h : H, ∀ j : s.seq n, E (h.val j.val) = f j}
  apply (countable_range C).mono
  rintro _ ⟨F, rfl⟩
  refine ⟨fun j => F j.val, ?_⟩
  ext E
  exact ⟨fun ⟨h, e⟩ => ⟨h, fun j hj _ => e ⟨j, hj⟩⟩,
    fun ⟨h, e⟩ => ⟨h, fun j => e j.val j.property trivial⟩⟩

theorem compare_stage (s : Stages H) {n : ℕ} {L : Set J} {a y z : J → D}
    (stable : ∀ h : H, ∀ j ∈ L, h.val j ∈ L)
    (ey : OnStage H (s.seq n) L a y) (ez : OnStage H (s.seq n) L a z) :
    OnStage H (s.seq n) L y z := by
  obtain ⟨h, he⟩ := ey
  obtain ⟨k, ke⟩ := ez
  refine ⟨k * h⁻¹, fun j hj jl => ?_⟩
  have e := (ke _ (s.stable n h⁻¹ j hj) (stable h⁻¹ j jl)).trans
    (he _ (s.stable n h⁻¹ j hj) (stable h⁻¹ j jl)).symm
  exact e.trans (congrArg y (h.val.apply_symm_apply j))

variable [TopologicalSpace J] [DiscreteTopology J]

theorem normalize (c : CompactTarget H) (s : Stages H) {F E : J → Finset I}
    {X : I → D} {q : Orbit H D} {y : J → D} (ny : Normal R E X q y)
    (a : ∀ n, OnStage H (s.seq n) univ F E) :
    ∃ h : H, Normal R F X q (y ∘ h.val) := by
  obtain ⟨h, he⟩ := align_all c s (P := fun j k => E k = F j) fun n => by
    obtain ⟨k, hk⟩ := a n
    exact ⟨k, fun j hj => hk j hj trivial⟩
  refine ⟨h, Eq.trans (Quotient.sound (s := orbitSetoid H D) ?_) ny.1,
    ny.2.1.comp h.val.injective, fun i j => ?_⟩
  · exact ⟨h, fun _ => rfl⟩
  · rw [← he j]
    exact ny.2.2 i _

theorem realized_pattern [Countable J] (c : CompactTarget H) {l : Filter Ω} [l.NeBot]
    (X : Ω → I → D) (q : Ω → Orbit H D) (A : ℕ → J → Finset I)
    (full : ∀ᶠ w in l, ∃ E, Separated E ∧ (∃ y, Normal R E (X w) (q w) y) ∧
      ∀ n, OnStage H ((stages c).seq n) univ (A n) E) :
    ∃ F, Separated F ∧ ∀ᶠ w in l, ∃ z, Normal R F (X w) (q w) z := by
  obtain ⟨_, F, sep, _, af⟩ := full.exists
  refine ⟨F, sep, full.mono ?_⟩
  rintro w ⟨E, _, ⟨y, ny⟩, ae⟩
  obtain ⟨h, nh⟩ := normalize c (stages c) ny fun n =>
    compare_stage (stages c) (fun _ _ _ => trivial) (af n) (ae n)
  exact ⟨_, nh⟩

end RMatching
