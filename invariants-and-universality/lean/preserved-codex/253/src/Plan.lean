import Base

open Set Function Filter
open scoped Topology

namespace LS

variable {J : Type} {Y : Type*}

def Covers (s : Finset (X J)) (W U : Set (X J)) : Prop :=
  ∀ z ∈ s, ∀ a ∈ W, a + z ∈ U

def Patch {α : Type*} [TopologicalSpace α] (U : Set α) : Prop := IsOpen U ∧ U.Nonempty

def Split (f : X J → Y) (p : Prop) (s : Finset (X J)) (W : Set (X J))
    (D : Finset (J × ℕ)) : Prop :=
  ∃ h : H D, h.val ≠ 0 ∧ ∃ V, Patch V ∧ V ⊆ W ∧ (∀ a ∈ V, a + h.val ∈ W) ∧
    (p → ∀ z ∈ s, ∀ a ∈ V, f (a + z + h.val) = f (a + z)) ∧
    (¬p → ∀ z ∈ s, ∀ a ∈ V, ∀ b ∈ V, f (a + z + h.val) ≠ f (b + z))

structure Plan (f : X J → Y) (p : Prop) where
  U : Set (X J)
  patch : Patch U
  col : Finset J → Set (X J)
  cell : Finset (J × ℕ) → Set (X J)
  allocCol : ∀ (s : Finset (X J)) (W : Set (X J)) (K : Finset J),
    s.Nonempty → Patch W → Covers s W U → (Finite J → K = ∅) →
    ∃ A, Disjoint A K ∧ ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (col A)
  allocCell : ∀ (s : Finset (X J)) (W : Set (X J)) (A : Finset J) (K : Finset (J × ℕ)),
    s.Nonempty → Patch W → Covers s W (col A) →
    ∃ D, Disjoint D K ∧ (∀ d ∈ D, d.1 ∈ A) ∧ ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (cell D)
  split : ∀ (s : Finset (X J)) (W : Set (X J)) (D : Finset (J × ℕ)),
    s.Nonempty → Patch W → Covers s W (cell D) → Split f p s W D

/-- A single nonzero bit escaping to infinity in one cell. -/
theorem small_nonzero {D : Finset (J × ℕ)} (hD : D.Nonempty) :
    ∃ᶠ h : H D in 𝓝 0, h.val ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := hD
  let u (n : ℕ) : H D := ⟨fun c k => if c = d ∧ k = n then 1 else 0, by
    intro c hc
    funext k
    simp [show c ≠ d from fun he => hc (he ▸ hd)]⟩
  have ht : Tendsto u atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    refine tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mpr fun k => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [u, hn.ne]
  apply ht.frequently
  refine Frequently.of_forall fun n he => ?_
  have hh := congrFun (congrFun he d) n
  simp [u] at hh

end LS
