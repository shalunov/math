import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.Regular
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic

open Filter Set

namespace LS

abbrev X (J : Type) := J × ℕ → ℕ → ZMod 2

variable {J : Type}

def P (x y : X J) : Prop := ∀ j, ∀ᶠ m in atTop, x (j,m) = y (j,m)

def Conclusion {Y : Type*} [TopologicalSpace Y] (f : X J → Y) : Prop :=
  ∃ g : X J → X J, Continuous g ∧ Function.Injective g ∧
    (∀ x y, P (g x) (g y) ↔ P x y) ∧
    ((∃ y, ∀ z ∈ Set.range g, f z = y) ∨
      (ContinuousOn f (Set.range g) ∧ Set.InjOn f (Set.range g)))

def H (D : Finset (J × ℕ)) : AddSubgroup (X J) where
  carrier := {x | ∀ c ∉ D, x c = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb c hc
    simp [ha c hc, hb c hc]
  neg_mem' := by
    intro a ha c hc
    simp [ha c hc]

@[simp] theorem mem_H {D : Finset (J × ℕ)} {x : X J} :
    x ∈ H D ↔ ∀ c ∉ D, x c = 0 := Iff.rfl

theorem H_mono {D E : Finset (J × ℕ)} (h : D ⊆ E) : H D ≤ H E :=
  fun _ hx c hc => hx c (fun hd => hc (h hd))

theorem H_closed (D : Finset (J × ℕ)) : IsClosed (H D : Set (X J)) := by
  have h : (H D : Set (X J)) = ⋂ c, ⋂ (_ : c ∉ D), {x : X J | x c = 0} := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply c) continuous_const

instance (D : Finset (J × ℕ)) : CompactSpace (H D) :=
  isCompact_iff_compactSpace.mp (H_closed D).isCompact

noncomputable def block (j : J) (m n : ℕ) : Finset (J × ℕ) := by
  classical
  exact (Finset.Ico m n).image (fun r => (j,r))

@[simp] theorem mem_block {j : J} {m n : ℕ} {d : J × ℕ} :
    d ∈ block j m n ↔ d.1 = j ∧ m ≤ d.2 ∧ d.2 < n := by
  classical
  rcases d with ⟨k,r⟩
  simp [block, eq_comm, and_comm]

theorem bit_ne_eq {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  exact (show ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b by decide) a b ha hb

end LS
