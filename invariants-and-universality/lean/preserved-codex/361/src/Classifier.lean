import Unfolding
import BorelDepth

namespace SingleRows
open FirstOrder
variable {L : Language.{0,0}} {X : Type*} [MeasurableSpace X]
  (ξ : Ordinal.{0}) (hc : (Set.Iic ξ).Countable)

@[instance_reducible]
noncomputable def classifier (M : L.Structure ℕ) : (treeLang ℕ (Test L)).Structure ℕ :=
  treeModel (colors ξ (depth_colors hc).choose M)

theorem classifier_reading {M : X → L.Structure ℕ} (m : Reading M) :
    Reading (fun x => classifier ξ hc (M x)) :=
  tree_reading (F := fun x => colors ξ (depth_colors hc).choose (M x))
    fun s j => (MeasurableSet.const _).inter (label_borel m (entries s) j)

theorem classifies (M N : L.Structure ℕ) :
    Nonempty (Iso (classifier ξ hc M) (classifier ξ hc N)) ↔ Agree M N ξ [] := by
  unfold classifier
  rw [tree_iff]
  exact ⟨readback (depth_colors hc).choose_spec, fun h => h.unfold _⟩

/-- Equality of empty-tuple types as a relation on the space of all readings. -/
def typeEq (L : Language.{0,0}) (ξ : Ordinal.{0}) (a b : Table L) : Prop :=
  Agree ((tables L).symm a) ((tables L).symm b) ξ []

include hc in
theorem typeEq_equivalence : Equivalence (typeEq L ξ) := by
  let F := fun a : Table L => classifier ξ hc ((tables L).symm a)
  have iso (a b : Table L) := classifies ξ hc ((tables L).symm a) ((tables L).symm b)
  constructor
  · intro a
    exact (iso a a).mp ⟨@Language.Equiv.refl _ ℕ (F a)⟩
  · intro a b ha
    obtain ⟨e⟩ := (iso a b).mpr ha
    exact (iso b a).mp ⟨@Language.Equiv.symm _ ℕ ℕ (F a) (F b) e⟩
  · intro a b c ha hb
    obtain ⟨e⟩ := (iso a b).mpr ha
    obtain ⟨f⟩ := (iso b c).mpr hb
    exact (iso a c).mp ⟨@Language.Equiv.comp _ ℕ ℕ (F a) (F b) ℕ (F c) f e⟩

variable [∀ k, Countable (L.Functions k)] [∀ k, Countable (L.Relations k)]

include hc in
/-- The Borel relation is classifiable by a Borel observation into one
countable language on ℕ. -/
theorem fixed_depth :
    MeasurableSet {p : Table L × Table L | typeEq L ξ p.1 p.2} ∧
    ∃ F : Table L → (treeLang ℕ (Test L)).Structure ℕ, Reading F ∧
      ∀ a b, typeEq L ξ a b ↔ Nonempty (Iso (F a) (F b)) := by
  exact ⟨tables_agree_borel ξ hc [],fun a => classifier ξ hc ((tables L).symm a),
    classifier_reading ξ hc (read_table measurable_id),fun _ _ => (classifies ξ hc _ _).symm⟩

end SingleRows
