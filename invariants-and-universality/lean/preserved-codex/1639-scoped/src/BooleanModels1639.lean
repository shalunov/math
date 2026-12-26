import GuestCode1639
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.CompleteLattice

/-! §16.3.9. Satisfaction on Boolean-valued guest and variety codes.
The tester works on arbitrary Boolean entries. Both its finite evaluations
and the quantification over all equations commute with complete embeddings. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open IU.Root.Ch17.JointGroups.Boundary IU.Root.Packing
universe u v w
namespace IU1639

variable {κ : Cardinal.{u}} {B : Type v} {C : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

def bit (B : Type v) [CompleteBooleanAlgebra B] (p : Prop) : B := by
  classical
  exact if p then ⊤ else ⊥

theorem bit_pos {p : Prop} (hp : p) : bit B p = ⊤ := ite_eq_left hp
theorem bit_neg {p : Prop} (hp : ¬ p) : bit B p = ⊥ := ite_eq_right hp

/-- The checked inclusion of ordinary truth values. -/
def bitHom (B : Type v) [CompleteBooleanAlgebra B] : CompleteLatticeHom Prop B where
  toFun := bit B
  map_sSup' s := by
    rw [sSup_Prop_eq]
    by_cases h : ∃ p ∈ s, p
    · rw [bit_pos h]
      obtain ⟨p, hp, ht⟩ := h
      exact Eq.symm <| top_unique ((bit_pos ht).ge.trans (le_sSup (Set.mem_image_of_mem (bit B) hp)))
    · rw [bit_neg h]
      refine (bot_unique (sSup_le ?_)).symm
      rintro _ ⟨p, hp, rfl⟩
      exact (bit_neg (fun ht => h ⟨p, hp, ht⟩)).le
  map_sInf' s := by
    rw [sInf_Prop_eq]
    by_cases h : ∀ p ∈ s, p
    · rw [bit_pos h]
      refine (top_unique (le_sInf ?_)).symm
      rintro _ ⟨p, hp, rfl⟩
      exact (bit_pos (h p hp)).ge
    · rw [bit_neg h]
      push Not at h
      obtain ⟨p, hp, ht⟩ := h
      exact Eq.symm <| bot_unique ((sInf_le (Set.mem_image_of_mem (bit B) hp)).trans (bit_neg ht).le)

theorem map_bit (h : CompleteLatticeHom B C) (p : Prop) : h (bit B p) = bit C p := by
  by_cases hp : p
  · rw [bit_pos hp, bit_pos hp, map_top]
  · rw [bit_neg hp, bit_neg hp, map_bot]

def wordTruth (M : Slot κ × Slot κ × Slot κ → B) {n : ℕ} (x : Fin n → Slot κ) :
    GroupWord → Slot κ → B
  | .one, z => M (z,z,z)
  | .var i, z => ⨆ hi : i < n, bit B (z = x ⟨i,hi⟩)
  | .inv p, z => ⨆ a, wordTruth M x p a ⊓ (⨆ e, M (e,e,e) ⊓ M (a,z,e))
  | .mul p q, z => ⨆ a, wordTruth M x p a ⊓ (⨆ b, wordTruth M x q b ⊓ M (a,b,z))

/-- The equation code, domain and product graph can each be new at a stage. -/
def modelsTruth (R : ℕ → B) (D : Slot κ → B) (M : Slot κ × Slot κ × Slot κ → B) : B :=
  ⨅ e, R (equationCode e) ⇨ (⨅ x : Fin (equationArity e) → Slot κ,
    (⨅ i, D (x i)) ⇨ (⨆ z, wordTruth M x e.1 z ⊓ wordTruth M x e.2 z))

theorem map_wordTruth (h : CompleteLatticeHom B C) (M : Slot κ × Slot κ × Slot κ → B)
    {n : ℕ} (x : Fin n → Slot κ) (p : GroupWord) (z : Slot κ) :
    h (wordTruth M x p z) = wordTruth (h ∘ M) x p z := by
  induction p generalizing z with
  | one => rfl
  | var i => simp only [wordTruth, map_iSup, map_bit]
  | inv p ih => simp only [wordTruth, map_iSup, map_inf, ih, Function.comp_apply]
  | mul p q ihp ihq =>
    simp only [wordTruth, map_iSup, map_inf, ihp, ihq, Function.comp_apply]

/-- Stage absoluteness for arbitrary Boolean codes. -/
theorem map_modelsTruth (h : CompleteLatticeHom B C)
    (R : ℕ → B) (D : Slot κ → B) (M : Slot κ × Slot κ × Slot κ → B) :
    h (modelsTruth R D M) = modelsTruth (h ∘ R) (h ∘ D) (h ∘ M) := by
  simp only [modelsTruth, himp_eq, map_sup, map_compl', map_iSup, map_iInf, map_inf,
    map_wordTruth, Function.comp_apply]

/-- On a complete embedding, truth below every stage condition is preserved
and reflected. This includes the case where a name is only locally typed. -/
theorem modelsTruth_condition (h : CompleteLatticeHom B C) (hi : Function.Injective h)
    (R : ℕ → B) (D : Slot κ → B) (M : Slot κ × Slot κ × Slot κ → B) (p : B) :
    h p ≤ modelsTruth (h ∘ R) (h ∘ D) (h ∘ M) ↔ p ≤ modelsTruth R D M := by
  rw [← map_modelsTruth, ← inf_eq_left, ← map_inf, hi.eq_iff, inf_eq_left]

theorem wordTruth_prop (A : GuestCode κ) {n : ℕ} (x : Fin n → Slot κ)
    (p : GroupWord) (z : Slot κ) :
    wordTruth A.2 x p z = readWord A x p z := by
  have hb (r : Prop) : bit Prop r = r := by
    by_cases hr : r
    · exact (bit_pos hr).trans (propext (iff_of_true trivial hr))
    · exact (bit_neg hr).trans (propext (iff_of_false id hr))
  induction p generalizing z with
  | one => rfl
  | var i => simp only [wordTruth, readWord, iSup_Prop_eq, hb]
  | inv p ih => simp only [wordTruth, readWord, iSup_Prop_eq, ih]; rfl
  | mul p q ihp ihq => simp only [wordTruth, readWord, iSup_Prop_eq, ihp, ihq]; rfl

theorem modelsTruth_prop (R : Set ℕ) (A : GuestCode κ) :
    modelsTruth R A.1 A.2 = codedModels R A := by
  simp only [modelsTruth, codedModels, wordTruth_prop, iInf_Prop_eq, iSup_Prop_eq]
  rfl

/-- For a ground guest and a ground identity set the Boolean test gives the
ordinary group satisfaction predicate, interpreted as a checked truth value. -/
theorem modelsTruth_ground (B : Type v) [CompleteBooleanAlgebra B]
    (E : Set (GroupWord × GroupWord)) {G : Type u} [Group G] (s : G ↪ Slot κ) :
    modelsTruth (bit B ∘ encode E) (bit B ∘ (guestCode s).1) (bit B ∘ (guestCode s).2) =
      bit B (GroupModels E G) := by
  have h := map_modelsTruth (bitHom B) (encode E) (guestCode s).1 (guestCode s).2
  rw [modelsTruth_prop, propext (codedModels_iff E s)] at h
  exact h.symm

theorem modelsTruth_ground_top (B : Type v) [CompleteBooleanAlgebra B] [Nontrivial B]
    (E : Set (GroupWord × GroupWord)) {G : Type u} [Group G] (s : G ↪ Slot κ) :
    modelsTruth (bit B ∘ encode E) (bit B ∘ (guestCode s).1) (bit B ∘ (guestCode s).2) =
      ⊤ ↔ GroupModels E G := by
  rw [modelsTruth_ground]
  by_cases h : GroupModels E G
  · exact iff_of_true (bit_pos h) h
  · exact iff_of_false (by rw [bit_neg h]; exact bot_ne_top) h

end IU1639
#print axioms IU1639.bitHom
#print axioms IU1639.map_wordTruth
#print axioms IU1639.map_modelsTruth
#print axioms IU1639.modelsTruth_ground
#print axioms IU1639.modelsTruth_condition
#print axioms IU1639.modelsTruth_ground_top
