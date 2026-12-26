import Names1639

/-! §16.3.9. A checked group satisfies a named variety below p exactly
when it satisfies every equation whose inclusion is possible below p. -/
set_option autoImplicit false
set_option warningAsError true

open IU.Root.Ch17.JointGroups.Boundary IU.Root.Packing
namespace IU1639
universe u
variable {B G : Type u} [CompleteBooleanAlgebra B] [Group G] {κ : Cardinal.{u}}

def active (p : B) (V : ℕ → B) : Set (GroupWord × GroupWord) :=
  {e | p ⊓ V (equationCode e) ≠ ⊥}

theorem lawsAt_relative (p : B) (V : ℕ → B) (s : G ↪ Slot κ) :
    p ≤ lawsAt κ (asSet (fun n : NatKey.{u} => V n.down))
      (asSet (bit B ∘ (guestCode s).1)) (asSet (bit B ∘ (guestCode s).2)) ↔
    GroupModels (active p V) G := by
  let A := guestCode s
  let T (e : GroupWord × GroupWord) : Prop :=
    ⨅ x : Fin (equationArity e) → Slot κ, (⨅ i, A.1 (x i)) ⇨
      (⨆ z, wordTruth A.2 x e.1 z ⊓ wordTruth A.2 x e.2 z)
  have checked (e : GroupWord × GroupWord) :
      (⨅ x : Fin (equationArity e) → Slot κ, (⨅ i, (bit B ∘ A.1) (x i)) ⇨
        (⨆ z, wordTruth (bit B ∘ A.2) x e.1 z ⊓ wordTruth (bit B ∘ A.2) x e.2 z)) =
      bitHom B (T e) := by
    simp only [T, himp_eq, map_sup, map_compl', map_iSup, map_iInf, map_inf,
      map_wordTruth (bitHom B) A.2]
    rfl
  have ordinary : GroupModels (active p V) G ↔ ∀ e, e ∈ active p V → T e := by
    rw [← codedModels_iff (active p V) s]
    simp only [codedModels, equationCode_mem, T, wordTruth_prop, iInf_Prop_eq, iSup_Prop_eq]
    rfl
  rw [lawsAt_asSet, ordinary]
  change p ≤ modelsTruth V (bit B ∘ A.1) (bit B ∘ A.2) ↔ _
  rw [modelsTruth, le_iInf_iff]
  refine forall_congr' fun e => ?_
  rw [le_himp_iff, checked]
  change p ⊓ V (equationCode e) ≤ bit B (T e) ↔ p ⊓ V (equationCode e) ≠ ⊥ → T e
  by_cases h : T e
  · rw [bit_pos h]
    exact iff_of_true le_top (fun _ => h)
  · rw [bit_neg h]
    exact ⟨fun hle hn => (hn (bot_unique hle)).elim,
      fun ht => (by_contra fun hn => h (ht hn) : p ⊓ V (equationCode e) = ⊥).le⟩

end IU1639

#print axioms IU1639.active
#print axioms IU1639.lawsAt_relative
