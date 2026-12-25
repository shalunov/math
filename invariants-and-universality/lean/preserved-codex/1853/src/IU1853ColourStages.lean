import IU1851CantorAccumulationKernel
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.SetTheory.Ordinal.Family

open Set Function TopologicalSpace Order
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- Successive common closures of the two colours, starting at K. -/
noncomputable def colourStage (H P K : Set Cantor) (α : Ordinal.{0}) : Set Cantor :=
  Ordinal.limitRecOn (motive := fun _ => Set Cantor) α K
    (fun _ S => closure (S ∩ H) ∩ closure (S ∩ P))
    (fun a _ S => ⋂ b : Iio a, S b.val b.property)

theorem colourStage_zero (H P K : Set Cantor) : colourStage H P K 0 = K :=
  Ordinal.limitRecOn_zero ..

theorem colourStage_succ (H P K : Set Cantor) (α : Ordinal.{0}) :
    colourStage H P K (succ α) =
      closure (colourStage H P K α ∩ H) ∩ closure (colourStage H P K α ∩ P) :=
  Ordinal.limitRecOn_add_one ..

theorem colourStage_limit (H P K : Set Cantor) {α : Ordinal.{0}} (ha : IsSuccLimit α) :
    colourStage H P K α = ⋂ b : Iio α, colourStage H P K b.val :=
  Ordinal.limitRecOn_limit _ _ _ _ ha

theorem colourStage_closed (H P : Set Cantor) {K : Set Cantor}
    (hK : IsClosed K) (α : Ordinal.{0}) : IsClosed (colourStage H P K α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [colourStage_zero]
  | add_one a _ =>
    rw [← succ_eq_add_one, colourStage_succ]
    exact isClosed_closure.inter isClosed_closure
  | limit a ha ih =>
    rw [colourStage_limit H P K ha]
    exact isClosed_iInter fun b => ih b.val b.property

theorem colourStage_antitone (H P : Set Cantor) {K : Set Cantor}
    (hK : IsClosed K) : Antitone (colourStage H P K) := by
  intro b a h
  induction a using Ordinal.limitRecOn with
  | zero =>
    obtain rfl := nonpos_iff_eq_zero.mp h
    exact subset_rfl
  | add_one a ih =>
    rcases h.eq_or_lt with he | hl
    · exact he ▸ le_rfl
    · rw [← succ_eq_add_one, colourStage_succ]
      apply Set.Subset.trans _ (ih (lt_add_one_iff.mp hl))
      exact inter_subset_left.trans
        (closure_minimal inter_subset_left (colourStage_closed H P hK a))
  | limit a ha _ =>
    rcases h.eq_or_lt with he | hl
    · exact he ▸ le_rfl
    · rw [colourStage_limit H P K ha]
      exact iInter_subset _ (⟨b,hl⟩ : Iio a)

theorem colourStage_subset (H P : Set Cantor) {K : Set Cantor}
    (hK : IsClosed K) (α : Ordinal.{0}) : colourStage H P K α ⊆ K := by
  have h := colourStage_antitone H P hK (show (0 : Ordinal.{0}) ≤ α from bot_le)
  rwa [colourStage_zero] at h

/-- A compact piece missed at a limit is missed already at an earlier stage. -/
theorem earlier_of_limit_miss {H P K U : Set Cantor} {α : Ordinal.{0}}
    (hK : IsClosed K) (ha : IsSuccLimit α) (hu : IsCompact U)
    (hd : Disjoint U (colourStage H P K α)) :
    ∃ β < α, Disjoint U (colourStage H P K β) := by
  let _ : Nonempty (Iio α) := ⟨⟨0,ha.pos⟩⟩
  rw [colourStage_limit H P K ha] at hd
  obtain ⟨b,hb⟩ := hu.elim_directed_family_closed
    (fun b : Iio α => colourStage H P K b.val) (fun b => colourStage_closed H P hK b.val)
    hd (by
      intro i j
      refine ⟨max i j,?_,?_⟩
      · exact colourStage_antitone H P hK (show i ≤ max i j from le_max_left i j)
      · exact colourStage_antitone H P hK (show j ≤ max i j from le_max_right i j))
  exact ⟨b.val,b.property,hb⟩

theorem colour_dense_on_stage {S H : Set Cantor} (h : S ⊆ closure (S ∩ H)) :
    Dense ((Subtype.val : S → Cantor) ⁻¹' H) := by
  intro x
  rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
  exact h x.property

/-- A nonempty closed stage cannot have both colours dense, by Baire. -/
theorem colourStage_shrinks {H P K : Set Cantor} (hK : IsClosed K)
    (hd : Disjoint H P) (hh : IsGδ H) (hp : IsGδ P) {α : Ordinal.{0}}
    (hα : (colourStage H P K α).Nonempty) :
    ¬ colourStage H P K α ⊆ colourStage H P K (succ α) := by
  rw [colourStage_succ]
  intro he
  let S := colourStage H P K α
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 (colourStage_closed H P hK α).isCompact
  let _ : Nonempty S := hα.to_subtype
  have h₀ := colour_dense_on_stage (he.trans inter_subset_left)
  have h₁ := colour_dense_on_stage (he.trans inter_subset_right)
  obtain ⟨x,xH,xP⟩ := (Dense.inter_of_Gδ (hh.preimage continuous_subtype_val)
    (hp.preimage continuous_subtype_val) h₀ h₁).nonempty
  exact Set.disjoint_left.1 hd xH xP

/-- At a strict decrease, a basic cylinder is lost for all later stages. -/
theorem colourStage_lost_cylinder {H P K : Set Cantor} (hK : IsClosed K)
    (hd : Disjoint H P) (hh : IsGδ H) (hp : IsGδ P) {α : Ordinal.{0}}
    (hα : (colourStage H P K α).Nonempty) :
    ∃ F : Finset (ℕ × Bool), (colourStage H P K α ∩ finiteCylinder F).Nonempty ∧
      Disjoint (colourStage H P K (succ α)) (finiteCylinder F) := by
  obtain ⟨x,hx,hx'⟩ := not_subset.1 (colourStage_shrinks hK hd hh hp hα)
  obtain ⟨F,hxF,hF⟩ := exists_finiteCylinder_subset_of_mem_nhds
    ((colourStage_closed H P hK (succ α)).isOpen_compl.mem_nhds hx')
  exact ⟨F,⟨x,hx,hxF⟩,Set.disjoint_left.2 (fun _ h h' => hF h' h)⟩

/-- Second countability prevents strict decreases through all ordinals. -/
theorem exists_empty_colourStage {H P K : Set Cantor} (hK : IsClosed K)
    (_he : H ∪ P = K) (hd : Disjoint H P) (hh : IsGδ H) (hp : IsGδ P) :
    ∃ α, colourStage H P K α = ∅ := by
  classical
  by_contra h
  have hNonempty (α : Ordinal.{0}) : (colourStage H P K α).Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun e => h ⟨α,e⟩)
  choose F hF hD using fun α => colourStage_lost_cylinder hK hd hh hp (hNonempty α)
  have hDiff {a b : Ordinal.{0}} (hab : a < b) : F a ≠ F b := by
    obtain ⟨x,hx,hxF⟩ := hF b
    intro he
    rw [← he] at hxF
    exact Set.disjoint_left.1 (hD a) (colourStage_antitone H P hK (succ_le_of_lt hab) hx) hxF
  apply not_injective_uncountable_countable F
  intro a b he
  exact le_antisymm (le_of_not_gt (fun h => hDiff h he.symm))
    (le_of_not_gt (fun h => hDiff h he))

/-- Compactness excludes a first empty stage at a limit. -/
theorem exists_last_colourStage {H P K : Set Cantor} (hK : IsClosed K)
    (hne : K.Nonempty) (he : H ∪ P = K) (hd : Disjoint H P) (hh : IsGδ H) (hp : IsGδ P) :
    ∃ α, (colourStage H P K α).Nonempty ∧ colourStage H P K (succ α) = ∅ := by
  let E := {α : Ordinal.{0} | colourStage H P K α = ∅}
  have hE : E.Nonempty := exists_empty_colourStage hK he hd hh hp
  have hleast : ∃ α, colourStage H P K α = ∅ ∧ ∀ β < α, (colourStage H P K β).Nonempty := by
    refine ⟨wellFounded_lt.min E hE, wellFounded_lt.min_mem E hE, ?_⟩
    intro β hβ
    exact Set.nonempty_iff_ne_empty.2 (fun e => wellFounded_lt.not_lt_min E e hβ)
  obtain ⟨α,hα,hmin⟩ := hleast
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [colourStage_zero] at hα
    exact (hne.ne_empty hα).elim
  | add_one a _ => exact ⟨a,hmin a (lt_succ a),hα⟩
  | limit a ha _ =>
    have hU : Disjoint univ (colourStage H P K a) := by rw [hα]; exact disjoint_empty _
    obtain ⟨b,hb,hUb⟩ := earlier_of_limit_miss hK ha isCompact_univ hU
    obtain ⟨x,hx⟩ := hmin b hb
    exact (Set.disjoint_left.1 hUb (mem_univ x) hx).elim

#print axioms exists_last_colourStage
#print axioms colourStage_antitone
#print axioms earlier_of_limit_miss
#print axioms colourStage_shrinks
#print axioms exists_empty_colourStage

end InvariantsUniversality.Return.CountableSeparation
