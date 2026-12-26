import Nets
import CompactLower
import LCUpper

/-! Exact joint numbers by attainment and minimality in the same metric category. -/
namespace IU17101

open scoped Cardinal
open Filter InvariantsUniversality.LCLower

def Comp : Set MG := {G | CompactSpace G}

/-- Every host belongs to the class, and each member embeds into some host. -/
def Covers (C : Set MG) {I : Type} (H : I → MG) : Prop :=
  (∀ i, H i ∈ C) ∧ ∀ G ∈ C, ∃ i, Receives (H i) G

def Joint (C : Set MG) (κ : Cardinal.{0}) : Prop :=
  (∃ (I : Type) (H : I → MG), #I = κ ∧ Covers C H) ∧
  ∀ (I : Type) (H : I → MG), Covers C H → κ ≤ #I

theorem joint_of_bounds {C : Set MG} {κ : Cardinal.{0}}
    (lo : ∀ (I : Type) (H : I → MG), Covers C H → κ ≤ #I)
    (hi : ∃ (I : Type) (H : I → MG), #I ≤ κ ∧ Covers C H) : Joint C κ := by
  obtain ⟨I, H, h, hc⟩ := hi
  exact ⟨⟨I, H, h.antisymm (lo I H hc), hc⟩, lo⟩

/-- The checked wreath guests with precisely their original unit discrete metrics. -/
noncomputable def wreathGuest (S : Set ℕ) : MG :=
  ⟨guest S, inferInstance, guestMetric S, guest_eligible S⟩

theorem locally_compact_joint : Joint Set.univ 𝔠 := by
  apply joint_of_bounds
  · intro I H hc
    apply continuum_le_hosts (fun i => (H i).carrier) (fun i => (H i).eligible)
    exact fun S => hc.2 (wreathGuest S) (Set.mem_univ _)
  · obtain ⟨I, H, hI, h⟩ := lc_upper
    exact ⟨I, H, hI, fun _ => Set.mem_univ _, fun G _ => h G⟩

/-- The least size of a family eventually dominating every sequence of naturals. -/
noncomputable def dominatingNumber : Cardinal.{0} :=
  sInf {κ | ∃ D : Set (ℕ → ℕ), #D = κ ∧ Dominates D}

theorem dominating_witness :
    ∃ D : Set (ℕ → ℕ), #D = dominatingNumber ∧ Dominates D := by
  have hs : {κ | ∃ D : Set (ℕ → ℕ), #D = κ ∧ Dominates D}.Nonempty :=
    ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, rfl, fun f =>
      ⟨f, Set.mem_univ _, Eventually.of_forall fun _ => le_rfl⟩⟩
  exact csInf_mem hs

theorem compact_minimal (I : Type) (H : I → MG) (hc : Covers Comp H) :
    dominatingNumber ≤ #I := by
  obtain ⟨D, h, hd⟩ := compact_lower H hc.1 hc.2
  exact le_trans (csInf_le' (s := {κ | ∃ D : Set (ℕ → ℕ), #D = κ ∧ Dominates D})
    (a := #D) ⟨D, rfl, hd⟩) h

theorem Dominates.infinite {D : Set (ℕ → ℕ)} (hd : Dominates D) : Infinite D := by
  refine ⟨fun hfin => ?_⟩
  have h (n : ℕ) := Finite.bddAbove_range (fun g : D => g.val n)
  choose b hb using h
  obtain ⟨g, hg, he⟩ := hd (fun n => b n + 1)
  obtain ⟨n, hn⟩ := he.exists
  exact (Nat.not_succ_le_self _) (hn.trans (hb n ⟨⟨g, hg⟩, rfl⟩))

/-- A single extra natural number covers the exceptional finite initial segment. -/
theorem pointwise_family :
    ∃ (I : Type) (g : I → ℕ → ℕ), #I ≤ dominatingNumber ∧
      ∀ f : ℕ → ℕ, ∃ i, ∀ n, f n ≤ g i n := by
  obtain ⟨D, hD, hd⟩ := dominating_witness
  let _ := hd.infinite
  refine ⟨D × ℕ, fun i n => max (i.1.val n) i.2, ?_, ?_⟩
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mul_eq_left (Cardinal.aleph0_le_mk D) (Cardinal.aleph0_le_mk D)
        Cardinal.aleph0_ne_zero, hD]
  · intro f
    obtain ⟨g, hg, h⟩ := hd f
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨b, hb⟩ := ((Set.finite_Iio N).image f).bddAbove
    refine ⟨(⟨g, hg⟩, b), fun n => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact le_max_of_le_right (hb ⟨n, hn, rfl⟩)
    · exact le_max_of_le_left (hN n hn)

theorem compact_joint_of_common
    (positive : ∀ C : Set MG, C ⊆ Comp → UniformTB C → CommonHost C) :
    Joint Comp dominatingNumber := by
  apply joint_of_bounds compact_minimal
  obtain ⟨I, g, hI, hg⟩ := pointwise_family
  choose H hc h using fun i => positive (ProfileClass (g i)) (fun _ h => h.1)
    (profile_uniform (g i))
  refine ⟨I, H, hI, hc, ?_⟩
  intro G hG
  have : CompactSpace G := hG
  choose f hf using fun n => compact_net G (rad_pos n)
  obtain ⟨i, hi⟩ := hg f
  exact ⟨i, h i G ⟨hG, fun n => (hf n).mono le_rfl (hi n)⟩⟩

/-- The three clauses of Theorem 17.10.1. -/
def Printed17101 : Prop :=
  (∀ C : Set MG, C ⊆ Comp → (CommonHost C ↔ UniformTB C)) ∧
  Joint Comp dominatingNumber ∧ Joint Set.univ 𝔠

end IU17101
