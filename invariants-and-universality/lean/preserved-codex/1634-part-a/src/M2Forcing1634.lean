import IU1637Cohen
import ExactTransfer1631

/-!
The first forcing in LMSW, following Corollary 6.13. Its coordinates
are the ordinals below aleph_(omega+1). The graph order and its
closure and chain condition are from the pinned public Cohen module.
-/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u

/-- All countable partial maps from ℵ_(ω+1) to two, ordered by extension. -/
abbrev M2 : Type u := IU1637Cohen.Cond (succ ℵ₀)
  (IU1637Cohen.Carrier (succ (Cardinal.aleph Ordinal.omega0)))

instance m2Nonempty : Nonempty M2.{u} :=
  ⟨IU1637Cohen.blank (lt_succ ℵ₀).le⟩

theorem m2Closed : SparseSpectrum.ClosedBelow (succ ℵ₀) M2.{u} :=
  IU1637Cohen.closedBelow (isRegular_succ le_rfl)

theorem m2CC (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀) :
    DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible M2.{u} _) :=
  IU1637Cohen.chainCondition (isRegular_succ le_rfl)
    (DeltaCount.successor_small_power le_rfl hCH)

/-- Below the first uncountable cardinal use closure. Above it use
the chain condition at the second uncountable cardinal. -/
theorem m2Protects (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects M2 (DeltaCount.Stage ψ) ρ := by
  rcases le_or_gt ψ (succ ℵ₀) with h | h
  · exact Protects.of_closedBelow hψ hρψ (hρψ.trans_le h) m2Closed
  · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono (m2CC hCH) (succ_le_of_lt h))

/-- The collapse value quantifies over arbitrary names for both the
smaller ordinal and the proposed surjection. -/
theorem m2Preserved (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (cardinalCollapseTruth κ : PosetRO M2) = ⊥ := by
  let A : Name (PosetRO M2.{u}) := check (ordPreset κ.ord)
  apply bot_unique
  refine iSup_le fun J => ?_
  rw [checkedRoster_mem, iSup_inf_eq]
  refine iSup_le fun i => ?_
  let d := i.toOrd.val
  rw [inf_iSup_eq]
  refine iSup_le fun G => ?_
  have hf := functionalGraph_domain_congr A G J (check (ordPreset d))
  have hc := coversGraph_domain_congr A G J (check (ordPreset d))
  have h := noInfiniteCardinalCollapse_of_regularCofinalGraph
    (P := M2) (fun hψ hρψ => m2Protects hCH hψ hρψ) hκ i.toOrd.property G
  exact (le_inf ((inf_le_inf_left _ inf_le_left).trans hf)
    ((inf_le_inf_left _ inf_le_right).trans hc)).trans h.le

/-- No new short sequences. Every condition forcing a sequence to
have ordinal values can be strengthened to decide all of them at once. -/
theorem m2Short {I : Type u} (hI : #I ≤ ℵ₀) (κ : Cardinal.{u})
    (A : Name (PosetRO M2)) :
    typed I κ A ≤ ⨆ a : I → Color κ, region (fun i : I => Raw.read A i) a := by
  refine le_of_positive_dense fun p hp => ?_
  have h := (condition_le_iff _ _).mpr hp
  let F (i : I) (x : Color κ) := beq (Raw.read A i) (checked (PosetRO M2) x)
  have ht (i : I) : condition p ≤ ⨆ x, F i x := by
    have hmem := (h.trans inf_le_right).trans (iInf_le _ i)
    rw [checkedRoster_mem] at hmem
    exact hmem
  obtain ⟨q, hq, a, ha⟩ := ro_decide_short (succ ℵ₀) m2Closed
    (hI.trans_lt (lt_succ _)) F p ht
  exact ⟨q, hq, (condition_le_iff _ _).mp (le_iSup_of_le a (le_iInf ha))⟩

/-- A named bijection from the checked μ onto the κ-valued
sequences of length ω. The family F assigns the values of the single
graph E at its checked keys. Equality compares the full sequences on
these keys, with the same domain convention as in §16.3.1. -/
def countablePowerTruth (B : Type u) [CompleteBooleanAlgebra B]
    (κ μ : Cardinal.{u}) : B :=
  ⨆ E : Name B, ⨆ F : Color μ → Name B,
    Raw.reads (Color μ) E ⊓
    (⨅ i, Raw.atKey E i (F i) ⊓ typed (Color ℵ₀) κ (F i) ⊓
      beq (graph (fun n : Color ℵ₀ => Raw.read (F i) n)) (F i)) ⊓
    (⨅ i, ⨅ j, ⨅ _ : i ≠ j, (beq (F i) (F j))ᶜ) ⊓
    (⨅ A : Name B, typed (Color ℵ₀) κ A ⇨ ⨆ i,
      beq (graph (fun n : Color ℵ₀ => Raw.read A n)) (F i))

/-- The checked enumeration suffices even for arrays typed only on
a proper condition. The index in the supremum can vary by condition. -/
theorem m2Power {κ μ : Cardinal.{u}} (h : κ ^ ℵ₀ = μ) :
    countablePowerTruth (PosetRO M2) κ μ = ⊤ := by
  have hcard : #(Color μ) = #(Color ℵ₀ → Color κ) := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType, mk_ord_toType, mk_ord_toType, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let F (i : Color μ) := groundArray (PosetRO M2) (e i)
  have hg : (⊤ : PosetRO M2) ≤ Raw.reads (Color μ) (graph F) := (Raw.family_graph F).1.ge
  refine top_unique (le_iSup_of_le (graph F) (le_iSup_of_le F
    (le_inf (le_inf (le_inf hg ?_) ?_) ?_)))
  · refine le_iInf fun i => le_inf (le_inf ?_ (groundArray_typed _ _).ge) ?_
    · exact (le_inf (graph_read F i).ge (Raw.read_at hg i)).trans
        (Raw.atKey_congr (graph F) i _ _)
    · unfold F groundArray
      rw [graph_eq]
      exact le_iInf fun n => (graph_read _ n).ge
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
    have ne : e i ≠ e j := fun he => hij (e.injective he)
    obtain ⟨n, hn⟩ := Function.ne_iff.mp ne
    have hb : beq (F i) (F j) = ⊥ := by
      unfold F groundArray
      rw [graph_eq]
      exact bot_unique ((iInf_le _ n).trans_eq (distinct hn))
    rw [hb, compl_bot]
  · refine le_iInf fun A => le_himp_iff.mpr ?_
    rw [top_inf_eq]
    refine (m2Short (I := Color ℵ₀) (mk_ord_toType _).le κ A).trans
      (iSup_le fun a => ?_)
    obtain ⟨i, rfl⟩ := e.surjective a
    refine le_iSup_of_le i ?_
    unfold F groundArray
    rw [graph_eq]
    exact le_rfl

structure M2Facts : Prop where
  closed : SparseSpectrum.ClosedBelow (succ ℵ₀) M2.{u}
  cc : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible M2.{u} _)
  preserved : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (cardinalCollapseTruth κ : PosetRO M2) = ⊥
  short : ∀ {I : Type u}, #I ≤ ℵ₀ → ∀ (κ : Cardinal.{u}) (A : Name (PosetRO M2)),
    typed I κ A ≤ ⨆ a : I → Color κ, region (fun i : I => Raw.read A i) a
  ch : countablePowerTruth (PosetRO M2.{u}) 2 (succ ℵ₀) = ⊤
  omega3 : countablePowerTruth (PosetRO M2.{u})
    (succ (succ (succ ℵ₀))) (succ (succ (succ ℵ₀))) = ⊤

theorem m2Facts (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (h3 : (succ (succ (succ ℵ₀)) : Cardinal.{u}) ^ ℵ₀ = succ (succ (succ ℵ₀))) :
    M2Facts.{u} where
  closed := m2Closed
  cc := m2CC hCH
  preserved := m2Preserved hCH
  short := fun hI => m2Short hI
  ch := m2Power hCH
  omega3 := m2Power h3

end IU1634
end

#print axioms IU1634.m2Facts
