import AddBits1639
import AddSize1639
import SpectrumBridge1639
import Preserve1639

/-! §16.3.9, lines 3516–3529. All four calculations on precisely the
same completion. The hypotheses refer only to the preparation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal EastonBV IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups IU1638
namespace IU1639
universe u

theorem add_powers (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4) :
    let B := AddRO (ℵ_ 3 : Cardinal.{u})
    ExactPower B NatKey.{u} (ℵ_ 3) ∧ ExactPower B (Slot (ℵ₁ : Cardinal.{u})) (ℵ_ 4) ∧
      ExactPower B (Slot (ℵ_ 2 : Cardinal.{u})) (ℵ_ 4) := by
  let := add_nontrivial (ℵ_ 3 : Cardinal.{u})
  have h₃ := second_regular.1.trans_lt second_lt_third
  have h₄ := second_regular.1.trans_lt second_lt_fourth
  have hc := add_ccc (ℵ_ 3 : Cardinal.{u})
  obtain ⟨hn,h₁,h₂,_⟩ := name_counts ch hp hq (add_density h₃.le) hc
  obtain ⟨a,ha⟩ := add_separation (ℵ_ 3 : Cardinal.{u})
  exact ⟨exact_power h₃ hc hn a (mk_ord_toType _) ha,
    old_power h₄ hc h₁.le (by rw [mk_ord_toType,hp]),
    old_power h₄ hc h₂.le (by rw [mk_ord_toType,hq])⟩

theorem cohen_step (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁) :
    let B := AddRO (ℵ_ 3 : Cardinal.{u})
    Nontrivial B ∧
    (∀ c : Cardinal.{u}, ℵ₀ ≤ c → (cardinalCollapseTruth c : B) = ⊥) ∧
    ExactPower B NatKey.{u} (ℵ_ 3) ∧ ExactPower B (Slot (ℵ₁ : Cardinal.{u})) (ℵ_ 4) ∧
    ExactPower B (Slot (ℵ_ 2 : Cardinal.{u})) (ℵ_ 4) ∧
    (∀ A : Name B, ∃ i, clubTruth (coeff (IntervalOrdinal (ℵ_ 2)) A) ≤
      ⨅ x, coeff (IntervalOrdinal (ℵ_ 2)) A (L.ladder i x)) ∧
    WleastTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 (ℵ_ 3) = ⊤ ∧
    WU (⊤ : B) 2 (ℵ_ 2) (ℵ_ 2) 2 = ℵ_ 3 ∧
    ∀ p : B, ⊥ < p → WU p 2 (ℵ_ 2) (ℵ_ 2) 2 = ℵ_ 3 ∧
      ∀ τ, p ≤ WfamilyTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 τ ↔ ℵ_ 3 ≤ τ := by
  have hk := aleph0_lt_aleph_one.trans first_lt_second
  obtain ⟨hn,h₁,h₂⟩ := add_powers ch hp hq
  refine ⟨add_nontrivial _,IU1637.add_preserves isRegular_aleph0 (powerlt_aleph0 le_rfl).le,
    hn,h₁,h₂,fun A => preserve_ladder second_regular hk (add_ccc _) L
      (coeff (IntervalOrdinal (ℵ_ 2)) A),?_⟩
  rw [← succ_two]
  exact add_square hk (prepared ch G hg)
end IU1639
