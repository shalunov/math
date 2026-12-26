import IU1637Consumer

/-!
# Actual retained square and ordinal probe map

The retained map is itself a disjoint total partition on each argument.
The same retained order interprets it, the host and every trace value.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen
variable {P : Type u} [Preorder P] {Q : Set P} {ρ θ κ : Cardinal.{u}}

theorem interpret_injective (hQ : Complete Q) : Function.Injective (interpret Q) :=
  fun a b he => le_antisymm ((interpret_le_iff hQ a b).mp he.le)
    ((interpret_le_iff hQ b a).mp he.ge)

theorem interpret_top (hQ : Complete Q) : interpret Q ⊤ = ⊤ := by
  simpa only [compl_bot, interpret_bot] using interpret_compl hQ ⊥

theorem retained_labels (hQ : Complete Q) (G : Labels P ρ κ)
    (hG : ∀ r l, Readable Q (G.cell r l)) :
    ∃ g : Labels (↥Q) ρ κ, ∀ r l, interpret Q (g.cell r l) = G.cell r l := by
  choose g hg using hG
  refine ⟨⟨g, ?_, ?_⟩, hg⟩
  · intro r
    apply interpret_injective hQ
    rw [interpret_iSup hQ, interpret_top hQ]
    simp only [hg, G.total]
  · intro r l k hne
    apply disjoint_iff.mpr
    apply interpret_injective hQ
    rw [interpret_inf hQ, hg, hg, interpret_bot]
    exact disjoint_iff.mp (G.unique r l k hne)

/-- One enlargement of a previously fixed support gives both names.
For each omitted word the common retained condition is chosen before
any candidate row. Its exclusion quantifies over all row labels. -/
theorem retained_names {W : Words P ρ θ} {H : Table P κ} {S : Set (Word ρ θ)}
    (h : Retention W H S) (G : Labels P ρ κ) :
    ∃ U : Set (Word ρ θ), #U ≤ ρ ∧ ∃ D : Set P, Complete D ∧
      ∃ A : Table (↥D) κ, ∃ g : Labels (↥D) ρ κ,
        (∀ k l, interpret D (A k l) = H k l) ∧
        (∀ r l, interpret D (g.cell r l) = G.cell r l) ∧
        (∀ k r, interpret D (trace A g k r) = trace H G k r) ∧
        ∀ y j, (y, j) ∉ S ∪ U → Eludes D (W y j) H G ∧
          ∀ p : P, ∃ q : D, ∃ r, ∃ p₀ p₁ : P, p₀ ≤ p ∧ p₁ ≤ p ∧
            condition p₀ ≤ (W y j r)ᶜ ∧ condition p₁ ≤ W y j r ∧
            condition q ≤ quotientPossible D (condition p₀) ∧
            condition q ≤ quotientPossible D (condition p₁) ∧
            condition q ≤ (quotientPossible D (appears (W y j) H G))ᶜ := by
  obtain ⟨U, hu, D, hd, hh, hg, hs, avoid⟩ := retained_elusion h G
  have old := hh
  choose A ha using old
  obtain ⟨g, he⟩ := retained_labels hd G hg
  refine ⟨U, hu, D, hd, A, g, ha, he, ?_, fun y j hout =>
    ⟨avoid y j hout, common_quotient_condition hd hh hg hs hout⟩⟩
  intro k r
  unfold trace
  rw [interpret_iSup hd]
  simp only [interpret_inf hd, he, ha]

end IU1637
