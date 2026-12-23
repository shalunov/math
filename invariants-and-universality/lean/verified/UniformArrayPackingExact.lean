module
public import UniformArrayBitsExact
public import UniformArrayPaletteExact
public import UniformArrayWeakExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Packing

/-- Color and arity reductions, Proposition 15.5.2 (uni:packing). All
the equalities compare least sizes of families, not one receiver only. -/
theorem color_arity_reductions {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (∀ δ ≤ a, b ^ δ = b → ∀ d, 2 ≤ d → d ≤ 2 ^ δ →
      ArrayNumber r a b (Slot d) = ArrayNumber r a b Bitslot.{u}) ∧
    (∀ μ, ℵ₀ ≤ μ → a ≤ Order.succ μ → Order.succ μ ≤ b →
      ArrayNumber r a b (Slot (Order.succ μ)) = ArrayNumber r a b (Slot μ)) ∧
    (∀ μ, ℵ₀ ≤ μ → ∀ d, μ ≤ d → ∀ (F : Set (Set (Slot d))), Cardinal.mk F ≤ b →
      (∀ S ∈ F, Cardinal.mk S ≤ μ) →
      (∀ S : Set (Slot d), Cardinal.mk S < a → ∃ M ∈ F, S ⊆ M) →
      ArrayNumber r a b (Slot d) = ArrayNumber r a b (Slot μ)) ∧
    (ArrayNumber r a b (Slot b) = ArrayNumber 2 a b (Slot b)) ∧
    (ArrayNumber 2 a b (Slot b) = ArrayNumber 2 a b Bitslot.{u} →
      ArrayNumber r a b Bitslot.{u} = ArrayNumber 2 a b Bitslot.{u} ∧
      WeakArrayNumber r a b = ArrayNumber 2 a b Bitslot.{u} ∧
      ArrayNumber r a b (Slot a) = ArrayNumber 2 a b Bitslot.{u} ∧
      ArrayNumber r a b (Slot b) = ArrayNumber 2 a b Bitslot.{u}) := by
  have hb := ha.trans hab
  exact ⟨fun δ hδ hpow _ hd₀ hd₁ => arrayNumber_eq_of_all_budgets (color_pack_bits hr ha hb hδ hpow hd₀ hd₁),
    fun μ hμ hμa hμb => arrayNumber_eq_of_all_budgets
      (palette_cover_recode hr ha hab hμ (Order.le_succ μ) (paletteCover_successor hμ hμa hμb)),
    fun μ hμ d hmd F hF hs hc => arrayNumber_eq_of_all_budgets
      (palette_cover_recode hr ha hab hμ hmd (paletteCover_from_cardinal_family F hF hs hc)),
    arrayNumber_eq_of_all_budgets (arity_reduce_largest hr ha hb),collapse_numbers_of_binary hr ha hab⟩

#print axioms color_arity_reductions
end IU.Root.Packing
