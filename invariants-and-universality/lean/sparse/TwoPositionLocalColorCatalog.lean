module
public import StrongReflection
public import TwoPositionUncoloredLabels

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.TwoPosition.LocalColorCatalog
open ColorReadout UncoloredLabels StrongReflection
noncomputable section

theorem colored_catalog_from_s_eq_one (α : Ordinal.{u}) (t : Cardinal.{u})
    (ht : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) ≤ t) (htκ : t < ℵ_ α)
    (hs : localNumber t = 1)
    {Γ : Type u} (hΓ : Cardinal.mk Γ ≤ α.card + ℵ₀)
    (b : Γ → Cardinal.{u}) (hb : ∀ γ, ℵ₀ ≤ b γ) (hbκ : ∀ γ, b γ < ℵ_ α) :
    ∃ H : GraphCode t, ∃ lab : H.verts → Cardinal.{u},
      ∃ A : LabelUniversal H.graph lab (ℵ_ α) t,
      Cardinal.mk (LocatedMarkers H.graph lab (α.card + ℵ₀) b) ≤ t ∧
      ∀ (X : Type u) (G : SimpleGraph X) (d : X → Cardinal.{u}) (c : X → Γ),
        Cardinal.mk X ≤ t → (∀ x, valency G x ≤ d x) → (∀ x, d x < ℵ_ α) →
        (∀ γ, Cardinal.mk {x : X // c x = γ} ≤ b γ) →
        ∃ p : LocatedMarkers H.graph lab (α.card + ℵ₀) b,
          let M := atPlacement H.graph lab b A.bound p
          ∃ f : G ↪g colored M, ∀ x, restored M (f x) = d x ∧ color M (f x) = c x := by
  have hχ : ℵ₀ ≤ α.card + ℵ₀ := le_add_self
  obtain ⟨B,hB⟩ := Order.cof_eq_one_iff.mp hs
  obtain ⟨H,lab,A⟩ := label_universal_on_aleph_from_exact_valency α t ht htκ B.code
    (fun X => hB (⟨X⟩ : LocalCode t))
  exact ⟨H,lab,A,colored_candidate_cover H.graph lab A hχ ht (((Cardinal.cantor _).le.trans ht).trans_lt htκ) hΓ b hb hbκ⟩

#print axioms colored_catalog_from_s_eq_one

end
end IU.Root.TwoPosition.LocalColorCatalog
