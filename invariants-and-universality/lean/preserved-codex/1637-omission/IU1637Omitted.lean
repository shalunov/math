import IU1637RetainedNames
import IU1637AddSupports
import IU1637Preservation

/-!
# §16.3.7, uni:cap:omitted-coordinate

The general theorem is IU1637.omitted_coordinate in IU1637Consumer.
The application below uses the actual poset with θ many columns.
The fixed supports are also exposed for the subsequent Cohen spectrum.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen

/-- The original support witnesses for a list in the Add extension.
The same witnesses give the projected cover whenever that list covers. -/
theorem add_fixed_ground_cover {ρ lam κ θ : Cardinal.{u}} {M : Type u}
    (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) (hpow : ρ ^< ρ ≤ ρ)
    (H : M → Table (AddPoset ρ θ) κ) :
    ∃ S : M → Set (Word ρ θ), (∀ m, #(S m) ≤ κ) ∧
      (∀ m k l, Supported (addCoords (columns hρ.aleph0_le h) (S m)) (H m k l)) ∧
      (∀ m, Retention (addWords (columns hρ.aleph0_le h)) (H m) (S m)) ∧
      ∀ p : AddPoset ρ θ, Covers lam p H →
        ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, T ⊆ Prod.fst '' S m := by
  obtain ⟨S, hS, hs, hr⟩ := add_fixed_supports hρ h hpow H
  exact ⟨S, hS, hs, hr, fun p hc =>
    (fixed_ground_cover hρ.aleph0_le h _ H S hr p hc).2⟩

/-- The Cohen application has no separate support or preservation hypothesis. -/
theorem add_lower (ρ lam κ θ : Cardinal.{u}) : AddLower ρ lam κ θ := by
  intro hρ h hpow M H p hc
  obtain ⟨W, hw⟩ := add_supports hρ h hpow.le H
  exact omitted_coordinate (AddPoset ρ θ) ρ lam κ θ hρ h (add_preserves hρ hpow.le)
    W M H hw p hc

/-- Both assertions in the printed lemma, on their original cardinal parameters. -/
theorem omitted_coordinate_and_add (ρ lam κ θ : Cardinal.{u}) :
    (∀ (P : Type u) [Preorder P], OmittedCoordinate P ρ lam κ θ) ∧
      AddLower ρ lam κ θ :=
  ⟨fun P _ => omitted_coordinate P ρ lam κ θ, add_lower ρ lam κ θ⟩

end IU1637
