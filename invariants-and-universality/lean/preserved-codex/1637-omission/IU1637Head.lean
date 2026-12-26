import IU1637Omitted

/- Check the exported proofs at their expanded types. -/
set_option autoImplicit false
set_option warningAsError true
set_option format.width 160
universe u
open Cardinal Order Set EastonGround IU1637Cohen IU1637

example (P : Type u) [Preorder P] (ρ lam κ θ : Cardinal.{u})
    (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ)
    (preserves : ∀ c : Cardinal.{u}, ℵ₀ ≤ c →
      (EastonBV.cardinalCollapseTruth c : PosetRO P) = ⊥)
    (W : Carrier θ → Carrier (succ ρ) → Carrier ρ → PosetRO P)
    (M : Type u) (H : M → Carrier κ → Carrier κ → PosetRO P)
    (supports : ∀ m, ∃ S : Set (Word ρ θ), Retention W (H m) S)
    (p : P) (hc : ∀ A : Table P lam, condition p ≤
      ⨆ m, ⨆ F, ⨆ G, matchesTable A (H m) F G) :
    (∃ S : M → Set (Carrier θ), (∀ m, #(S m) ≤ κ) ∧
      ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m, T ⊆ S m) ∧
    cover θ κ lam ≤ #M ∧
    (EastonBV.cardinalCollapseTruth (cover θ κ lam) : PosetRO P) = ⊥ :=
  omitted_coordinate P ρ lam κ θ hρ h preserves W M H supports p hc

example (ρ lam κ θ : Cardinal.{u}) (hρ : ρ.IsRegular)
    (h : Radii ρ lam κ θ) (hpow : ρ ^< ρ = ρ)
    (M : Type u) (H : M → Table (Cond ρ (Carrier θ × Carrier ρ)) κ)
    (p : Cond ρ (Carrier θ × Carrier ρ)) (hc : Covers lam p H) :
    GroundWordCover θ κ lam M ∧ cover θ κ lam ≤ #M ∧
    (EastonBV.cardinalCollapseTruth (cover θ κ lam) :
      PosetRO (Cond ρ (Carrier θ × Carrier ρ))) = ⊥ :=
  add_lower ρ lam κ θ hρ h hpow M H p hc

#print IU1637Cohen.Radii
#print IU1637.Complete
#print IU1637.Reduces
#print IU1637.interpret
#print IU1637.quotientPossible
#print IU1637.Readable
#print IU1637.Labels
#print IU1637.Retention
#print IU1637.Split
#print IU1637.Covers
#print IU1637.GroundWordCover
#print IU1637.cover
#print IU1637.Lower
#print IU1637.Preserves
#print IU1637.OmittedCoordinate
#print IU1637.AddLower
#check IU1637.quotient_adjunction
#check IU1637.quotient_condition
#check IU1637.retained_names
#check IU1637.omitted_coordinate
#check IU1637.add_fixed_ground_cover
#check IU1637.add_lower
#check IU1637.omitted_coordinate_and_add
