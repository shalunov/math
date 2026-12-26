import IU1637NamedOmitted

/-! Both printed clauses with the bare graph size test and the expanded
cardinal conclusion. These checks introduce no postulates. -/
set_option autoImplicit false
set_option warningAsError true
universe u
open Cardinal Order Set EastonGround EastonBV IU1637Cohen IU1637 IU1637.Normal
variable {P : Type u} [Preorder P] {ρ lam κ θ μ : Cardinal.{u}}

example (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) (hp : Preserves P)
    (W : Words P ρ θ) (M : Name (PosetRO P)) (b : PosetRO P) (hb : ⊥ < b)
    (hs : NamedSupports κ b W M) (hc : b ≤ boundedCover lam κ μ M) :
    GroundWordCover θ κ lam (Carrier μ) ∧ cover θ κ lam ≤ μ ∧
      (cardinalCollapseTruth (cover θ κ lam) : PosetRO P) = ⊥ := by
  rw [bounded_eq] at hc
  exact (named_omitted_coordinate_and_add ρ lam κ θ hρ h).1 P hp W μ b M hb hs hc

example (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) (hpow : ρ ^< ρ = ρ)
    (M : Name (PosetRO (AddPoset ρ θ))) (b : PosetRO (AddPoset ρ θ)) (hb : ⊥ < b)
    (hc : b ≤ boundedCover lam κ μ M) :
    GroundWordCover θ κ lam (Carrier μ) ∧ cover θ κ lam ≤ μ ∧
      (cardinalCollapseTruth (cover θ κ lam) : PosetRO (AddPoset ρ θ)) = ⊥ := by
  rw [bounded_eq] at hc
  exact (named_omitted_coordinate_and_add ρ lam κ θ hρ h).2 hpow μ b M hb hc

#print Radii
#print Words
#print Preserves
#print Complete
#print Reduces
#print Split
#print interpret
#print NamedSupports
#print HostOn
#print NamedRetention
#print point
#print matrix
#print valid
#print labelCell
#print IU1631.typed
#print IU1632.Raw.reads
#print namedRun
#print represented
#print hit
#print boundedCover
#print namedCovers
#print family
#print IU1632.Raw.smallValue
#print Indexing
#print tables
#print matchesTable
#print Covers
#print GroundWordCover
#print cover
#print NamedLower
#check named_iff_covers
#check family_eq_matrix
#check named_omitted_coordinate_and_add
#check named_below
#check add_named_below
