import IU1637Interface

/-!
# §16.3.7 — cardinal preservation for the actual Cohen product

The concrete closure and chain bounds are those of `IU1637Cohen`.
The public no-collapse theorem applies to all old infinite cardinals,
including singular ones. The conclusion uses actual Boolean-valued names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU1637Cohen
open Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name

variable {ρ κ : Cardinal.{u}} {X : Type u}

/-- Below ρ the Cohen union decides the short graph. For longer
domains the regular target is at least ρ⁺, so the Cohen cc suffices. -/
theorem protects_of_cc (hρ : ρ.IsRegular)
    (cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (Cond ρ X) _))
    {τ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hτψ : τ < ψ) :
    Protects (Cond ρ X) (DeltaCount.Stage ψ) τ := by
  by_cases h : τ < ρ
  · exact Protects.of_closedBelow hψ hτψ h (closedBelow hρ)
  · have hlarge : succ ρ ≤ ψ := succ_le_of_lt ((le_of_not_gt h).trans_lt hτψ)
    exact Protects.of_cc hψ hτψ (SparseNames.cc_mono cc hlarge)

/-- Each individual graph name has zero Boolean value for being a
functional cover of an old infinite cardinal by a smaller ordinal. -/
theorem noSurjection {d : Ordinal.{u}} (hρ : ρ.IsRegular) (hpow : ρ ^< ρ ≤ ρ)
    (hκ : ℵ₀ ≤ κ) (hd : d < κ.ord) (F : Name (PosetRO (Cond ρ X))) :
    (SetFormula.bankFunctionTruth (check (ordPreset κ.ord)) (check (ordPreset d)) F ⊓
      SetFormula.bankCoverageTruth (check (ordPreset κ.ord)) (check (ordPreset d)) F) = ⊥ :=
  noInfiniteCardinalCollapse_of_regularCofinalGraph
    (fun hψ hτψ => protects_of_cc hρ (chainCondition hρ hpow) hψ hτψ) hκ hd F

/-- Full existential over domain names and graph names. -/
theorem noInfiniteCardinalCollapse (hρ : ρ.IsRegular) (hpow : ρ ^< ρ ≤ ρ)
    (hκ : ℵ₀ ≤ κ) :
    (cardinalCollapseTruth κ : PosetRO (Cond ρ X)) = ⊥ := by
  let N := Name (PosetRO (Cond ρ X))
  let A : N := check (ordPreset κ.ord)
  let R (J : N) := ⨆ F : N,
    SetFormula.bankFunctionTruth A J F ⊓ SetFormula.bankCoverageTruth A J F
  have hR : ∀ x y : N, beq x y ⊓ R x ≤ R y := by
    intro x y
    unfold R
    rw [inf_iSup_eq]
    exact iSup_mono fun F => predicate_inf (functionalGraph_domain_congr A F)
      (coversGraph_domain_congr A F) x y
  change allNameSome A R = ⊥
  rw [allNameSome_checkOrdinal κ.ord R hR]
  apply bot_unique
  apply iSup_le
  intro i
  apply iSup_le
  intro F
  exact (noSurjection hρ hpow hκ i.toOrd.property F).le

end IU1637Cohen


namespace IU1637
open Cardinal IU1637Cohen

/-- Apply the result with precisely θ columns of ρ bits. -/
theorem add_preserves {ρ θ : Cardinal.{u}} (hρ : ρ.IsRegular) (hpow : ρ ^< ρ ≤ ρ) :
    Preserves (AddPoset ρ θ) :=
  fun _ hκ => noInfiniteCardinalCollapse hρ hpow hκ

end IU1637
