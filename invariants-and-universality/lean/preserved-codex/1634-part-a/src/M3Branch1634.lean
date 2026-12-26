import Named1634
import M3Labels1634
import ProductPower1634

/-! §16.3.4(a), LMSW after Cor. 6.13.
The Boolean algebra in the conclusion is the regular-open completion
of the actual two forcings, not a Boolean algebra supplied as input. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order IU1631 IU1632 EastonGround EastonBV
universe u

abbrev Four := faces 3 K3.{u}
abbrev dropAt (i : Fin 4) (x : Fin 4 → C K3.{u}) : Fin 3 → C K3.{u} :=
  Four.project PUnit.unit ⟨i⟩ x

theorem fourProjections (x : Fin 4 → C K3.{u}) :
    (dropAt 0 x 0, dropAt 0 x 1, dropAt 0 x 2) = (x 1,x 2,x 3) ∧
    (dropAt 1 x 0, dropAt 1 x 1, dropAt 1 x 2) = (x 0,x 2,x 3) ∧
    (dropAt 2 x 0, dropAt 2 x 1, dropAt 2 x 2) = (x 0,x 1,x 3) ∧
    (dropAt 3 x 0, dropAt 3 x 1, dropAt 3 x 2) = (x 0,x 1,x 2) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem namedInM2 {κ : Cardinal.{u}} {n : ℕ} (hκ : ℵ₀ ≤ κ) (h : U κ n) :
    ∃ D : Name R, (faces n κ).coversTruth κ (1 : Cardinal.{u}).ord D = ⊤ := by
  obtain ⟨F,hF⟩ := h
  apply namedFaces hκ (fun z => pureColor R (F z))
  intro A
  obtain ⟨L,hL⟩ := hF A
  refine ⟨L,fun x z p hp c => ?_⟩
  rcases eq_or_ne (F z) c with he|hn
  · rw [← he]
    exact inf_le_left.trans (hL x z p hp)
  · have ha := ((pureColor R (F z)).apart hn).le_bot
    rw [pureColor_at,top_inf_eq] at ha
    exact inf_le_right.trans (ha.trans bot_le)

theorem m3Decoder (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) :
    ∃ D : Name (PosetRO M3.{u}), Four.coversTruth K3 (1 : Cardinal.{u}).ord D = ⊤ := by
  obtain ⟨F,hF⟩ := productFaces inf3 (lowPowers hCH).2.2 (fourFaces hCH).2.2
  exact namedFaces inf3 F hF

/-- The named single-decoder statements quantify over arbitrary W-name
targets, including ones typed only below a proper condition. -/
abbrev One (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) (n : ℕ) : Prop :=
  ∃ D : Name B, (faces n κ).coversTruth κ (1 : Cardinal.{u}).ord D = ⊤

structure PartA : Prop where
  firstForcing : M2Facts.{u}
  first : One R.{u} K1 1
  second : One R.{u} K2 2
  third : One R.{u} K3 3
  cohenSize : #(Add K3.{u}) = K3
  cohenCC : DeltaCount.ChainCondition K1 (@SparseNames.Compatible (Add K3.{u}) _)
  transfer : Result (PosetRO (Add K3.{u})) K3
  preserved : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO M3) = ⊥
  continuum : Power (PosetRO M3.{u}) ℵ₀ K3
  finalDecoder : One (PosetRO M3.{u}) K3 3

theorem m3FromCH (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) : PartA.{u} := by
  obtain ⟨h1,h2,h3⟩ := fourFaces hCH
  have hω := (lowPowers hCH).2.2
  exact ⟨m2Facts hCH hω,namedInM2 inf1 h1,namedInM2 inf2 h2,namedInM2 inf3 h3,
    add_size inf3,add_ccc _,add_transfer inf3 hω,
    productPreserved K3 hCH m2Closed (m2CC hCH),
    productContinuum hCH m2Closed (m2CC hCH) ((lt_succ _).trans (lt_succ _)) hω,
    m3Decoder hCH⟩

theorem lmsw56_a (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    PartA.{u} := m3FromCH (hGCH _ le_rfl)

end IU1634
#print axioms IU1634.fourProjections
#print axioms IU1634.m3Decoder
#print axioms IU1634.lmsw56_a
