import Native1638
import Decoder1638
import WLeast1638

/-! Theorem §16.3.8 (uni:cohen), lines 3458–3498. All quantification in
the conclusion is on the original Add(ω,θ) regular-open completion.
The independent §16.3.7 interface is used at its ordinary Cohen head. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround EastonBV IU1637Cohen IU.Root.Packing
universe u
variable {a b θ τ : Cardinal.{u}} {r : ℕ} {X : Type u}

def standard (h : Radii ℵ₀ a b θ) : RO θ ≃o AddRO θ :=
  completionIso (addIso le_rfl h)

theorem price_preserved (h : Radii ℵ₀ a b θ) :
    (cardinalCollapseTruth (price θ b a) : AddRO θ) = ⊥ := by
  rcases price_gap h with e | he
  · rw [e,IU1631.one_preserved]
  · exact IU1637.add_preserves isRegular_aleph0 (powerlt_aleph0 le_rfl).le _ he

/-- The column identification commutes with the literal restriction.
Thus the supports supplied by §16.3.7 work unchanged for the decoder. -/
theorem add_restrict (h : Radii ℵ₀ a b θ) (S : Set (Word ℵ₀ θ)) (p : Cohen ℵ₀ θ) :
    addIso le_rfl h (IU1637Cohen.restrict (coords S) p) =
      IU1637Cohen.restrict (IU1637.addCoords (columns le_rfl h) S) (addIso le_rfl h p) := by
  apply graph_ext
  rfl

theorem supported_back (h : Radii ℵ₀ a b θ) {S : Set (Word ℵ₀ θ)} {c : AddRO θ}
    (hc : Supported (IU1637.addCoords (columns le_rfl h) S) c) :
    Supported (coords S) ((standard h).symm c) := by
  intro p hp
  apply (standard h).le_symm_apply.2
  have h₀ := (standard h).le_symm_apply.1 hp
  unfold standard at h₀ ⊢
  rw [completionIso_condition] at h₀
  rw [completionIso_condition, add_restrict]
  exact hc _ h₀

/-- A single list on Add supplies both inequalities with its original index.
Only the ground decoder argument changes to the repeated-column coordinates. -/
theorem lower_of_addLower (h : Radii ℵ₀ a b θ) (hpow : b ^ ℵ₀ = b)
    (h₇ : IU1637.AddLower ℵ₀ a b θ) (hr : 2 ≤ r)
    (hX : 2 ≤ #X) {p : AddRO θ} (hp : ⊥ < p)
    (hf : Budget p r a b X τ) : price θ b a ≤ τ := by
  have hb := ((Order.le_succ _).trans h.repeats).trans h.guest
  obtain ⟨J,hJ,D,hD⟩ := reduce_binary hr hb hX p hf
  have hp' : ⊥ < (standard h).symm p :=
    (standard h).symm.map_bot.symm.trans_lt ((standard h).symm.strictMono hp)
  obtain ⟨S,hS,hs,_,hc⟩ := native_cover_lower h h₇ hp hD
  exact (max_le (ground_lower h hpow hp' (covers_iso (standard h).symm hD)
    S hS (fun j i k => supported_back h (hs j i k))) hc).trans hJ

theorem upper_add (h : Radii ℵ₀ a b θ) (hpow : b ^ ℵ₀ = b)
    (hr : 2 ≤ r) [Nonempty X] (hX : #X ≤ b) (p : AddRO θ)
    (ht : price θ b a ≤ τ) : Budget p r a b X τ := by
  have h₀ := upper h hpow hr hX ((standard h).symm p)
  obtain ⟨J,hJ,H,hH⟩ := (budget_iso (standard h).symm p r a b X _).mp h₀
  exact ⟨J,hJ.trans ht,H,hH⟩

theorem spectrum_of_addLower (h : Radii ℵ₀ a b θ) (hpow : b ^ ℵ₀ = b)
    (h₇ : IU1637.AddLower ℵ₀ a b θ) (hr : 2 ≤ r) (p : AddRO θ)
    (hp : ⊥ < p) : Spectrum p r a b θ := by
  have hb := ((Order.le_succ _).trans h.repeats).trans h.guest
  have : Nonempty (Slot b) := slot_nonempty hb
  have hbits : #(Bitslot.{u}) = 2 := by simp
  have hb₂ : 2 ≤ b := (ofNat_lt_aleph0 (n := 2)).le.trans hb
  have exactCost (X : Type u) [Nonempty X] (h₂ : 2 ≤ #X) (hX : #X ≤ b) :
      U p r a b X = price θ b a ∧ ∀ τ, Budget p r a b X τ ↔ price θ b a ≤ τ := by
    have hiff (τ) : Budget p r a b X τ ↔ price θ b a ≤ τ :=
      ⟨lower_of_addLower h hpow h₇ hr h₂ hp, upper_add h hpow hr hX p⟩
    refine ⟨?_, hiff⟩
    have hat := (hiff (price θ b a)).mpr le_rfl
    exact le_antisymm (csInf_le' hat)
      (le_csInf ⟨_,hat⟩ (fun τ ht => (hiff τ).mp ht))
  have u := exactCost Bitslot.{u} hbits.ge (hbits.trans_le hb₂)
  have v := exactCost (Slot b) (hb₂.trans_eq (mk_ord_toType b).symm) (mk_ord_toType b).le
  exact ⟨u.1,v.1,u.2,v.2⟩

/-- Both least lengths are forced, even against variable shorter ordinal
names. The numerical equations hold below every positive condition. -/
def CohenSpectrum (a b θ : Cardinal.{u}) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ p : AddRO θ, ⊥ < p →
      WU p r a b 2 = WU p r a b b ∧
      WU p r a b b = max (ArrayNumber 2 a b (Slot b)) (C θ b a)) ∧
    WleastTruth (AddRO θ) r a b 2 (max (ArrayNumber 2 a b (Slot b)) (C θ b a)) = ⊤ ∧
    WleastTruth (AddRO θ) r a b b (max (ArrayNumber 2 a b (Slot b)) (C θ b a)) = ⊤

theorem cohen_of_addLower (ha : ℵ₀ < a) (hab : a ≤ b) (hbθ : b ≤ θ)
    (hpow : b ^ ℵ₀ = b) (h₇ : IU1637.AddLower ℵ₀ a b θ) :
    CohenSpectrum a b θ := by
  let h : Radii ℵ₀ a b θ := ⟨Order.succ_le_of_lt ha,hab,hbθ⟩
  let z := zeroSlot (ha.le.trans hab)
  intro r hr
  have hs := spectrum_of_addLower h hpow h₇ hr
  refine ⟨fun p hp => ?_, WleastTruth_of_spectrum z (price_preserved h) hs⟩
  have hu := (U_bits_eq_WU (p := p) (r := r) (a := a) z).symm.trans (hs p hp).binary
  have hv := (U_eq_WU (p := p) (r := r) (a := a) z z).symm.trans (hs p hp).full
  exact ⟨hu.trans hv.symm,hv⟩

end IU1638
end
#print axioms IU1638.price_preserved
#print axioms IU1638.supported_back
#print axioms IU1638.lower_of_addLower
#print axioms IU1638.upper_add
#print axioms IU1638.spectrum_of_addLower
#print axioms IU1638.cohen_of_addLower
