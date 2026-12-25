import IUPrinted15122ActualStoneBooleanPowerOrdinaryEmbeddingObservation

open Set Topology

namespace InvariantsUniversality.ResidualDetector.BooleanPower
open StonePoint

universe u v
noncomputable section

variable {σ : Signature.{v}} {A H : Type u} [AlgebraOf σ A] [AlgebraOf σ H]
variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C]

def switchedPower (b : B) (z w : A) : BooleanPower B A :=
  (twoCell (σ := σ) b).toFun (z,w)

def baselinePower (w : A) : BooleanPower B A := (constHom (σ := σ)).toFun w

/-- Literal visible clopen coordinate of the printed detector. -/
def visible (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (π : Hom σ A H)
    (b : B) (z w : A) : Set (StonePoint C) :=
  {p | π.toFun (j.toFun (switchedPower (σ := σ) b z w) p) ≠
    π.toFun (j.toFun (baselinePower (σ := σ) w) p)}

theorem visible_isClopen (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (π : Hom σ A H) (b : B) (z w : A) : IsClopen (visible j π b z w) := by
  let f := (j.toFun (switchedPower (σ := σ) b z w)).map π.toFun
  let g := (j.toFun (baselinePower (σ := σ) w)).map π.toFun
  let t : Set (H × H) := {x | x.1 ≠ x.2}
  have h : IsLocallyConstant (fun p : StonePoint C => (f p,g p)) :=
    f.isLocallyConstant.prodMk g.isLocallyConstant
  change IsClopen ((fun p : StonePoint C => (f p,g p)) ⁻¹' t)
  exact ⟨⟨h tᶜ⟩,h t⟩

theorem mask_join (b c : B) (p : StonePoint B) :
    mask (b ⊔ c) p = (mask b p || mask c p) := by
  apply Bool.eq_iff_iff.mpr
  change mask (b ⊔ c) p = true ↔ (mask b p || mask c p) = true
  rw [mask_true (b ⊔ c) p,Bool.or_eq_true_iff,mask_true b p,mask_true c p,p.sup_mem]

theorem threeCell_first_only (b c : B) (z w : A) :
    (threeCell (σ := σ) b c).toFun (z,w,w) = switchedPower (σ := σ) b z w := by
  apply LocallyConstant.ext
  intro p
  change ((threeCell (σ := σ) b c).toFun (z,w,w)) p =
    ((twoCell (σ := σ) b).toFun (z,w)) p
  rw [threeCell_apply,twoCell_apply]
  cases mask b p <;> cases mask c p <;> rfl

theorem threeCell_second_only {b c : B} (hd : b ⊓ c = ⊥) (z w : A) :
    (threeCell (σ := σ) b c).toFun (w,z,w) = switchedPower (σ := σ) c z w := by
  apply LocallyConstant.ext
  intro p
  change ((threeCell (σ := σ) b c).toFun (w,z,w)) p =
    ((twoCell (σ := σ) c).toFun (z,w)) p
  rw [threeCell_apply,twoCell_apply]
  cases eb : mask b p with
  | false => rfl
  | true =>
    cases ec : mask c p with
    | false => rfl
    | true => exact (p.never_two_disjoint hd ⟨(mask_true b p).mp eb,(mask_true c p).mp ec⟩).elim

theorem threeCell_both (b c : B) (z w : A) :
    (threeCell (σ := σ) b c).toFun (z,z,w) = switchedPower (σ := σ) (b ⊔ c) z w := by
  apply LocallyConstant.ext
  intro p
  change ((threeCell (σ := σ) b c).toFun (z,z,w)) p =
    ((twoCell (σ := σ) (b ⊔ c)).toFun (z,w)) p
  rw [threeCell_apply,twoCell_apply,mask_join]
  cases mask b p <;> cases mask c p <;> rfl

theorem threeCell_baseline (b c : B) (w : A) :
    (threeCell (σ := σ) b c).toFun (w,w,w) = baselinePower (σ := σ) (B := B) w := by
  apply LocallyConstant.ext
  intro p
  change ((threeCell (σ := σ) b c).toFun (w,w,w)) p = w
  rw [threeCell_apply]
  cases mask b p <;> cases mask c p <;> rfl

private def swapFirstTwo : Hom σ (A × (A × A)) (A × (A × A)) where
  toFun a := (a.2.1,a.1,a.2.2)
  preserves _ _ := rfl

/-- The actual transfer after the two disjoint switches have been
shown not to be simultaneously visible at one coordinate. No slice is
assumed to be a homomorphism. The remaining original modular
commutator argument supplies the non-simultaneity hypothesis. -/
theorem visible_disjoint_join_from_modular_kernel
    [IsModularLattice (Congruence σ (A × (A × A)))]
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (π : Hom σ A H)
    {b c : B} (hd : b ⊓ c = ⊥) (z w : A) (p : StonePoint C)
    (hn : ¬ (p ∈ visible j π b z w ∧ p ∈ visible j π c z w)) :
    p ∈ visible j π (b ⊔ c) z w ↔ p ∈ visible j π b z w ∨ p ∈ visible j π c z w := by
  let h := observedThreeCell j π b c p
  have h₀ : h.toFun (w,w,w) = π.toFun (j.toFun (baselinePower (σ := σ) w) p) := by
    simp only [h,observedThreeCell_apply,threeCell_baseline]
  have h₁ : h.toFun (z,w,w) = π.toFun (j.toFun (switchedPower (σ := σ) b z w) p) := by
    simp only [h,observedThreeCell_apply,threeCell_first_only]
  have h₂ : h.toFun (w,z,w) = π.toFun (j.toFun (switchedPower (σ := σ) c z w) p) := by
    simp only [h,observedThreeCell_apply,threeCell_second_only hd]
  have h₃ : h.toFun (z,z,w) = π.toFun (j.toFun (switchedPower (σ := σ) (b ⊔ c) z w) p) := by
    simp only [h,observedThreeCell_apply,threeCell_both]
  change π.toFun (j.toFun (switchedPower (σ := σ) b z w) p) ≠
      π.toFun (j.toFun (baselinePower (σ := σ) w) p) ∧
    π.toFun (j.toFun (switchedPower (σ := σ) c z w) p) ≠
      π.toFun (j.toFun (baselinePower (σ := σ) w) p) → False at hn
  rw [←h₀,←h₁,←h₂] at hn
  change (π.toFun (j.toFun (switchedPower (σ := σ) (b ⊔ c) z w) p) ≠
      π.toFun (j.toFun (baselinePower (σ := σ) w) p)) ↔
    (π.toFun (j.toFun (switchedPower (σ := σ) b z w) p) ≠
      π.toFun (j.toFun (baselinePower (σ := σ) w) p)) ∨
    (π.toFun (j.toFun (switchedPower (σ := σ) c z w) p) ≠
      π.toFun (j.toFun (baselinePower (σ := σ) w) p))
  rw [←h₀,←h₁,←h₂,←h₃]
  by_cases hb : h.toFun (z,w,w) = h.toFun (w,w,w)
  · have e := (h.coordinate_kernel_independent_background z w (w,w) (z,w)).mp hb
    rw [show h.toFun (z,z,w) = h.toFun (w,z,w) from e]
    simp [hb]
  · have hc : h.toFun (w,z,w) = h.toFun (w,w,w) :=
      Classical.byContradiction (fun hc => hn ⟨hb,hc⟩)
    let g := compose h (swapFirstTwo (σ := σ) (A := A))
    have e := (g.coordinate_kernel_independent_background z w (w,w) (z,w)).mp
      (show g.toFun (z,w,w) = g.toFun (w,w,w) from hc)
    rw [show h.toFun (z,z,w) = h.toFun (z,w,w) from e]
    simp [hc]

end
end InvariantsUniversality.ResidualDetector.BooleanPower

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.visible_isClopen
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.visible_disjoint_join_from_modular_kernel
