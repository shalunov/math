module
public import CycleAdic
public import CycleRational
public import CycleSection
public import CycleDivisible
public import CycleCombine

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 512

open KunenBorel
set_option maxHeartbeats 700000

/-! The genuine target group L of §16.2.6. All four forms have the
same input group L^ω before they are combined on disjoint blocks. -/

scoped instance adic_std : StandardBorelSpace Adic := baddAdic.std
abbrev P := Paired Adic
abbrev L := FixedAmbient × RAxis × H UAxis × P

theorem baddP : BorelAddStructure P := by
  obtain ⟨h,m,n⟩ := records_borel (d := tagValue Adic) measurable_fst (tags_lt Adic)
    baddAdic.add baddAdic.neg
  exact ⟨h,m,n⟩

theorem baddL : BorelAddStructure L :=
  baddFixedAmbient.prod (baddCompletion.prod (baddRootAxis.prod baddP))

/-- Lift the identity using basis letters, with an arbitrary extra tag.
Only the projection is required to be measurable. -/
def putAdic : Adic →ₗ[ℤ] P :=
  (guestBasis Adic).guestLift (tagValue Adic) LinearMap.id
    (fun i => ((guestBasis Adic).g i, default)) (fun _ => rfl)

def readP : (ℕ → L) →ₗ[ℤ] P :=
  (AddMonoidHom.mk' (fun z : ℕ → L => (z 0).2.2.2) (fun _ _ => rfl)).toIntLinearMap

def putP : P →ₗ[ℤ] (ℕ → L) :=
  LinearMap.pi fun _ =>
    (LinearMap.inr ℤ FixedAmbient _).comp
      ((LinearMap.inr ℤ RAxis _).comp (LinearMap.inr ℤ (H UAxis) P))

theorem readP_measurable : Measurable readP := (measurable_pi_apply 0).snd.snd.snd

variable {K : Type} {n : ℕ}

theorem fixed_free_factor (b : FixedForm K n Adic Adic) :
    FixedForm K n (ℕ → L) RAxis := by
  have h := b.output (LinearMap.snd ℤ Bhat RAxis) measurable_snd
    (LinearMap.inr ℤ Bhat RAxis) (fun _ => rfl)
  have mp : Measurable (adicProj (tagValue Adic)) := measurable_subtype_coe.snd
  exact (h.input (adicProj (tagValue Adic)) mp putAdic (fun _ => rfl)).input
    readP readP_measurable putP (fun _ => rfl)

theorem fixed_paired_factor (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (b : FixedForm K n Adic Adic) : FixedForm K n (ℕ → L) P := by
  let s (x : Adic) : Tags Adic := (x,default)
  have hs : RightInverse s (tagValue Adic) := fun _ => rfl
  have h := rational_records hk hkc hK hs measurable_fst (measurable_id.prodMk measurable_const)
    (tags_lt Adic) baddAdic.add baddAdic.neg b
  exact h.input readP readP_measurable putP (fun _ => rfl)


theorem fixed_root_factor (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (b : FixedForm K n Adic Adic) : FixedForm K n (ℕ → L) (H UAxis) := by
  let _ := baddBhat.std
  have u := b.output (LinearMap.fst ℤ Bhat RAxis) measurable_fst
    (LinearMap.inl ℤ Bhat RAxis) (fun _ => rfl)
  have v := rational_records hk hkc hK sectionDigits_rightInverse (tail_measurable 0)
    sectionDigits_measurable (labels_measurable_lt UAxis) baddBhat.add baddBhat.neg u
  have w := v.output rootEquiv.symm.toAddMonoidHom.toIntLinearMap rootEquiv_bimeasurable.2
    rootEquiv.toAddMonoidHom.toIntLinearMap rootEquiv.symm_apply_apply
  exact w.input readP readP_measurable putP (fun _ => rfl)

/-- §16.2.6, lines 2956–63. A single map on the countable power
of the very same group as the target, for the prescribed arity. -/
theorem fixed_endomorphism_family (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) : FixedForm K n (ℕ → L) L := by
  have b := fixed_adic hk hkc hK n
  have d : FixedForm K n (ℕ → L) FixedAmbient := fixed_divisible_factor P hk hkc hK n
  exact d.pair ((fixed_free_factor b).pair
    ((fixed_root_factor hk hkc hK b).pair (fixed_paired_factor hk hkc hK b)))

#print axioms baddL
#print axioms fixed_free_factor
#print axioms fixed_paired_factor
#print axioms fixed_root_factor
#print axioms fixed_endomorphism_family
end
end InvariantsUniversality.BorelCycles
