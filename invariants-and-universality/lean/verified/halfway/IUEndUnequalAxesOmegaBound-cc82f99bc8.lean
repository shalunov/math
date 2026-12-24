import IUEndBoundingPrinted
import UnequalAxesExact

open Set Function Filter Cardinal Ordinal Order MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
noncomputable section
universe u

private def omegaLabels : ULift.{u} ℕ ≃o Label (ℵ₀ : Cardinal.{u}) := by
  apply OrderIso.ofRelIsoLT
  apply Classical.choice
  apply Ordinal.type_eq.1
  rw [Ordinal.type_lt_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0,
    Ordinal.type_toType, Cardinal.ord_aleph0]

private def encodeOmegaFunction (f : ℕ→ℕ) : Label (ℵ₀ : Cardinal.{u}) → Label (ℵ₀ : Cardinal.{u}) :=
  fun x => omegaLabels.{u} (ULift.up (f (omegaLabels.{u}.symm x).down))

private def decodeOmegaFunction (f : Label (ℵ₀ : Cardinal.{u}) → Label (ℵ₀ : Cardinal.{u})) : ℕ→ℕ :=
  fun n => (omegaLabels.{u}.symm (f (omegaLabels.{u} (ULift.up n)))).down

private theorem decode_encodeOmegaFunction (f : ℕ→ℕ) :
    decodeOmegaFunction (encodeOmegaFunction.{u} f)=f := by
  funext n
  simp [decodeOmegaFunction, encodeOmegaFunction]

private theorem encode_decodeOmegaFunction
    (f : Label (ℵ₀ : Cardinal.{u}) → Label (ℵ₀ : Cardinal.{u})) :
    encodeOmegaFunction (decodeOmegaFunction f)=f := by
  funext x
  change omegaLabels.{u} (ULift.up (omegaLabels.{u}.symm
    (f (omegaLabels.{u} (ULift.up (omegaLabels.{u}.symm x).down)))).down) = f x
  have e (y : ULift.{u} ℕ) : ULift.up y.down = y := rfl
  rw [e, OrderIso.apply_symm_apply, e, OrderIso.apply_symm_apply]

private theorem eventually_ordinal_omega_iff (f g : ℕ→ℕ) :
    EventuallyDominates (encodeOmegaFunction.{u} g) (encodeOmegaFunction.{u} f) ↔
      printedEventuallyDominated f g := by
  let e := omegaLabels.{u}
  rw [printedEventuallyDominated,Filter.eventually_atTop]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨(e.symm b).down,fun n hn=>?_⟩
    have t : b≤e (ULift.up n) := by
      apply e.symm.le_iff_le.1
      rw [OrderIso.symm_apply_apply]
      exact hn
    have d := h (e (ULift.up n)) t
    change e (ULift.up (f (e.symm (e (ULift.up n))).down)) ≤
      e (ULift.up (g (e.symm (e (ULift.up n))).down)) at d
    rw [OrderIso.symm_apply_apply] at d
    exact e.le_iff_le.1 d
  · rintro ⟨m,hm⟩
    refine ⟨e (ULift.up m),fun x hx=>?_⟩
    have hx' : e (ULift.up m)≤e (e.symm x) := by rwa [OrderIso.apply_symm_apply]
    have hm' : m≤(e.symm x).down := e.le_iff_le.1 hx'
    exact e.monotone (hm _ hm')

theorem printed_omega_bounding_number_agrees :
    boundingNumber (ℵ₀ : Cardinal.{u})=Cardinal.lift.{u} printedBoundingNumber := by
  have amin := boundingNumber_is_least_unbounded_set (mu:=(ℵ₀:Cardinal.{u})) le_rfl
  obtain ⟨F,eqF,hF⟩ := printedBoundingNumber_hasUnbounded
  let HF : ULift.{u} F → Label (ℵ₀ : Cardinal.{u}) → Label (ℵ₀ : Cardinal.{u}) :=
    fun k=>encodeOmegaFunction k.down.val
  have hHF : UnboundedFamily HF := by
    rintro ⟨g,hg⟩
    refine hF ⟨decodeOmegaFunction g,fun f hf=>?_⟩
    apply (eventually_ordinal_omega_iff.{u} f (decodeOmegaFunction g)).1
    rw [encode_decodeOmegaFunction]
    exact hg (ULift.up (⟨f,hf⟩ : F))
  have h₁ : boundingNumber (ℵ₀:Cardinal.{u})≤Cardinal.lift.{u} printedBoundingNumber := by
    calc
      _ ≤ Cardinal.mk (ULift.{u} F) :=
        csInf_le (OrderBot.bddBelow _)
          (show Cardinal.mk (ULift.{u} F) ∈ BoundingSizes (ℵ₀ : Cardinal.{u}) from
            ⟨ULift.{u} F,HF,rfl,hHF⟩)
      _ = Cardinal.lift.{u} printedBoundingNumber := by rw [Cardinal.mk_uLift,eqF]
  have amin' : ∃ S : Set (Label (ℵ₀ : Cardinal.{u})→Label (ℵ₀ : Cardinal.{u})),
      Cardinal.mk S=boundingNumber (ℵ₀:Cardinal.{u}) ∧ UnboundedFamily (fun f : S=>f.val) := amin.1
  obtain ⟨S,eqS,hS⟩ := amin'
  let G := Set.range (fun f : S=>decodeOmegaFunction f.val)
  have hG : printedUnboundedFamily G := by
    rintro ⟨g,hg⟩
    refine hS ⟨encodeOmegaFunction g,fun f=>?_⟩
    have h := (eventually_ordinal_omega_iff.{u} _ _).2 (hg _ (mem_range_self f))
    rwa [encode_decodeOmegaFunction] at h
  have sG : Surjective (fun f : S=>(⟨decodeOmegaFunction f.val,mem_range_self f⟩ : G)) := by
    rintro ⟨_,f,rfl⟩
    exact ⟨f,rfl⟩
  have lG := Cardinal.lift_mk_le_lift_mk_of_surjective sG
  rw [Cardinal.lift_uzero,eqS] at lG
  exact h₁.antisymm ((Cardinal.lift_le.2 (printedBoundingNumber_le_of_unbounded hG)).trans lG)

#print axioms printed_omega_bounding_number_agrees
end
end InvariantsUniversality.Chapter18
