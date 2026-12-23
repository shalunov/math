module
public import JointGroupsBoundedTensorLowerExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem boundedDerived_tensor_covers_iff {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n) (q : Cardinal.{u}) :
    BoundedDerivedCover n a b q ↔ BoundedTensorCover n a b q := by
  let read (H : DerivedBoundedCode b n) :=
    boundedTensorRead H.val H.property.1 H.property.2 (ha.trans hab)
  choose ask hAsk using derived_to_tensor_host ha hab hn
  exact ⟨cofinalAt_of_coding (fun A : BoundedTensorCode a n => tensorGuestDerived A ha) read
      (fun A H => normalPaddedGuest_reads_tensor A H.val H.property.1 H.property.2 ha hab) q,
    cofinalAt_of_coding ask (fun H => derivedTensorHostCode H (ha.trans hab)) hAsk q⟩

theorem boundedExponent_tensor_covers_iff {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {e : ℕ} (he : 0 < e) (q : Cardinal.{u}) :
    BoundedExponentCover e a b q ↔ BoundedTensorCover (Nat.gcd e (e.choose 2)) a b q := by
  let n := Nat.gcd e (e.choose 2)
  have h₁ : n ∣ e := Nat.gcd_dvd_left _ _
  have h₂ : n ∣ e.choose 2 := Nat.gcd_dvd_right _ _
  let read (H : ExponentBoundedCode b e) :=
    letI := H.val.group
    boundedTensorRead H.val H.property.1 (derived_exponent_of_group_exponent H.property.1 H.property.2)
      (ha.trans hab)
  choose ask hAsk using exponent_to_tensor_host ha hab he
  refine ⟨cofinalAt_of_coding (fun A : BoundedTensorCode a n => tensorGuestExponent A ha h₁ h₂) read
      (fun A H h => ?_) q,
    cofinalAt_of_coding ask (fun H => exponentTensorHostCode H (ha.trans hab) h₁ h₂) hAsk q⟩
  let : Group H.val.verts := H.val.group
  exact normalPaddedGuest_reads_tensor A H.val H.property.1
    (derived_exponent_of_group_exponent H.property.1 H.property.2) ha hab h

/-- The bounded internal identity (15.4.3, uni:bounded), at every
infinite guest and host bound. All three tensor sorts separately
obey the exponent restriction; group hosts in each identity are
in the corresponding class. -/
theorem bounded_internal_universality {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (∀ n : ℕ, 2 ≤ n →
      sInf {q | BoundedDerivedCover n a b q} = sInf {q | BoundedTensorCover n a b q}) ∧
    (∀ e : ℕ, 3 ≤ e →
      sInf {q | BoundedExponentCover e a b q} =
        sInf {q | BoundedTensorCover (Nat.gcd e (e.choose 2)) a b q}) := by
  constructor
  · intro n hn
    exact congrArg sInf (Set.ext fun q => boundedDerived_tensor_covers_iff ha hab (by omega) q)
  · intro e he
    exact congrArg sInf (Set.ext fun q => boundedExponent_tensor_covers_iff ha hab (by omega) q)

#print axioms boundedDerived_tensor_covers_iff
#print axioms boundedExponent_tensor_covers_iff
#print axioms bounded_internal_universality
end
end IU.Root.Ch17.JointGroups
