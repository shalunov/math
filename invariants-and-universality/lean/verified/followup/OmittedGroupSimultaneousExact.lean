module
public import OmittedGroupPoolExact

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup

open scoped Cardinal
noncomputable section

/-- Actual separating group homomorphisms, no size bound on their source. -/
structure SeparatedBySmallGroups (H : Type u) [Group H] (K : Cardinal.{u}) where
  keys : Type u
  targets : keys → Type u
  groups : ∀ j, Group (targets j)
  keyCard : #keys ≤ K
  targetCard : ∀ j, #(targets j) ≤ K
  homs : ∀ j, letI := groups j; H →* targets j
  detects : ∀ x : H, x ≠ 1 → ∃ j, letI := groups j; homs j x ≠ 1

/-- The larger-target, simultaneously killed central element assertion
of 16.4.8, with the original common locally finite guest profile. -/
theorem one_central_element_killed_by_separated_receivers {delta K : Cardinal.{u}}
    (hdelta : ℵ₀ ≤ delta) (hK : K = 2 ^ delta) (hsing : K.IsSingular)
    {p : ℕ} (hp : Nat.Prime p) {I : Type u} (H : I → Type u) [∀ i, Group (H i)]
    (hI : #I ≤ K) (d : ∀ i, SeparatedBySmallGroups (H i) K) :
    ∃ (S : Type u) (inst : Group S), letI := inst
      GroupShape (S := S) (Order.succ K.ord.cof) p ∧
        ∃ z : S, z ∈ Subgroup.center S ∧ orderOf z = p ∧
          ∀ (i : I) (f : S →* H i), f z = 1 := by
  let J := Σ i, (d i).keys
  let A (k : J) := (d k.1).targets k.2
  let _ (k : J) : Group (A k) := (d k.1).groups k.2
  obtain ⟨S, inst, hS, z, hz, hzord, hkill⟩ :=
    one_central_element_killed_by_small_receivers hdelta hK hsing hp A
      (pooled_carrier_le (fun i => (d i).keys) hsing.aleph0_le hI (fun i => (d i).keyCard))
      (fun k => (d k.1).targetCard k.2)
  refine ⟨S, inst, hS, z, hz, hzord, ?_⟩
  let _ := inst
  intro i f
  by_contra h
  obtain ⟨j, hj⟩ := (d i).detects (f z) h
  let _ : Group ((d i).targets j) := (d i).groups j
  exact hj (hkill ⟨i, j⟩ ((d i).homs j |>.comp f))

/-- Ordinary group omission of 16.4.7 for a whole list of small groups. -/
theorem locally_finite_group_omitted_by_small_list {delta K : Cardinal.{u}}
    (hdelta : ℵ₀ ≤ delta) (hK : K = 2 ^ delta) (hsing : K.IsSingular)
    {p : ℕ} (hp : Nat.Prime p) {I : Type u} (A : I → Type u) [∀ i, Group (A i)]
    (hI : #I ≤ K) (hA : ∀ i, #(A i) ≤ K) :
    ∃ (S : Type u) (inst : Group S), letI := inst
      GroupShape (S := S) (Order.succ K.ord.cof) p ∧
        ∀ i, ¬∃ f : S →* A i, Function.Injective f := by
  obtain ⟨S, inst, hS, z, _, horder, hkill⟩ :=
    one_central_element_killed_by_small_receivers hdelta hK hsing hp A hI hA
  let _ := inst
  refine ⟨S, inst, hS, fun i ⟨f, hf⟩ => hp.ne_one ?_⟩
  have hz : z = 1 := hf ((hkill i f).trans (map_one f).symm)
  exact horder.symm.trans (by rw [hz, orderOf_one])

end
end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.one_central_element_killed_by_separated_receivers
#print axioms InvariantsUniversality.OmittedGroup.locally_finite_group_omitted_by_small_list
