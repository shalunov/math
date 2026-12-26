import IU156GroupHost
import Cut1639

/-! §16.3.9. A single rectangular receiver at the larger label cardinal
gives one internal host there for the smaller guests. The two sizes are
kept distinct until the host is cut down to its initial subgroups. -/
set_option autoImplicit false
set_option warningAsError true

open scoped Cardinal
open IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ δ : Cardinal.{u}}

/-- Realize both exponent laws at once. If the commutator exponent is
zero, divisibility forces the group exponent to be unrestricted as well.
For positive n the torsion slice also works when m is zero. -/
theorem mixed_pair (hk : ℵ₀ ≤ κ) (h : κ ≤ δ) {m n : ℕ}
    (hm : n ∣ m) (hc : n ∣ m.choose 2) (H : BoundedTensorCode δ n)
    (hH : ∀ A : BoundedTensorCode κ n, BoundedTensorReceives A H) :
    ∃ (G : Type u) (_ : Group G), #G ≤ δ ∧ GroupHost.Laws m n G ∧
      ∀ (X : Type u) [Group X], #X ≤ κ → GroupHost.Laws m n X →
        ∃ f : X →* G, Function.Injective f := by
  have hd := hk.trans h
  by_cases hn : n = 0
  · subst n
    have he : m = 0 := zero_dvd_iff.mp hm
    subst m
    let B := classTwoRectHost H hd
    let : Group B.val.verts := B.val.group
    refine ⟨B.val.verts, B.val.group, guest_size_of_boundedCode B.val,
      ⟨B.property, fun _ => pow_zero _, fun _ => pow_zero _⟩, ?_⟩
    rintro X inst hX ⟨ht, _, _⟩
    let A : ClassTwoCode κ := ⟨normalGroup X hX, normalGroup_classTwo hX ht⟩
    let : Group A.val.verts := A.val.group
    obtain ⟨T, hT⟩ := classTwo_requests_rectangle hk h A
    obtain ⟨f, hf⟩ := hT H (hH T)
    let e := normalGroupIso hX
    exact ⟨f.comp e.toMonoidHom, hf.comp e.injective⟩
  · let : AddCommGroup H.left.verts := H.left.agroup
    let : AddCommGroup H.right.verts := H.right.agroup
    let S := ExponentTensorHost H hm
    have hz : ExponentDivides n (commutator (DerivedTensorHost H)) :=
      passivePairing_derived_killed _ H.left.killed
    refine ⟨S, inferInstance, exponentTensorHost_card H hd hm,
      ⟨ClassTwo.subgroup PairingGroup.classTwo S,
        boundedSlice_exponent _ H.left.killed hm H.right.killed hc,
        GroupHost.derived_subgroup S hz⟩, ?_⟩
    rintro X inst hX ⟨ht, hp, hz'⟩
    obtain ⟨T, hT⟩ := boundedGroup_request_tensor ht (Nat.pos_of_ne_zero hn) hz' hk h hX
    obtain ⟨f, hf⟩ := hT H (hH T)
    have hmem (x : X) : f x ∈ S :=
      (boundedSlice_iff _ H.left.killed hm H.right.killed hc (f x)).mpr
        (by rw [← map_pow, hp, map_one])
    exact ⟨f.codRestrict S hmem, fun _ _ h' => hf (congrArg Subtype.val h')⟩

/-- The host and all guests satisfy the full set of original equations. -/
theorem mixed_host {E : Equations} (hk : ℵ₀ ≤ κ) (h : κ ≤ δ) (hl : GroupLaw.{u} E)
    (H : BoundedTensorCode δ (GroupLaws.n E))
    (hH : ∀ A : BoundedTensorCode κ (GroupLaws.n E), BoundedTensorReceives A H) :
    ∃ (G : Type u) (_ : Group G), #G ≤ δ ∧ GroupModels E G ∧ ReceivesAll κ E G := by
  obtain ⟨G, inst, hG, hL, hR⟩ := mixed_pair hk h (GroupLaws.n_dvd_m E)
    (GroupLaws.n_dvd_choose E) H hH
  exact ⟨G, inst, hG, (GroupLaws.variety_iff E hl).mpr hL,
    fun X _ hX hE => hR X hX ((GroupLaws.variety_iff E hl).mp hE)⟩

end IU1639
