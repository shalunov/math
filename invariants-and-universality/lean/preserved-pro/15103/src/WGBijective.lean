import WGroupDefs

/-! A single block with exactly #I distinct generators. -/
namespace Width
open Cardinal
open scoped commutatorElement
universe u

def SharpOneGroup (G I : Type u) [Group G] : Prop :=
  ∃ (Q : Type u) (_inst : Group Q) (π : G →* Q), Function.Surjective π ∧
    (∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1) ∧
    (∀ x y : G, π x = 1 → ⁅x,y⁆ = 1) ∧
    ∃ s : I ≃ Q, Subgroup.closure (Set.range s) = ⊤ ∧
      ∃ d : Q →* Q, ∀ i, d (s i) = 1

theorem one_group_bijective {G I : Type u} [Group G]
    (hc : #G = #I) (ho : OneGroup G I) (hd : GroupDiag G I) : SharpOneGroup G I := by
  obtain ⟨Q, inst, π, sur, two, ker, _⟩ := ho
  obtain ⟨a, b, w, t, diag, off, move⟩ := hd
  have inj : Function.Injective (π ∘ a) := by
    intro i j h
    change π (a i) = π (a j) at h
    by_contra hne
    have hker : π (a j * (a i)⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have hv := (commutatorElement_eq_one_iff_commute.mp (ker _ (b j) hker)).mul_left
      (commutatorElement_eq_one_iff_commute.mp (off i j hne))
    have hw := hv.commutator_eq
    rw [inv_mul_cancel_right, diag] at hw
    exact move (by rw [hw, commutatorElement_one_left])
  have hcard : #I = #Q :=
    le_antisymm (mk_le_of_injective inj) ((mk_le_of_surjective sur).trans hc.le)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨Q, inst, π, sur, two, ker, e, ?_, 1, fun _ => rfl⟩
  rw [Set.range_eq_univ.mpr e.surjective, Subgroup.closure_univ]

end Width
