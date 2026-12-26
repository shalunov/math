import JointGroupsSmallDivisibleExact
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.Regular

/-!
The host number in Theorem 16.4.12, Boundary-of-Universality.tex:3792–3804.
Everything in this file is independent of the forcing interpretation.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open Cardinal Ordinal IU.Root.Ch17.JointGroups
noncomputable section

abbrev GuestClass := (S : Type u) → [Group S] → Prop

def allGroups : GuestClass.{u} := fun _ [_] => True

/-- The indices count actual hosts, each with exactly K elements. The
predicate C applies only to guests, and maps must be injective homomorphisms. -/
def HostCount (C : GuestClass.{u}) (a K q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (H : I → Type u) (g : ∀ i, Group (H i)), letI := g
    #I = q ∧ (∀ i, #(H i) = K) ∧
      ∀ (S : Type u) [Group S], #S ≤ a → C S →
        ∃ (i : I) (f : S →* H i), Function.Injective f

/-- The least number of hosts. Attainment in the printed range is
proved below via `IsLeast` and, in general, via the table construction. -/
def groupNumber (C : GuestClass.{u}) (a K : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | HostCount C a K q}

abbrev uAll := groupNumber allGroups.{u}

variable {C : GuestClass.{u}} {a K q : Cardinal.{u}}

theorem hostCount_pos (ha : ℵ₀ ≤ a) (ht : C PUnit.{u+1}) (h : HostCount C a K q) :
    1 ≤ q := by
  obtain ⟨I,H,g,hI,_,hcov⟩ := h
  obtain ⟨i,_⟩ := hcov PUnit.{u+1}
    (mk_punit.trans_le (one_le_aleph0.trans ha)) ht
  exact (Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨i⟩)).trans_eq hI

/-- The direct factor supplies the exact requested cardinal. The map
on the first factor preserves every guest embedding. -/
theorem padHosts {I : Type u} (H : I → Type u) [∀ i, Group (H i)]
    (hK : ℵ₀ ≤ K) (hs : ∀ i, #(H i) ≤ K)
    (hcov : ∀ (S : Type u) [Group S], #S ≤ a →
        ∃ (i : I) (f : S →* H i), Function.Injective f) :
    HostCount C a K #I := by
  let D := Multiplicative (SmallDivisible K)
  have hd : #D = K := smallDivisible_card hK
  refine ⟨I, fun i => H i × D, fun _ => inferInstance, rfl, ?_, ?_⟩
  · intro i
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, hd]
    exact mul_eq_right hK (hs i) (mk_ne_zero _)
  · intro S _ hS _
    obtain ⟨i,f,hf⟩ := hcov S hS
    exact ⟨i,(MonoidHom.inl (H i) D).comp f,
      fun _ _ h => hf (congrArg Prod.fst h)⟩

theorem least_of_bounds (upper : ∃ r ≤ q, HostCount C a K r)
    (lower : ∀ r, HostCount C a K r → q ≤ r) :
    IsLeast {r | HostCount C a K r} q := by
  obtain ⟨r,hr,h⟩ := upper
  exact ⟨le_antisymm hr (lower r h) ▸ h, fun r h' => lower r h'⟩

theorem cof_at_K (hk : K = ℵ_ ω₁) : K.ord.cof = ℵ₁ := by
  rw [hk, ord_aleph, Ordinal.cof_omega (isSuccLimit_omega 1), cof_omega_one]

theorem singular_at_K (hk : K = ℵ_ ω₁) : K.IsSingular := by
  rw [hk]
  exact isSingular_aleph_iff.mpr ⟨isSuccLimit_omega 1, cof_omega_one.trans_lt
    (aleph_lt_aleph.mpr (one_lt_omega0.trans omega0_lt_omega_one))⟩

theorem succ_one_aleph : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ 2 := by
  rw [succ_aleph, one_add_one_eq_two]

end
end InvariantsUniversality.CohenSpectrum
