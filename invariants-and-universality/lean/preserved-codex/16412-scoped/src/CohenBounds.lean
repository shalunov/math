import CohenHosts
import CohenSmall
import OmittedGroupSimultaneousExact
import JointGroupsCommutatorFormExact

/-!
Theorem 16.4.12. The upper and lower arguments here use only the
cardinal hypotheses displayed in their statements. In particular none
requires the existence of a forcing extension.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open scoped Ordinal
open Cardinal IU.Root.Ch17.JointGroups InvariantsUniversality.OmittedGroup

/-- The guest restriction. Local finiteness means finiteness of every
finitely generated subgroup. The exponent is a bound on the *whole*
group. For a prime other than two the bound is p, at two it is four. -/
def primeGuests (p : ℕ) : GuestClass.{u} := fun S [Group S] =>
  GroupLocallyFinite S ∧ commutator S ≤ Subgroup.center S ∧
  #(commutator S) ≤ p ∧ ExponentDivides (if p = 2 then 4 else p) S

noncomputable abbrev uPrime (p : ℕ) := groupNumber (primeGuests.{u} p)

variable {K a q : Cardinal.{u}} {C : GuestClass.{u}} {p : ℕ}

theorem trivial_prime_guest (hp : Nat.Prime p) : primeGuests p PUnit.{u+1} := by
  refine ⟨fun _ => inferInstance, ?_, ?_, fun _ => Subsingleton.elim _ _⟩
  · intro x _
    exact Subgroup.mem_center_iff.mpr fun _ => Subsingleton.elim _ _
  · rw [mk_eq_one]
    exact_mod_cast hp.pos

/-- A single host of *exactly* the continuum works through ℵ₁.
The singleton history theorem already represents arbitrary groups. -/
theorem one_host (hK : K = 2 ^ ℵ₀) (h : a ≤ ℵ₁) :
    HostCount C a K 1 := by
  obtain ⟨H,g,hs,hcov⟩ := ModelHistory.cohenSmallHost hK
  let _ := g
  have hi : ℵ₀ ≤ K := (cantor ℵ₀).le.trans_eq hK.symm
  rw [← mk_punit.{u}]
  apply padHosts (fun _ : PUnit.{u+1} => H) hi (fun _ => hs)
  intro S _ hS
  obtain ⟨f,hf⟩ := hcov S (hS.trans h)
  exact ⟨PUnit.unit, f, hf⟩

theorem least_small (hK : K = 2 ^ ℵ₀) (ha : ℵ₀ ≤ a) (h : a ≤ ℵ₁)
    (ht : C PUnit.{u+1}) :
    IsLeast {r | HostCount C a K r} 1 :=
  ⟨one_host hK h, fun _ => hostCount_pos ha ht⟩

/-- The published simultaneous omission theorem is used on the actual
listed groups. It is the consequence of the common killed element
theorem for injective maps. The hypotheses impose no group law on the hosts beyond the group axioms. -/
theorem lower_of_omission (hK : K = 2 ^ ℵ₀) (hs : K.IsSingular)
    (h : Order.succ K.ord.cof ≤ a) (hp : Nat.Prime p)
    (incl : ∀ (S : Type u) [Group S], primeGuests p S → C S)
    (hc : HostCount C a K q) : Order.succ K ≤ q := by
  apply Order.succ_le_iff.mpr
  by_contra! hq
  obtain ⟨I,H,g,hI,hH,hcov⟩ := hc
  let _ := g
  obtain ⟨S,sg,hS,ho⟩ := locally_finite_group_omitted_by_small_list le_rfl hK hs hp H
    (hI.trans_le hq) (fun i => (hH i).le)
  let _ := sg
  have hm : primeGuests p S :=
    ⟨hS.locallyFinite,hS.classTwo.commutator_in_center,hS.derivedCard,hS.exponent⟩
  obtain ⟨i,f,hf⟩ := hcov S (hS.card.trans_le h) (incl S hm)
  exact ho i ⟨f,hf⟩

theorem large_lower (hk : K = ℵ_ ω₁) (hK : K = 2 ^ ℵ₀)
    (h : ℵ_ 2 ≤ a) (hp : Nat.Prime p)
    (incl : ∀ (S : Type u) [Group S], primeGuests p S → C S)
    (hc : HostCount C a K q) : Order.succ K ≤ q := by
  apply lower_of_omission hK (singular_at_K hk) _ hp incl hc
  rwa [cof_at_K hk, succ_one_aleph]

end InvariantsUniversality.CohenSpectrum
