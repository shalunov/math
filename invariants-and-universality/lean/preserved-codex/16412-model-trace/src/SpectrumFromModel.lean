import SuccessorTransfer
import SpectrumAdapter
import CohenSpectrum16412

/-!
Theorem 16.4.12, Boundary-of-Universality.tex, lines 3792–3815.
The ambient theorem uses just representation of subsets of the old K.
The countable relative-consistency construction is treated separately.
It does not and cannot satisfy this representation condition.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410.ModelTrace
open Cardinal InvariantsUniversality.CohenSpectrum InvariantsUniversality.OmittedGroup
variable {E : IU16410.CohenExtension.{u}}

/-- The original name receiver is available from the original trace
alone. This compatibility map does not assert existence of that trace. -/
noncomputable def originalReceiver (R : TraceRealization E) :
    InvariantsUniversality.CohenSpectrum.CohenExtension fixedK.{u} :=
  R.toSpectrum (ordinarySubsetNames_of_model E)

/-- Subset arithmetic at all the large cardinals in the printed proof. -/
theorem Full.large_power (h : Full E E.ground.K) {a : Cardinal.{u}}
    (ha : ℵ_ 2 ≤ a) (hak : a ≤ fixedK) : 2 ^ a = Order.succ fixedK := by
  have h1 : ℵ₁ ≤ a := (aleph_le_aleph.mpr one_le_two).trans ha
  have h0 := aleph0_lt_aleph_one.le.trans h1
  refine le_antisymm ((power_le_power_left two_ne_zero hak).trans h.upper)
    (Order.succ_le_iff.mpr (lt_of_le_of_ne (h.continuum.trans_le
      (power_le_power_left two_ne_zero h0)) ?_))
  intro he
  have hgt := lt_cof_ord_power h0 one_lt_two
  rw [← he,fixedK_cof] at hgt
  exact hgt.not_ge h1

theorem Full.least (h : Full E E.ground.K) {C : GuestClass.{u}} {p : ℕ}
    {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hak : a ≤ fixedK) (hp : Nat.Prime p)
    (incl : ∀ (S : Type u) [Group S], primeGuests p S → C S) :
    IsLeast {q | HostCount C a fixedK q} (if a ≤ ℵ₁ then 1 else Order.succ fixedK) := by
  split
  · exact least_small h.continuum ha ‹a ≤ ℵ₁› (incl _ (trivial_prime_guest hp))
  · have lo := (branch_cases a).resolve_left ‹¬a ≤ ℵ₁›
    have upper := table_upper (C := C) ha hak
    rw [h.large_power lo hak] at upper
    exact least_of_bounds upper fun _ => large_lower rfl h.continuum lo hp incl

/-- Both equalities and actual least families, with arbitrary hosts of
exact size K. The prime restriction applies only to the guests. -/
theorem printed_16412_from_model (E : IU16410.CohenExtension.{u})
    (h : Full E E.ground.K) :
    ∀ a : Cardinal.{u}, ℵ₀ ≤ a → a ≤ fixedK →
      (a ≤ ℵ₁ → (uAll a fixedK = 1 ∧ IsLeast {q | HostCount allGroups a fixedK q} 1) ∧
        ∀ p : ℕ, Nat.Prime p → uPrime p a fixedK = 1 ∧
          IsLeast {q | HostCount (primeGuests p) a fixedK q} 1) ∧
      (ℵ_ 2 ≤ a → (uAll a fixedK = Order.succ fixedK ∧
        IsLeast {q | HostCount allGroups a fixedK q} (Order.succ fixedK)) ∧
        ∀ p : ℕ, Nat.Prime p → uPrime p a fixedK = Order.succ fixedK ∧
          IsLeast {q | HostCount (primeGuests p) a fixedK q} (Order.succ fixedK)) := by
  intro a ha hak
  have all := h.least (C := allGroups) ha hak Nat.prime_two (fun _ _ _ => trivial)
  have primes (p) (hp : Nat.Prime p) :=
    h.least (C := primeGuests p) ha hak hp (fun _ _ h' => h')
  constructor
  · intro lo
    rw [ite_eq_left lo] at all
    refine ⟨⟨all.csInf_eq,all⟩,fun p hp => ?_⟩
    have pr := primes p hp
    rw [ite_eq_left lo] at pr
    exact ⟨pr.csInf_eq,pr⟩
  · intro hi
    rw [← succ_one_aleph,Order.succ_le_iff] at hi
    rw [ite_eq_right hi.not_ge] at all
    refine ⟨⟨all.csInf_eq,all⟩,fun p hp => ?_⟩
    have pr := primes p hp
    rw [ite_eq_right hi.not_ge] at pr
    exact ⟨pr.csInf_eq,pr⟩

theorem countable_obstruction (hc : CountableModel E.ground) :
    ¬ Full E E.ground.K := by
  obtain ⟨s,hs⟩ := missing_subset (E := E) hc
  intro h
  exact hs (h.restrict (E.ground.laws.K_spec.1.1.1.1 _ (omega_lt_K E.ground)) s)

/-- Apply the published forcing interface to the very filter it asks
for. Record what holds for that same extension, including both the
ordinary names and a concrete failure of ambient representation. -/
theorem provider_boundary (forcing : ForcingConstruction) (V : ZFCModel.{0})
    (hc : CountableModel V) (hg : V.GCH) (F : GenericFilter V) :
    ∃ (E : IU16410.CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      OrdinarySubsetNames E ∧
      #(Members E.extension (E.extension.power E.extension.K)) ≤
        #(Members E.ground (E.ground.power E.ground.K)) ∧
      (∃ s : Set (Members E.ground E.ground.omega), ¬ represented E E.ground.omega s) ∧
      ¬Full E E.ground.K ∧ ¬Nonempty (TraceRealization E) := by
  obtain ⟨E,eq,aligned⟩ := forcing V hc hg F
  have he : CountableModel E.ground := eq ▸ hc
  exact ⟨E,eq,aligned,ordinarySubsetNames_of_model E,internal_count E,missing_subset he,
    countable_obstruction he,fun ⟨R⟩ => countable_obstruction he (of_trace R)⟩

/-- The same obstruction with the actual generic supplied by §16.4.10. -/
theorem prepared_boundary (prep : GCHPreparation) (forcing : ForcingConstruction)
    (h : ConZFC) :
    ∃ (V : ZFCModel.{0}) (F : GenericFilter V) (E : IU16410.CohenExtension.{0}) (eq : V = E.ground),
      CountableModel V ∧ V.GCH ∧
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      OrdinarySubsetNames E ∧ ¬Full E E.ground.K ∧ ¬Nonempty (TraceRealization E) := by
  obtain ⟨V,hc,hg⟩ := prep (Classical.choice h)
  obtain ⟨F⟩ := generic_exists hc
  obtain ⟨E,eq,aligned,names,_,_,hfull,htrace⟩ := provider_boundary forcing V hc hg F
  exact ⟨V,F,E,eq,hc,hg,aligned,names,hfull,htrace⟩

end IU16410.ModelTrace
