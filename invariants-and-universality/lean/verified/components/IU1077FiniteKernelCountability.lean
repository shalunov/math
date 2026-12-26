import Mathlib.GroupTheory.Finiteness
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.SetTheory.Cardinal.Continuum

set_option autoImplicit false

namespace IU1077FiniteKernelCountability

universe u v w

theorem countable_fg_subgroups
    (K : Type w) [Group K] [Countable K] :
    Set.Countable {H : Subgroup K | H.FG} := by
  -- The empty tuple generates the trivial subgroup.
  let generate (t : Σ n : ℕ, Fin n → K) := Subgroup.closure (Set.range t.2)
  refine (Set.countable_range generate).mono ?_
  intro H hH
  obtain ⟨S, hclosure, hfinite⟩ := (Subgroup.fg_iff H).mp hH
  obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hfinite
  have ht : Set.range (Subtype.val ∘ e.symm) = S :=
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact ⟨⟨n, Subtype.val ∘ e.symm⟩, (congrArg Subgroup.closure ht).trans hclosure⟩

theorem countable_finite_kernel_indices
    {ι : Type u}
    (L : ι → Type v) [∀ i, Group (L i)]
    (K : Type w) [Group K] [Countable K]
    (hfg : ∀ i, Group.FG (L i))
    (hnormal : ∀ i (N : Subgroup (L i)),
      N.Normal → Finite N → N = ⊥)
    (hsep : ∀ i j, Nonempty (L i ≃* L j) → i = j) :
    Set.Countable {i : ι | ∃ f : L i →* K, Finite f.ker} := by
  let A := {i : ι // ∃ f : L i →* K, Finite f.ker}
  let f (i : A) : L i.val →* K := Classical.choose i.property
  have hinj (i : A) : Function.Injective (f i) :=
    (f i).ker_eq_bot_iff.mp
      (hnormal i.val (f i).ker (f i).normal_ker (Classical.choose_spec i.property))
  have hfgRange (i : A) : (f i).range.FG := by
    have : Group.FG (L i.val) := hfg i.val
    exact Group.fg_of_surjective (f i).rangeRestrict_surjective
  let ranges (i : A) : {H : Subgroup K // H.FG} := ⟨(f i).range, hfgRange i⟩
  have hranges : Function.Injective ranges := by
    intro i j hij
    have heq : (f i).range = (f j).range := congrArg Subtype.val hij
    let e (k : A) : L k.val ≃* (f k).range := MonoidHom.ofInjective (hinj k)
    exact Subtype.ext (hsep i.val j.val
      ⟨((e i).trans (MulEquiv.subgroupCongr heq)).trans (e j).symm⟩)
  have : Countable {H : Subgroup K // H.FG} := (countable_fg_subgroups K).to_subtype
  exact hranges.countable

theorem prime_sets_cardinal :
    Cardinal.mk (Set Nat.Primes) = Cardinal.continuum := by
  rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0 Nat.Primes, Cardinal.two_power_aleph0]

theorem no_common_countable_host
    (L : Set Nat.Primes → Type v) [∀ P, Group (L P)]
    (hfg : ∀ P, Group.FG (L P))
    (hnormal : ∀ P (N : Subgroup (L P)),
      N.Normal → Finite N → N = ⊥)
    (hsep : ∀ P Q, Nonempty (L P ≃* L Q) → P = Q)
    (K : Type w) [Group K] [Countable K] :
    ¬ ∀ P : Set Nat.Primes, ∃ f : L P →* K, Finite f.ker := by
  intro hall
  have hc := countable_finite_kernel_indices L K hfg hnormal hsep
  have hu : (Set.univ : Set (Set Nat.Primes)).Countable := hc.mono fun P _ => hall P
  have hle := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hu)
  rw [prime_sets_cardinal] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

end IU1077FiniteKernelCountability
