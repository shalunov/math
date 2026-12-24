import Aesop
import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation
import Mathlib.Tactic.ToAdditive
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Club

import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.GaloisConnection.Basic

/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/


/-!
# Heyting regular elements

This file defines Heyting regular elements, elements of a Heyting algebra that are their own double
complement, and proves that they form a Boolean algebra.

From a logic standpoint, this means that we can perform classical logic within intuitionistic logic
by simply double-negating all propositions. This is practical for synthetic computability theory.

## Main declarations

* `IsRegular`: `a` is Heyting-regular if `aᶜᶜ = a`.
* `Regular`: The subtype of Heyting-regular elements.
* `Regular.BooleanAlgebra`: Heyting-regular elements form a Boolean algebra.

## References

* [Francis Borceux, *Handbook of Categorical Algebra III*][borceux-vol3]
-/


-- We want the theorems in this file to be intuitionistic.
set_option linter.unusedDecidableInType false

open Function

variable {α : Type*}

namespace Heyting

section Compl

variable [Compl α] {a : α}

/-- An element of a Heyting algebra is regular if its double complement is itself. -/
def IsRegular (a : α) : Prop :=
  aᶜᶜ = a

protected theorem IsRegular.eq : IsRegular a → aᶜᶜ = a :=
  id

instance IsRegular.decidablePred [DecidableEq α] : @DecidablePred α IsRegular := fun _ =>
  ‹DecidableEq α› _ _

end Compl

section HeytingAlgebra

variable [HeytingAlgebra α] {a b : α}

theorem isRegular_bot : IsRegular (⊥ : α) := by rw [IsRegular, compl_bot, compl_top]

theorem isRegular_top : IsRegular (⊤ : α) := by rw [IsRegular, compl_top, compl_bot]

theorem IsRegular.inf (ha : IsRegular a) (hb : IsRegular b) : IsRegular (a ⊓ b) := by
  rw [IsRegular, compl_compl_inf_distrib, ha.eq, hb.eq]

theorem IsRegular.himp (ha : IsRegular a) (hb : IsRegular b) : IsRegular (a ⇨ b) := by
  rw [IsRegular, compl_compl_himp_distrib, ha.eq, hb.eq]

theorem isRegular_compl (a : α) : IsRegular aᶜ :=
  compl_compl_compl _

protected theorem IsRegular.disjoint_compl_left_iff (ha : IsRegular a) :
    Disjoint aᶜ b ↔ b ≤ a := by rw [← le_compl_iff_disjoint_left, ha.eq]

protected theorem IsRegular.disjoint_compl_right_iff (hb : IsRegular b) :
    Disjoint a bᶜ ↔ a ≤ b := by rw [← le_compl_iff_disjoint_right, hb.eq]

-- See note [reducible non-instances]
/-- A Heyting algebra with regular excluded middle is a Boolean algebra. -/
abbrev _root_.BooleanAlgebra.ofRegular (h : ∀ a : α, IsRegular (a ⊔ aᶜ)) : BooleanAlgebra α :=
  have : ∀ a : α, IsCompl a aᶜ := fun a =>
    ⟨disjoint_compl_right,
      codisjoint_iff.2 <| by rw [← (h a), compl_sup, inf_compl_eq_bot, compl_bot]⟩
  { ‹HeytingAlgebra α›,
    GeneralizedHeytingAlgebra.toDistribLattice with
    himp_eq := fun _ _ =>
      eq_of_forall_le_iff fun _ => le_himp_iff.trans (this _).le_sup_right_iff_inf_left_le.symm
    inf_compl_le_bot := fun _ => (this _).1.le_bot
    top_le_sup_compl := fun _ => (this _).2.top_le }

variable (α)

/-- The Boolean algebra of Heyting regular elements. -/
def Regular : Type _ :=
  { a : α // IsRegular a }

variable {α}

namespace Regular

/-- The coercion `Regular α → α` -/
@[coe] def val : Regular α → α :=
  Subtype.val

theorem prop : ∀ a : Regular α, IsRegular a.val := Subtype.prop

instance : CoeOut (Regular α) α := ⟨Regular.val⟩

theorem coe_injective : Injective ((↑) : Regular α → α) :=
  Subtype.coe_injective

@[simp]
theorem coe_inj {a b : Regular α} : (a : α) = b ↔ a = b :=
  Subtype.coe_inj

instance top : Top (Regular α) :=
  ⟨⟨⊤, isRegular_top⟩⟩

instance bot : Bot (Regular α) :=
  ⟨⟨⊥, isRegular_bot⟩⟩

instance inf : Min (Regular α) :=
  ⟨fun a b => ⟨a ⊓ b, a.2.inf b.2⟩⟩

instance himp : HImp (Regular α) :=
  ⟨fun a b => ⟨a ⇨ b, a.2.himp b.2⟩⟩

instance : Compl (Regular α) :=
  ⟨fun a => ⟨aᶜ, isRegular_compl _⟩⟩

@[simp, norm_cast]
theorem coe_top : ((⊤ : Regular α) : α) = ⊤ :=
  rfl

@[simp, norm_cast]
theorem coe_bot : ((⊥ : Regular α) : α) = ⊥ :=
  rfl

@[simp, norm_cast]
theorem coe_inf (a b : Regular α) : (↑(a ⊓ b) : α) = (a : α) ⊓ b :=
  rfl

@[simp, norm_cast]
theorem coe_himp (a b : Regular α) : (↑(a ⇨ b) : α) = (a : α) ⇨ b :=
  rfl

@[simp, norm_cast]
theorem coe_compl (a : Regular α) : (↑aᶜ : α) = (a : α)ᶜ :=
  rfl

instance : Inhabited (Regular α) :=
  ⟨⊥⟩

instance : PartialOrder (Regular α) :=
  PartialOrder.lift _ coe_injective

instance boundedOrder : BoundedOrder (Regular α) :=
  BoundedOrder.lift ((↑) : Regular α → α) (fun _ _ => id) coe_top coe_bot

@[simp, norm_cast]
theorem coe_le_coe {a b : Regular α} : (a : α) ≤ b ↔ a ≤ b :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_lt_coe {a b : Regular α} : (a : α) < b ↔ a < b :=
  Iff.rfl

/-- **Regularization** of `a`. The smallest regular element greater than `a`. -/
def toRegular : α →o Regular α :=
  ⟨fun a => ⟨aᶜᶜ, isRegular_compl _⟩, fun _ _ h =>
    coe_le_coe.1 <| compl_le_compl <| compl_le_compl h⟩

@[simp, norm_cast]
theorem coe_toRegular (a : α) : (toRegular a : α) = aᶜᶜ :=
  rfl

@[simp]
theorem toRegular_coe (a : Regular α) : toRegular (a : α) = a :=
  coe_injective a.2

/-- The Galois insertion between `Regular.toRegular` and `coe`. -/
def gi : GaloisInsertion toRegular ((↑) : Regular α → α) where
  choice a ha := ⟨a, ha.antisymm le_compl_compl⟩
  gc _ b :=
    coe_le_coe.symm.trans
      ⟨le_compl_compl.trans, fun h => (compl_anti <| compl_anti h).trans_eq b.2⟩
  le_l_u _ := le_compl_compl
  choice_eq _ ha := coe_injective <| le_compl_compl.antisymm ha

instance lattice : Lattice (Regular α) :=
  { gi.liftLattice with inf := (· ⊓ ·) }

@[simp, norm_cast]
theorem coe_sup (a b : Regular α) : (↑(a ⊔ b) : α) = ((a : α) ⊔ b)ᶜᶜ :=
  rfl

instance : BooleanAlgebra (Regular α) :=
  { Regular.lattice, Regular.boundedOrder, Regular.himp,
    Regular.instCompl with
    le_sup_inf := fun a b c =>
      coe_le_coe.1 <| by
        dsimp
        rw [sup_inf_left, compl_compl_inf_distrib]
    inf_compl_le_bot := fun _ => coe_le_coe.1 <| disjoint_iff_inf_le.1 disjoint_compl_right
    top_le_sup_compl := fun a =>
      coe_le_coe.1 <| by
        dsimp
        rw [compl_sup, inf_compl_eq_bot, compl_bot]
    himp_eq := fun a b =>
      coe_injective
        (by
          dsimp
          rw [compl_sup, a.prop.eq]
          refine eq_of_forall_le_iff fun c => le_himp_iff.trans ?_
          rw [le_compl_iff_disjoint_right, disjoint_left_comm]
          rw [b.prop.disjoint_compl_left_iff]) }

@[simp, norm_cast]
theorem coe_sdiff (a b : Regular α) : (↑(a \ b) : α) = (a : α) ⊓ bᶜ :=
  rfl

end Regular

end HeytingAlgebra

variable [BooleanAlgebra α]

theorem isRegular_of_boolean : ∀ a : α, IsRegular a :=
  compl_compl

/-- A decidable proposition is intuitionistically Heyting-regular. -/
theorem isRegular_of_decidable (p : Prop) [Decidable p] : IsRegular p :=
  propext Decidable.not_not

end Heyting


universe u




set_option warningAsError true

/-! Static cardinal and product arithmetic for the proof of printed 17.7.2.
The ground and post-spectrum hypotheses are separate. No forcing is modeled here. -/


namespace SparseSpectrum
open Cardinal Order

/-- Ground GCH at one cardinal supplies the exact small-head exponent. -/
theorem successor_power_of_gch {c e : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hGCH : (2 : Cardinal) ^ c = succ c) (he : e ≤ c) (he0 : e ≠ 0) :
    (succ c) ^ e = succ c := by
  rw [← hGCH, ← power_mul, mul_eq_left hc he he0]

/-- An arbitrary ground full product with bounded factor size. -/
theorem card_pi_le_power {I : Type u} (Q : I → Type u) {c : Cardinal.{u}}
    (hQ : ∀ i, #(Q i) ≤ c) :
    #((i : I) → Q i) ≤ c ^ #I := by
  rw [mk_pi]
  exact (prod_le_prod _ (fun _ => c) hQ).trans (by simp only [prod_const, lift_id, le_refl])

/-- GCH bounds the full product over any sufficiently small head. -/
theorem card_pi_le_succ {I : Type u} (Q : I → Type u) {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hGCH : (2 : Cardinal) ^ c = succ c)
    (hI : #I ≤ c) (hQ : ∀ i, #(Q i) ≤ c) :
    #((i : I) → Q i) ≤ succ c :=
  (card_pi_le_power Q hQ).trans <| by
    rw [← hGCH, ← power_self_eq hc]
    exact power_le_power_left (ne_of_gt (aleph0_pos.trans_le hc)) hI

/-- The exact continuum-function profile asserted by the forcing theorem; not
an existence claim. Values below `ℵ₀` are deliberately unconstrained. -/
def PowerProfile {I : Type u} (ν : I → Cardinal.{u}) : Prop :=
  (∀ i, (2 : Cardinal) ^ ν i = succ (succ (ν i))) ∧
  (∀ r, ℵ₀ ≤ r → (∀ i, ν i ≠ r) → (2 : Cardinal) ^ r = succ r)

/-- The only possible strict lower-power failures are the exceptional successors. -/
theorem powerlt_eq_of_not_exceptional_succ {I : Type u} {ν : I → Cardinal.{u}}
    (h : PowerProfile ν) {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (hn : ∀ i, succ (ν i) ≠ r) :
    (2 : Cardinal) ^< r = r := by
  apply le_antisymm
  · apply powerlt_le.2
    intro x hx
    rcases lt_or_ge x ℵ₀ with hxf | hxi
    · exact (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hxf).le.trans hr
    · by_cases hix : ∃ i, ν i = x
      · obtain ⟨i, hi⟩ := hix
        subst x
        rw [h.1 i]
        apply succ_le_of_lt
        exact lt_of_le_of_ne (succ_le_of_lt hx) (hn i)
      · rw [h.2 x hxi (fun i hi => hix ⟨i, hi⟩)]
        exact succ_le_of_lt hx
  · by_contra! hlt
    exact (cantor ((2 : Cardinal) ^< r)).not_ge (le_powerlt 2 hlt)

/-- All singular cardinals are strong limit with the stated powers, once the
ground construction has actually delivered the asserted profile. -/
theorem singular_strong_limit_of_profile {I : Type u} {ν : I → Cardinal.{u}}
    (h : PowerProfile ν) (hregular : ∀ i, Cardinal.IsRegular (ν i))
    {r : Cardinal.{u}} (hr : IsSingular r) :
    IsStrongLimit r ∧ (2 : Cardinal) ^ r = succ r := by
  refine ⟨(isStrongLimit_iff r).2 ⟨hr.pos.ne', ?_⟩,
    h.2 r hr.aleph0_le (fun i hi => hr.not_isRegular (hi ▸ hregular i))⟩
  intro x hx
  rcases lt_or_ge x ℵ₀ with hxf | hxi
  · exact (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hxf).trans_le hr.aleph0_le
  · by_cases hix : ∃ i, ν i = x
    · obtain ⟨i, hi⟩ := hix
      subst x
      rw [h.1 i]
      exact hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt hx)
    · rw [h.2 x hxi (fun i hi => hix ⟨i, hi⟩)]
      exact hr.isSuccLimit.succ_lt hx

/-- A GCH point **strictly** between the cofinality and the singular,
including aleph fixed points; no successor immediately follows an
exceptional regular in the list of exceptional regulars. -/
theorem exists_gch_point_of_profile {I : Type u} {ν : I → Cardinal.{u}}
    (h : PowerProfile ν) (hgap : ∀ i j, ν j ≠ succ (ν i))
    {r : Cardinal.{u}} (hr : IsSingular r) :
    ∃ t : Cardinal, r.ord.cof < t ∧ t < r ∧ (2 : Cardinal) ^ t = succ t := by
  have hω : ℵ₀ ≤ r.ord.cof := by
    exact Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hr.aleph0_le))
  by_cases he : ∃ i, ν i = succ r.ord.cof
  · obtain ⟨i, hi⟩ := he
    refine ⟨succ (succ r.ord.cof), (lt_succ _).trans (lt_succ _),
      hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt hr.cof_ord_lt), ?_⟩
    apply h.2 _ (hω.trans ((lt_succ _).trans (lt_succ _)).le)
    intro j hj
    exact hgap i j (by rw [hi, hj])
  · exact ⟨succ r.ord.cof, lt_succ _, hr.isSuccLimit.succ_lt hr.cof_ord_lt,
      h.2 _ (hω.trans (lt_succ _).le) (fun j hj => he ⟨j, hj⟩)⟩

end SparseSpectrum

namespace SparseSpectrum
open Cardinal Order

/-- Each pre-cut supremum in the actual full product. -/
noncomputable def cutSup {I : Type u} [LinearOrder I] (ν : I → Cardinal.{u}) (i : I) :
    Cardinal.{u} := ⨆ j : Set.Iio i, ν j

theorem cutSup_ge {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}} {i : I}
    (h : ∀ j : Set.Iio i, ν j ≤ ν i) (j : Set.Iio i) : ν j ≤ cutSup ν i := by
  change ν j ≤ ⨆ k : Set.Iio i, ν k
  exact le_ciSup ⟨ν i, Set.forall_mem_range.2 h⟩ j

/-- The `s_i^+` bound at any nonempty head with no final coordinate.
Only ordinary cardinal arithmetic occurs here. -/
theorem limit_head_le_succ {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    {Q : I → Type u} (hQ : ∀ i, #(Q i) = succ (succ (ν i)))
    (hν : ∀ i, ℵ₀ ≤ ν i) (hwidth : ∀ i, #I ≤ ν i)
    (hgap : ∀ {i j}, i < j → succ (succ (ν i)) < ν j)
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : I) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) :
    #((j : Set.Iio i) → Q j) ≤ succ (cutSup ν i) := by
  have hupper : ∀ j : Set.Iio i, ν j ≤ ν i :=
    fun j => ((lt_succ (ν j)).trans ((lt_succ _).trans (hgap j.property))).le
  obtain ⟨j⟩ := hne
  have hj := cutSup_ge hupper j
  have hs := (hν j).trans hj
  refine card_pi_le_succ (fun j : Set.Iio i => Q j) hs (hGCH _ hs)
    ((mk_subtype_le _).trans ((hwidth j).trans hj)) ?_
  intro a
  obtain ⟨k, hak⟩ := hnext a
  rw [hQ]
  exact (hgap hak).le.trans (cutSup_ge hupper k)

/-- Exact cardinal bounds on the literal full ground product, including
empty, successor and nonzero-limit heads. -/
theorem ground_product_bounds {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    {Q : I → Type u} {κ : Cardinal.{u}}
    (hQ : ∀ i, #(Q i) = succ (succ (ν i)))
    (hν : ∀ i, ℵ₀ ≤ ν i) (hwidth : ∀ i, #I < ν i)
    (hgap : ∀ {i j}, i < j → succ (succ (ν i)) < ν j)
    (hlim : ∀ i, Nonempty (Set.Iio i) →
      (∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) → succ (cutSup ν i) < ν i)
    (hκ : IsSingular κ) (hbelow : ∀ i, ν i < κ) (hsize : #I ≤ κ)
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c) :
    (∀ i, #((j : Set.Iio i) → Q j) < ν i) ∧
    (∀ i, #((j : Set.Iic i) → Q j) = succ (succ (ν i))) ∧
      #((j : I) → Q j) ≤ succ κ := by
  classical
  have mono : Monotone ν := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact ((lt_succ _).trans ((lt_succ _).trans (hgap h))).le
  have hbdd : ∀ i (T : Set I), (∀ a ∈ T, a ≤ i) →
      #((a : T) → Q a) ≤ succ (succ (ν i)) := by
    intro i T hT
    have hτ : ℵ₀ ≤ succ (ν i) := (hν i).trans (lt_succ _).le
    refine (card_pi_le_power (fun a : T => Q a)
      (fun a => (hQ a).trans_le (succ_mono (succ_mono (mono (hT a a.property)))))).trans ?_
    calc
      (succ (succ (ν i))) ^ #T ≤ (succ (succ (ν i))) ^ succ (ν i) :=
        power_le_power_left (ne_of_gt (lt_succ_of_le bot_le)) <|
          (mk_subtype_le _).trans ((hwidth i).le.trans (lt_succ _).le)
      _ = succ (succ (ν i)) := successor_power_of_gch hτ (hGCH _ hτ) le_rfl
        (ne_of_gt (aleph0_pos.trans_le hτ))
  have hn : ∀ i, Nonempty (Q i) := by
    intro i
    by_contra! hn
    have hz : #(Q i) = 0 := mk_eq_zero_iff.2 hn
    rw [hQ] at hz
    exact (lt_succ_of_le (a := (0 : Cardinal)) bot_le).ne' hz
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hne : Nonempty (Set.Iio i)
    · by_cases hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k
      · exact (limit_head_le_succ hQ hν (fun j => (hwidth j).le) hgap hGCH i hne hnext).trans_lt
          (hlim i hne hnext)
      · push Not at hnext
        obtain ⟨j, hj⟩ := hnext
        exact (hbdd j (Set.Iio i) (fun a ha => hj ⟨a, ha⟩)).trans_lt (hgap j.property)
    · have : IsEmpty (Set.Iio i) := not_nonempty_iff.1 hne
      rw [mk_eq_one _]
      exact one_lt_aleph0.trans_le (hν i)
  · intro i
    refine le_antisymm (hbdd i (Set.Iic i) (fun _ ha => ha)) ?_
    rw [← hQ i]
    let a : Set.Iic i := ⟨i, le_rfl⟩
    have hi : Function.Surjective (fun x : ((j : Set.Iic i) → Q j) => x a) := by
      intro x
      let base : (j : Set.Iic i) → Q j := fun j => Classical.choice (hn j)
      exact ⟨Function.update base a x, Function.update_self ..⟩
    exact mk_le_of_surjective hi
  · refine card_pi_le_succ Q hκ.aleph0_le (hGCH _ hκ.aleph0_le) hsize ?_
    intro i
    rw [hQ]
    exact (hκ.isSuccLimit.succ_lt (hκ.isSuccLimit.succ_lt (hbelow i))).le

end SparseSpectrum


namespace SparseSpectrum
open Cardinal Order

/-- At a positive limit head, the supremum of the coordinates is genuinely
singular, and its exact cofinality is that of the index head. -/
theorem limit_head_isSingular {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    (hν : ∀ i, ℵ₀ ≤ ν i) (hwidth : ∀ i, #I < ν i)
    (hgap : ∀ {i j}, i < j → succ (succ (ν i)) < ν j)
    (i : I) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) :
    (cutSup ν i).ord.cof = Order.cof (Set.Iio i) ∧ IsSingular (cutSup ν i) := by
  classical
  have hnoMax : NoMaxOrder (Set.Iio i) := ⟨hnext⟩
  have hmono : StrictMono ν := by
    intro a b hab
    exact (lt_succ _).trans ((lt_succ _).trans (hgap hab))
  have hupper : ∀ j : Set.Iio i, ν j ≤ ν i := fun j => (hmono j.property).le
  have hcof : (cutSup ν i).ord.cof = Order.cof (Set.Iio i) := by
    unfold cutSup
    rw [Ordinal.iSup_ord]
    exact Ordinal.cof_iSup (fun _ _ hab => ord_lt_ord.2 (hmono hab))
  obtain ⟨j⟩ := hne
  refine ⟨hcof, (isSingular_iff _).2 ⟨(hν _).trans (cutSup_ge hupper j), ?_⟩⟩
  rw [hcof]
  exact ne_of_lt <| ((Order.cof_le_cardinalMk _).trans (mk_subtype_le _)).trans_lt
    ((hwidth j).trans_le (cutSup_ge hupper j))

/-- The limit case of the preservation calculation: if the possible new
cofinality is ground-regular, the corresponding old head has size at most it.
This is just the bound, not a statement about forcing extensions. -/
theorem regular_limit_head_small {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    {Q : I → Type u} (hQ : ∀ i, #(Q i) = succ (succ (ν i)))
    (hν : ∀ i, ℵ₀ ≤ ν i) (hwidth : ∀ i, #I < ν i)
    (hgap : ∀ {i j}, i < j → succ (succ (ν i)) < ν j)
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : I) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k)
    {ρ : Cardinal.{u}} (hρ : Cardinal.IsRegular ρ) (hbefore : ∀ j : Set.Iio i, ν j ≤ ρ) :
    #((j : Set.Iio i) → Q j) ≤ ρ := by
  have hsing := (limit_head_isSingular hν hwidth hgap i hne hnext).2
  have hle : cutSup ν i ≤ ρ := by
    unfold cutSup
    exact ciSup_le hbefore
  have hlt : cutSup ν i < ρ := hle.lt_of_ne (fun h => hsing.not_isRegular (h ▸ hρ))
  exact (limit_head_le_succ hQ hν (fun j => (hwidth j).le) hgap hGCH i hne hnext).trans
    (succ_le_of_lt hlt)

/-- This is precisely the singular arithmetic hypothesis of the book's
eventual-successor-power corollary, at every singular without a threshold. -/
theorem singular_cof_power_of_profile {I : Type u} {ν : I → Cardinal.{u}}
    (h : PowerProfile ν) (hregular : ∀ i, Cardinal.IsRegular (ν i))
    {r : Cardinal.{u}} (hr : IsSingular r) :
    r ^ r.ord.cof = succ r := by
  have hp := (singular_strong_limit_of_profile h hregular hr).2
  apply le_antisymm
  · rw [← hp, ← power_self_eq hr.aleph0_le]
    exact power_le_power_left hr.pos.ne' hr.cof_ord_lt.le
  · exact succ_le_of_lt (lt_power_cof_ord hr.aleph0_le)

end SparseSpectrum


namespace SparseSpectrum
open Cardinal Order

/-- The literal two spacing requirements, using the square-successors' supremum
at a nonempty non-successor cut. -/
def Spacing {I : Type u} [LinearOrder I] (ν : I → Cardinal.{u}) : Prop :=
  (∀ i (j : Set.Iio i), (∀ k : Set.Iio i, (k : I) ≤ j) → succ (succ (ν j)) < ν i) ∧
  (∀ i, Nonempty (Set.Iio i) →
    (∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) →
      succ (⨆ j : Set.Iio i, succ (succ (ν j))) < ν i)

theorem spacing_all_lt {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    (hwf : WellFounded ((· < ·) : I → I → Prop)) (h : Spacing ν) :
    ∀ {i j}, i < j → succ (succ (ν i)) < ν j := by
  classical
  suffices H : ∀ j i : I, i < j → succ (succ (ν i)) < ν j from fun {i j} => H j i
  intro j
  induction j using hwf.induction with
  | h j ih =>
    intro i hij
    by_cases hnext : ∀ a : Set.Iio j, ∃ b : Set.Iio j, (a : I) < b
    · exact (le_ciSup Cardinal.bddAbove_of_small (⟨i, hij⟩ : Set.Iio j)).trans_lt
        ((lt_succ _).trans (h.2 j ⟨⟨i, hij⟩⟩ hnext))
    · push Not at hnext
      obtain ⟨a, ha⟩ := hnext
      have hj := h.1 j a ha
      rcases (ha ⟨i, hij⟩).eq_or_lt with hia | hia
      · change i = (a : I) at hia
        rw [hia]
        exact hj
      · exact (ih a a.property i hia).trans ((lt_succ _).trans ((lt_succ _).trans hj))

theorem spacing_at_limit {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    (h : Spacing ν) (i : I) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) :
    succ (cutSup ν i) < ν i := by
  have hle : cutSup ν i ≤ ⨆ j : Set.Iio i, succ (succ (ν j)) :=
    ciSup_mono Cardinal.bddAbove_of_small fun _ => ((lt_succ _).trans (lt_succ _)).le
  exact (succ_mono hle).trans_lt (h.2 i hne hnext)

theorem limit_sup_doubleSucc_eq {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    (hgap : ∀ {i j}, i < j → succ (succ (ν i)) < ν j)
    (i : I) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : I) < k) :
    (⨆ j : Set.Iio i, succ (succ (ν j))) = cutSup ν i := by
  have hs : ∀ j : Set.Iio i, ν j ≤ ν i :=
    fun j => ((lt_succ _).trans ((lt_succ _).trans (hgap j.property))).le
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · obtain ⟨k, hjk⟩ := hnext j
    exact (hgap hjk).le.trans (cutSup_ge hs k)
  · exact ciSup_mono Cardinal.bddAbove_of_small fun _ => ((lt_succ _).trans (lt_succ _)).le

/-- Explicit interface for a full product of forcing blocks on any well-ordered
index type (in particular the cofinality ordinal's ToType). -/
theorem ground_product_bounds_of_spacing {I : Type u} [LinearOrder I] {ν : I → Cardinal.{u}}
    {Q : I → Type u} {κ : Cardinal.{u}}
    (hwf : WellFounded ((· < ·) : I → I → Prop)) (hspacing : Spacing ν)
    (hQ : ∀ i, #(Q i) = succ (succ (ν i)))
    (hν : ∀ i, ℵ₀ ≤ ν i) (hwidth : ∀ i, #I < ν i)
    (hκ : IsSingular κ) (hbelow : ∀ i, ν i < κ) (hsize : #I ≤ κ)
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c) :
    (∀ i, #((j : Set.Iio i) → Q j) < ν i) ∧
    (∀ i, #((j : Set.Iic i) → Q j) = succ (succ (ν i))) ∧
      #((j : I) → Q j) ≤ succ κ :=
  ground_product_bounds hQ hν hwidth (spacing_all_lt hwf hspacing)
    (spacing_at_limit hspacing) hκ hbelow hsize hGCH

/-- Ground η_i ^ τ_i = η_i, and τ_i ^ ε = τ_i at the nonzero
exponents below ν_i that are used in the isolated-coordinate argument. -/
theorem block_exponents {c e : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (he : e ≤ c) (he0 : e ≠ 0) :
    (succ (succ c)) ^ succ c = succ (succ c) ∧ succ c ^ e = succ c := by
  have ht : ℵ₀ ≤ succ c := hc.trans (lt_succ _).le
  exact ⟨successor_power_of_gch ht (hGCH _ ht) le_rfl (ne_of_gt (aleph0_pos.trans_le ht)),
    successor_power_of_gch hc (hGCH _ hc) he he0⟩

end SparseSpectrum


namespace SparseSpectrum
open Cardinal Order Ordinal

abbrev Index (κ : Cardinal.{u}) := κ.ord.cof.ord.ToType

/-- Witness to the exact unbounded spacing required before any forcing is done.
The optional threshold accommodates the non-fixed-target spectrum corollary. -/
structure GroundScale (κ θ : Cardinal.{u}) where
  ν : Index κ → Cardinal.{u}
  width : ∀ i, κ.ord.cof < ν i
  above : ∀ i, θ < ν i
  below : ∀ i, ν i < κ
  regular : ∀ i, Cardinal.IsRegular (ν i)
  cofinal : ∀ d < κ, ∃ i, d < ν i
  spacing : Spacing ν

private theorem indexHead_size_lt {κ : Cardinal.{u}} (i : Index κ) :
    #(Set.Iio i) < κ.ord.cof := by
  have he : Cardinal.ord #(Index κ) = typeLT (Index κ) := by
    rw [show #(Index κ) = κ.ord.cof from mk_ord_toType _]
    exact (type_toType _).symm
  simpa only [Index, mk_ord_toType] using Cardinal.mk_Iio_lt i he

noncomputable def GroundScale.of_singular {κ θ : Cardinal.{u}}
    (hκ : κ.IsSingular) (hθ : θ < κ) : GroundScale κ θ := by
  classical
  have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne (fun he => not_isSingular_aleph0 (he.symm ▸ hκ))
  have hEx := Ordinal.exists_isFundamentalSeq (o := κ.ord) rfl
  let f := Classical.choose hEx
  have hf := Classical.choose_spec hEx
  let seed (i : Index κ) : Cardinal.{u} := (f (Ordinal.ToType.toOrd i)).val.card
  have hseed : ∀ i, seed i < κ := fun i => lt_ord.mp (f (Ordinal.ToType.toOrd i)).property
  let build (i : Index κ) (a : ∀ j : Index κ, j < i → Cardinal.{u}) : Cardinal.{u} :=
    succ (max (max (max ℵ₀ θ) κ.ord.cof)
      (max (seed i) (succ (⨆ j : Set.Iio i, succ (succ (a j j.property))))))
  let ν := (wellFounded_lt (α := Index κ)).fix build
  have step (i : Index κ) :
      ν i = succ (max (max (max ℵ₀ θ) κ.ord.cof)
        (max (seed i) (succ (⨆ j : Set.Iio i, succ (succ (ν j)))))) := by
    exact (wellFounded_lt (α := Index κ)).fix_eq build i
  have below (i : Index κ) : ν i < κ := by
    induction i using (wellFounded_lt (α := Index κ)).induction with
    | h i ih =>
      rw [step]
      apply hκ.isSuccLimit.succ_lt
      refine max_lt_iff.2 ⟨max_lt_iff.2 ⟨max_lt_iff.2 ⟨hω, hθ⟩, hκ.cof_ord_lt⟩,
        max_lt_iff.2 ⟨hseed i, hκ.isSuccLimit.succ_lt ?_⟩⟩
      exact iSup_lt_of_lt_cof_ord (indexHead_size_lt i) (fun j =>
        hκ.isSuccLimit.succ_lt (hκ.isSuccLimit.succ_lt (ih j (show (j : Index κ) < i from j.property))))
  have limitGap (i : Index κ) : succ (⨆ j : Set.Iio i, succ (succ (ν j))) < ν i := by
    rw [step]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_succ _)
  refine ⟨ν, fun i => ?_, fun i => ?_, below, fun i => ?_, ?_, ⟨?_, fun i _ _ => limitGap i⟩⟩
  · rw [step]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_succ _)
  · rw [step]
    exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (lt_succ _)
  · rw [step]
    exact isRegular_succ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · intro d hd
    have hp := ord_lt_ord.mpr (hκ.isSuccLimit.succ_lt hd)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range ⟨(succ d).ord, hp⟩
    let i : Index κ := Ordinal.ToType.mk j
    change (succ d).ord ≤ (f j).val at hj
    have he : (succ d).ord ≤ (f (Ordinal.ToType.toOrd i)).val := by
      simpa only [i, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hj
    refine ⟨i, (lt_succ d).trans_le ((ord_le.mp he).trans ?_)⟩
    change seed i ≤ ν i
    rw [step]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (lt_succ _).le
  · intro i j _
    exact (le_ciSup Cardinal.bddAbove_of_small j).trans_lt ((lt_succ _).trans (limitGap i))

/-- Instantiates the full product result with the actual index type and with
blocks of the precise advertised sizes. It does not assume successor
filtration, regularity of the singular target, or closure in a later model. -/
theorem GroundScale.product_bounds {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : GroundScale κ θ) (Q : Index κ → Type u)
    (hQ : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c) :
    (∀ i, #((j : Set.Iio i) → Q j) < A.ν i) ∧
    (∀ i, #((j : Set.Iic i) → Q j) = succ (succ (A.ν i))) ∧
    #((j : Index κ) → Q j) ≤ succ κ :=
  ground_product_bounds_of_spacing wellFounded_lt A.spacing hQ
    (fun i => (A.regular i).aleph0_le) (by simpa only [Index, mk_ord_toType] using A.width)
    hκ A.below (by simpa only [Index, mk_ord_toType] using hκ.cof_ord_lt.le) hGCH

/-- No two exceptional regular cardinals are successive. -/
theorem GroundScale.no_consecutive {κ θ : Cardinal.{u}} (A : GroundScale κ θ) :
    ∀ i j, A.ν j ≠ succ (A.ν i) := by
  have hgap : ∀ {i j : Index κ}, i < j → succ (succ (A.ν i)) < A.ν j :=
    spacing_all_lt wellFounded_lt A.spacing
  intro i j he
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((lt_succ _).trans (hgap h)).ne' he
  · exact (lt_succ _).ne he
  · exact (((lt_succ _).trans ((lt_succ _).trans (hgap h))).trans (lt_succ _)).ne he

end SparseSpectrum


namespace SparseSpectrum
open Cardinal Order

/-- A statement in one ambient ZFC universe: all decreasing ordinal
chains of size less than c have a lower bound. -/
def ClosedBelow (c : Cardinal.{u}) (Q : Type u) [Preorder Q] : Prop :=
  ∀ o : Ordinal.{u}, o.card < c → ∀ a : o.ToType → Q, Antitone a →
    ∃ q : Q, ∀ i, q ≤ a i

theorem ClosedBelow.mono {Q : Type u} [Preorder Q] {c d : Cardinal.{u}}
    (h : ClosedBelow d Q) (hc : c ≤ d) :
    ClosedBelow c Q :=
  fun o ho a ha => h o (ho.trans_le hc) a ha

theorem closedBelow_fullPi {I : Type u} {Q : I → Type u} [∀ i, Preorder (Q i)]
    {c : Cardinal.{u}} (h : ∀ i, ClosedBelow c (Q i)) :
    ClosedBelow c ((i : I) → Q i) := by
  classical
  intro o ho a ha
  have H (j : I) : ∃ q : Q j, ∀ (i : o.ToType), q ≤ a i j :=
    h j o ho (fun i => a i j) (fun _ _ hle => ha hle j)
  choose q hq using H
  exact ⟨q, fun i j => hq j i⟩

/-- Ground product decomposes literally at an arbitrary cut, preserving the
forcing order, before saying anything about generics. -/
noncomputable def splitFullProduct {I : Type u} {Q : I → Type u} [∀ i, Preorder (Q i)]
    (p : I → Prop) [DecidablePred p] :
    ((i : I) → Q i) ≃o (((i : Subtype p) → Q i) × ((i : {a // ¬p a}) → Q i)) where
  toEquiv := Equiv.piEquivPiSubtypeProd p Q
  map_rel_iff' := by
    intro a b
    change ((∀ i : Subtype p, a i ≤ b i) ∧ (∀ i : {a // ¬p a}, a i ≤ b i)) ↔
      ∀ i, a i ≤ b i
    refine ⟨fun h i => ?_, fun h => ⟨fun i => h i, fun i => h i⟩⟩
    by_cases hi : p i
    · exact h.1 ⟨i, hi⟩
    · exact h.2 ⟨i, hi⟩

/-- The actual full tail has closed dense data *in the ground universe*.
No assertion about preserved closure after the earlier product is made. -/
theorem GroundScale.tail_closed_dense {κ θ : Cardinal.{u}} (A : GroundScale κ θ)
    (Q : Index κ → Type u) [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i (x : Q i), ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i))) (i : Index κ) :
    ClosedBelow (A.ν i) ((j : Set.Ici i) → Subtype (D j)) ∧
    ∀ x : (j : Set.Ici i) → Q j, ∃ q : (j : Set.Ici i) → Subtype (D j),
      ∀ j, (q j).val ≤ x j := by
  have hgap : ∀ {a b : Index κ}, a < b → succ (succ (A.ν a)) < A.ν b :=
    spacing_all_lt wellFounded_lt A.spacing
  refine ⟨closedBelow_fullPi (fun j => (hclosed j).mono ?_), ?_⟩
  · rcases (Set.mem_Ici.1 j.property).eq_or_lt with hj | hj
    · exact congrArg A.ν hj |>.le
    · exact ((lt_succ _).trans ((lt_succ _).trans (hgap hj))).le
  · intro x
    choose q hq using fun j : Set.Ici i => hdense j (x j)
    exact ⟨q, hq⟩

end SparseSpectrum




set_option warningAsError true


namespace LockedRows
open Set Cardinal Order

/-- Poor–Shelah Definition 3.22(1), with stronger conditions smaller.
A total raw payload is required to be empty on inactive rows; an active row
may still be empty. Keeping this distinction is essential to locking. -/
@[ext]
structure Row (A B : Type u) (c : Cardinal.{u}) where
  dom : Set A
  value : A → Set B
  dom_small : #dom < c
  value_small : ∀ a, #(value a) < c
  off_dom : ∀ a ∉ dom, value a = ∅

variable {A B : Type u} {c : Cardinal.{u}}

instance : LE (Row A B c) where
  le q p := p.dom ⊆ q.dom ∧ (∀ a, p.value a ⊆ q.value a) ∧
    ∀ a ∈ p.dom, ∀ b ∈ p.dom, a ≠ b → q.value a ∩ q.value b = p.value a ∩ p.value b

theorem dom_mono {p q : Row A B c} (h : q ≤ p) : p.dom ⊆ q.dom := h.1

theorem value_mono {p q : Row A B c} (h : q ≤ p) (a : A) :
    p.value a ⊆ q.value a := h.2.1 a

theorem lock {p q : Row A B c} (h : q ≤ p) {a b : A}
    (ha : a ∈ p.dom) (hb : b ∈ p.dom) (hab : a ≠ b) :
    q.value a ∩ q.value b = p.value a ∩ p.value b := h.2.2 a ha b hb hab

instance : PartialOrder (Row A B c) where
  le_refl p := ⟨fun _ h => h, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩
  le_trans p q r hpq hqr := ⟨(dom_mono hqr).trans (dom_mono hpq),
    fun a => (value_mono hqr a).trans (value_mono hpq a),
    fun a ha b hb hab => (lock hpq (dom_mono hqr ha) (dom_mono hqr hb) hab).trans
      (lock hqr ha hb hab)⟩
  le_antisymm p q h₁ h₂ := by
    exact Row.ext (Subset.antisymm (dom_mono h₂) (dom_mono h₁))
      (funext fun a => Subset.antisymm (value_mono h₂ a) (value_mono h₁ a))

def empty (hc : 0 < c) : Row A B c where
  dom := ∅
  value _ := ∅
  dom_small := by simpa using hc
  value_small _ := by simpa using hc
  off_dom _ _ := rfl

theorem le_empty (hc : 0 < c) (p : Row A B c) : p ≤ empty hc :=
  ⟨Set.empty_subset _, fun _ => Set.empty_subset _, fun _ h => (Set.notMem_empty _ h).elim⟩

/-- Directed in the direction extensions run (toward stronger conditions). -/
def DirectedBelow {I P : Type u} [LE P] (f : I → P) : Prop :=
  ∀ i j, ∃ k, f k ≤ f i ∧ f k ≤ f j

/-- The union is a true ground condition: simultaneous cardinal bounds hold
both for its support and for every row separately. -/
def rowUnion {I : Type u} {c : Cardinal.{u}} (hc : Cardinal.IsRegular c)
    (hi : #I < c) (f : I → Row A B c) : Row A B c where
  dom := ⋃ i, (f i).dom
  value a := ⋃ i, (f i).value a
  dom_small := (card_iUnion_lt_iff_forall_of_isRegular hc hi).2 (fun i => (f i).dom_small)
  value_small a := (card_iUnion_lt_iff_forall_of_isRegular hc hi).2 (fun i => (f i).value_small a)
  off_dom a ha := eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have e := (f i).off_dom a (fun hak => ha (mem_iUnion.2 ⟨i, hak⟩))
    rw [e] at hi
    exact notMem_empty x hi

theorem rowUnion_stronger {I : Type u} (hc : Cardinal.IsRegular c) (hi : #I < c)
    {f : I → Row A B c} (hd : DirectedBelow f) (i : I) :
    rowUnion hc hi f ≤ f i := by
  refine ⟨subset_iUnion (fun j => (f j).dom) i, fun a => subset_iUnion (fun j => (f j).value a) i,
    fun a ha b hb hab => ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2
    obtain ⟨l, hlj, hlk⟩ := hd j k
    obtain ⟨m, hmi, hml⟩ := hd i l
    have hm : x ∈ (f m).value a ∩ (f m).value b :=
      ⟨value_mono (hml.trans hlj) a hj, value_mono (hml.trans hlk) b hk⟩
    rwa [lock hmi ha hb hab] at hm
  · exact inter_subset_inter (subset_iUnion (fun j => (f j).value a) i)
      (subset_iUnion (fun j => (f j).value b) i)

theorem rowUnion_greatest_lower {I : Type u} (hc : Cardinal.IsRegular c) (hi : #I < c)
    {f : I → Row A B c} (hd : DirectedBelow f) {q : Row A B c} (hq : ∀ i, q ≤ f i) :
    q ≤ rowUnion hc hi f := by
  refine ⟨iUnion_subset fun i => dom_mono (hq i),
    fun a => iUnion_subset fun i => value_mono (hq i) a, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, hai⟩ := mem_iUnion.1 ha
  obtain ⟨j, hbj⟩ := mem_iUnion.1 hb
  obtain ⟨k, hki, hkj⟩ := hd i j
  refine Subset.antisymm ?_ (inter_subset_inter (iUnion_subset fun i => value_mono (hq i) a)
    (iUnion_subset fun i => value_mono (hq i) b))
  rw [lock (hq k) (dom_mono hki hai) (dom_mono hkj hbj) hab]
  exact inter_subset_inter (subset_iUnion (fun i => (f i).value a) k)
    (subset_iUnion (fun i => (f i).value b) k)

end LockedRows


namespace LockedRows
open Set Cardinal Order

variable {A B : Type u} {c : Cardinal.{u}}

/-- Poor–Shelah Definition 3.22(2): a smaller-tier active row is active
above, and its payload is included there. -/
def Coherent {K : Type u} [Preorder K] (μ : K → Cardinal.{u}) :=
  {f : ∀ k, Row A B (μ k) //
    ∀ ⦃j k⦄, j < k → (f j).dom ⊆ (f k).dom ∧ ∀ a, (f j).value a ⊆ (f k).value a}

/-- Union is the exact lower (stronger) bound in the full coherent preparation.
Neither chain condition nor any cross-model closure is hidden here. -/
def coherentUnion {K I : Type u} [Preorder K] (μ : K → Cardinal.{u})
    (hμ : ∀ k, Cardinal.IsRegular (μ k)) (hi : ∀ k, #I < μ k)
    (f : I → Coherent (A := A) (B := B) μ) :
    Coherent (A := A) (B := B) μ := by
  refine ⟨fun k => rowUnion (hμ k) (hi k) (fun i => (f i).val k), ?_⟩
  intro j k hjk
  exact ⟨iUnion_mono fun i => ((f i).property hjk).1,
    fun a => iUnion_mono fun i => ((f i).property hjk).2 a⟩

theorem coherentUnion_stronger {K I : Type u} [Preorder K] {μ : K → Cardinal.{u}}
    (hμ : ∀ k, Cardinal.IsRegular (μ k)) (hi : ∀ k, #I < μ k)
    {f : I → Coherent (A := A) (B := B) μ}
    (hdir : ∀ i j, ∃ k, ∀ a, (f k).val a ≤ (f i).val a ∧ (f k).val a ≤ (f j).val a)
    (i : I) (k : K) :
    (coherentUnion μ hμ hi f).val k ≤ (f i).val k :=
  rowUnion_stronger (hμ k) (hi k)
    (fun a b => let ⟨d, hd⟩ := hdir a b; ⟨d, hd k⟩) i

theorem coherentUnion_greatest_lower {K I : Type u} [Preorder K] {μ : K → Cardinal.{u}}
    (hμ : ∀ k, Cardinal.IsRegular (μ k)) (hi : ∀ k, #I < μ k)
    {f : I → Coherent (A := A) (B := B) μ} {q : Coherent (A := A) (B := B) μ}
    (hdir : ∀ i j, ∃ k, ∀ a, (f k).val a ≤ (f i).val a ∧ (f k).val a ≤ (f j).val a)
    (hq : ∀ i k, q.val k ≤ (f i).val k) (k : K) :
    q.val k ≤ (coherentUnion μ hμ hi f).val k :=
  rowUnion_greatest_lower (hμ k) (hi k)
    (fun a b => let ⟨d, hd⟩ := hdir a b; ⟨d, hd k⟩) (fun i => hq i k)

/-- Ground domain extension retaining old payloads and thus all old locks. -/
def insertDomain (p : Row A B c) {s : Set A}
    (hs : p.dom ⊆ s) (hsmall : #s < c) : Row A B c :=
  ⟨s, p.value, hsmall, p.value_small, fun a ha => p.off_dom a (fun h => ha (hs h))⟩

theorem insertDomain_le (p : Row A B c) {s : Set A}
    (hs : p.dom ⊆ s) (hsmall : #s < c) :
    insertDomain p hs hsmall ≤ p := ⟨hs, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩

/-- Each occupied pair has its intersection decided for every later extension,
even if the two point-memberships are witnessed at different members of a
filter. This uses exactly downward directedness, not genericity. -/
theorem union_inter_of_directed {I : Type u} {f : I → Row A B c}
    (hd : DirectedBelow f) (i : I) {a b : A} (ha : a ∈ (f i).dom)
    (hb : b ∈ (f i).dom) (hab : a ≠ b) :
    (⋃ j, (f j).value a) ∩ (⋃ j, (f j).value b) = (f i).value a ∩ (f i).value b := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2
    obtain ⟨l, hlj, hlk⟩ := hd j k
    obtain ⟨m, hmi, hml⟩ := hd i l
    have hm : x ∈ (f m).value a ∩ (f m).value b :=
      ⟨value_mono (hml.trans hlj) a hj, value_mono (hml.trans hlk) b hk⟩
    rwa [lock hmi ha hb hab] at hm
  · exact inter_subset_inter (subset_iUnion (fun j => (f j).value a) i)
      (subset_iUnion (fun j => (f j).value b) i)

/-- Reusable exactly upon obtaining a filter that meets the row-pair occupation
requirements; does not claim such a filter exists in the ground. -/
theorem union_inter_small_of_occupied {I : Type u} {f : I → Row A B c}
    (hd : DirectedBelow f) (hpair : ∀ a b : A, a ≠ b → ∃ i, a ∈ (f i).dom ∧ b ∈ (f i).dom)
    {a b : A} (hab : a ≠ b) :
    #(↑((⋃ j, (f j).value a) ∩ (⋃ j, (f j).value b)) : Type u) < c := by
  obtain ⟨i, ha, hb⟩ := hpair a b hab
  rw [union_inter_of_directed hd i ha hb hab]
  exact (mk_le_mk_of_subset inter_subset_left).trans_lt ((f i).value_small a)

end LockedRows


namespace LockedRows
open Set Cardinal Order
variable {A B : Type u} {c : Cardinal.{u}}

theorem insert_card_lt {A : Type u} (hc : ℵ₀ ≤ c) {s : Set A} (hs : #s < c) (a : A) :
    #(↑(insert a s) : Type u) < c := by
  rw [← singleton_union]
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt hc
    (by simpa only [mk_singleton] using one_lt_aleph0.trans_le hc) hs)

theorem occupy_pair_dense (hc : ℵ₀ ≤ c) (p : Row A B c) (a b : A) :
    ∃ q ≤ p, a ∈ q.dom ∧ b ∈ q.dom := by
  let s := insert a (insert b p.dom)
  have hs : p.dom ⊆ s := fun _ h => mem_insert_of_mem _ (mem_insert_of_mem _ h)
  let q := insertDomain p hs (insert_card_lt hc (insert_card_lt hc p.dom_small b) a)
  exact ⟨q, insertDomain_le .., mem_insert _ _, mem_insert_of_mem _ (mem_insert _ _)⟩

/-- A missing point can be locked out. Activate its row if necessary and
put the point only in a fresh blocker row. Since the freshly occupied pair's
intersection excludes the point, every subsequent extension still excludes
it from the queried row. This is a raw forcing decision lemma with no names. -/
theorem avoid_missing_forever (hc : ℵ₀ ≤ c) (ha : c ≤ #A)
    (p : Row A B c) (a : A) {x : B} (hx : x ∉ p.value a) :
    ∃ q ≤ p, a ∈ q.dom ∧ ∀ r ≤ q, x ∉ r.value a := by
  classical
  let S := insert a p.dom
  have hS : #S < c := insert_card_lt hc p.dom_small a
  have hnew : ∃ b, b ∉ S := by
    by_contra! h
    have he : S = Set.univ := Set.eq_univ_of_forall h
    rw [he, mk_univ] at hS
    exact hS.not_ge ha
  obtain ⟨b, hb⟩ := hnew
  have hba : b ≠ a := fun e => hb (e.symm ▸ mem_insert a p.dom)
  have hbp : b ∉ p.dom := fun h => hb (mem_insert_of_mem _ h)
  let U := insert b S
  let v := Function.update p.value b {x}
  have vOld : ∀ z ∈ p.dom, v z = p.value z := by
    intro z hz
    have hzb : z ≠ b := fun e => hbp (e ▸ hz)
    exact Function.update_of_ne hzb _ _
  let q : Row A B c :=
    ⟨U, v, insert_card_lt hc hS b,
      fun z => by
        by_cases e : z = b
        · subst z
          simpa [v] using one_lt_aleph0.trans_le hc
        · simpa only [v, Function.update_of_ne e] using p.value_small z,
      fun z hz => by
        have e : z ≠ b := fun h => hz (h.symm ▸ mem_insert b S)
        rw [show v z = p.value z from Function.update_of_ne e _ _]
        exact p.off_dom z (fun h => hz (mem_insert_of_mem _ (mem_insert_of_mem _ h)))⟩
  have hqp : q ≤ p := by
    refine ⟨fun _ h => mem_insert_of_mem _ (mem_insert_of_mem _ h), ?_, ?_⟩
    · intro z
      by_cases e : z = b
      · subst z
        rw [p.off_dom b hbp]
        exact Set.empty_subset _
      · rw [show q.value z = p.value z from Function.update_of_ne e _ _]
    · intro z hz w hw _
      change v z ∩ v w = p.value z ∩ p.value w
      rw [vOld z hz, vOld w hw]
  have qa : a ∈ q.dom := mem_insert_of_mem _ (mem_insert _ _)
  have qb : b ∈ q.dom := mem_insert _ _
  have qxa : x ∉ q.value a := by
    change x ∉ v a
    simpa only [v, Function.update_of_ne hba.symm] using hx
  have qxb : x ∈ q.value b := by simp [q, v]
  refine ⟨q, hqp, qa, fun r hr hxr => qxa ?_⟩
  have h : x ∈ r.value a ∩ r.value b := ⟨hxr, value_mono hr b qxb⟩
  rw [lock hr qa qb hba.symm] at h
  exact h.1

/-- The raw extension test for a positive entry really equals lookup in
the original payload: no condition can force an unincluded point by an
implicit side constraint of this row order. -/
theorem necessary_membership_iff_payload (hc : ℵ₀ ≤ c) (ha : c ≤ #A)
    (p : Row A B c) (a : A) (x : B) :
    (∀ q ≤ p, ∃ r ≤ q, x ∈ r.value a) ↔ x ∈ p.value a := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q, hqp, _, hq⟩ := avoid_missing_forever hc ha p a hn
    obtain ⟨r, hr, hx⟩ := h q hqp
    exact hq r hr hx
  · exact fun h q hq => ⟨q, le_rfl, value_mono hq a h⟩

end LockedRows


namespace LockedRows
open Set Cardinal Order
variable {A B : Type u} {c d : Cardinal.{u}}

/-- The actual two-tier case; the top projection lifts every stronger top
condition without modifying the lower condition. -/
def TwoTier (A B : Type u) (c d : Cardinal.{u}) :=
  {p : Row A B c × Row A B d //
    p.1.dom ⊆ p.2.dom ∧ ∀ a, p.1.value a ⊆ p.2.value a}

def TwoTier.liftTop (p : TwoTier A B c d) (q : Row A B d)
    (hq : q ≤ p.val.2) : TwoTier A B c d :=
  ⟨(p.val.1, q), p.property.1.trans (dom_mono hq),
    fun a => (p.property.2 a).trans (value_mono hq a)⟩

theorem TwoTier.liftTop_le (p : TwoTier A B c d) (q : Row A B d)
    (hq : q ≤ p.val.2) :
    (p.liftTop q hq).val.1 ≤ p.val.1 ∧ (p.liftTop q hq).val.2 ≤ p.val.2 :=
  ⟨le_rfl, hq⟩

/-- After fixing the top family F, the thinning is the literal row subtype
whose smaller payloads stay inside F. Directed unions remain in that subtype. -/
def Thinning (F : A → Set B) (c : Cardinal.{u}) :=
  {p : Row A B c // ∀ a, p.value a ⊆ F a}

def thinningUnion {I : Type u} {F : A → Set B} (hc : Cardinal.IsRegular c)
    (hi : #I < c) (f : I → Thinning F c) : Thinning F c :=
  ⟨rowUnion hc hi (fun i => (f i).val), fun a => iUnion_subset fun i => (f i).property a⟩

theorem thinningUnion_greatest_lower {I : Type u} {F : A → Set B}
    (hc : Cardinal.IsRegular c) (hi : #I < c) {f : I → Thinning F c}
    (hdir : DirectedBelow (fun i => (f i).val)) :
    (∀ i, (thinningUnion hc hi f).val ≤ (f i).val) ∧
    (∀ q : Thinning F c, (∀ i, q.val ≤ (f i).val) → q.val ≤ (thinningUnion hc hi f).val) :=
  ⟨rowUnion_stronger hc hi hdir, fun _ => rowUnion_greatest_lower hc hi hdir⟩

/-- Readback lemma for the density direction of the two-step comparison:
once the raw top forces all ground payload memberships, a top extension
can literally include the lower row condition as a coherent pair.
One must separately decide the whole lower *name* to a ground object. -/
theorem promote_decided_lower (hd : ℵ₀ ≤ d) (hA : d ≤ #A) (hcd : c ≤ d)
    (p : Row A B d) (q : Row A B c)
    (hname : ∀ a x, x ∈ q.value a → ∀ r ≤ p, ∃ s ≤ r, x ∈ s.value a) :
    ∃ t : TwoTier A B c d, t.val.1 = q ∧ t.val.2 ≤ p := by
  have hval : ∀ a, q.value a ⊆ p.value a :=
    fun a x hx => (necessary_membership_iff_payload hd hA p a x).1 (hname a x hx)
  let s := p.dom ∪ q.dom
  have hsmall : #s < d := (mk_union_le _ _).trans_lt <|
    add_lt_of_lt hd p.dom_small (q.dom_small.trans_le hcd)
  let p' := insertDomain p (subset_union_left : p.dom ⊆ s) hsmall
  have hp' : p' ≤ p := insertDomain_le ..
  exact ⟨⟨(q, p'), subset_union_right, hval⟩, rfl, hp'⟩

end LockedRows


namespace LockedRows
open Set Cardinal Order
variable {A B : Type u} {c : Cardinal.{u}}

/-- The literal union condition; cardinals for the two finite unions are
bounded by infinitude, not a chain-condition assumption. -/
def joinRaw (hc : ℵ₀ ≤ c) (p q : Row A B c) : Row A B c where
  dom := p.dom ∪ q.dom
  value a := p.value a ∪ q.value a
  dom_small := (mk_union_le _ _).trans_lt (add_lt_of_lt hc p.dom_small q.dom_small)
  value_small a := (mk_union_le _ _).trans_lt (add_lt_of_lt hc (p.value_small a) (q.value_small a))
  off_dom a ha := by
    rw [p.off_dom a (fun h => ha (Or.inl h)), q.off_dom a (fun h => ha (Or.inr h)), empty_union]

def payload (p : Row A B c) : Set B := ⋃ a, p.value a

/-- Traces on the common payload, plus complete lock agreement on the root,
suffice for actual compatibility. This is the local compatibility calculation
used after any Delta-system and counting thinning; those thinning theorems
are not assumptions concealed in this lemma. -/
theorem joinRaw_le (hc : ℵ₀ ≤ c) {p q : Row A B c}
    (htrace : ∀ a ∈ p.dom ∩ q.dom, ∀ x ∈ payload p ∩ payload q,
      x ∈ p.value a ↔ x ∈ q.value a)
    (hlock : ∀ a ∈ p.dom ∩ q.dom, ∀ b ∈ p.dom ∩ q.dom, a ≠ b →
      p.value a ∩ p.value b = q.value a ∩ q.value b) :
    joinRaw hc p q ≤ p := by
  classical
  have ha (a : A) (x : B) (h : x ∈ q.value a) : a ∈ q.dom := by
    by_contra hn
    exact notMem_empty x (q.off_dom a hn ▸ h)
  have hv (r : Row A B c) (a : A) : r.value a ⊆ payload r := subset_iUnion _ a
  refine ⟨subset_union_left, fun _ => subset_union_left, fun a hap b hbp hab => ?_⟩
  change (p.value a ∪ q.value a) ∩ (p.value b ∪ q.value b) = p.value a ∩ p.value b
  refine Subset.antisymm ?_ (inter_subset_inter subset_union_left subset_union_left)
  intro x hx
  rcases hx.1 with hpa | hqa <;> rcases hx.2 with hpb | hqb
  · exact ⟨hpa, hpb⟩
  · exact ⟨hpa, (htrace b ⟨hbp, ha b x hqb⟩ x ⟨hv p a hpa, hv q b hqb⟩).2 hqb⟩
  · exact ⟨(htrace a ⟨hap, ha a x hqa⟩ x ⟨hv p b hpb, hv q a hqa⟩).2 hqa, hpb⟩
  · rw [hlock a ⟨hap, ha a x hqa⟩ b ⟨hbp, ha b x hqb⟩ hab]
    exact ⟨hqa, hqb⟩

theorem joinRaw_le_both (hc : ℵ₀ ≤ c) {p q : Row A B c}
    (htrace : ∀ a ∈ p.dom ∩ q.dom, ∀ x ∈ payload p ∩ payload q,
      x ∈ p.value a ↔ x ∈ q.value a)
    (hlock : ∀ a ∈ p.dom ∩ q.dom, ∀ b ∈ p.dom ∩ q.dom, a ≠ b →
      p.value a ∩ p.value b = q.value a ∩ q.value b) :
    joinRaw hc p q ≤ p ∧ joinRaw hc p q ≤ q := by
  refine ⟨joinRaw_le hc htrace hlock, ?_⟩
  have hh : joinRaw hc p q = joinRaw hc q p := Row.ext (union_comm _ _)
    (funext fun _ => union_comm _ _)
  rw [hh]
  exact joinRaw_le hc (fun a h x hx => (htrace a ⟨h.2, h.1⟩ x ⟨hx.2, hx.1⟩).symm)
    (fun a h b h' e => (hlock a ⟨h.2, h.1⟩ b ⟨h'.2, h'.1⟩ e).symm)

theorem thinning_compatible {F : A → Set B} (hc : ℵ₀ ≤ c) {p q : Thinning F c}
    (htrace : ∀ a ∈ p.val.dom ∩ q.val.dom, ∀ x ∈ payload p.val ∩ payload q.val,
      x ∈ p.val.value a ↔ x ∈ q.val.value a)
    (hlock : ∀ a ∈ p.val.dom ∩ q.val.dom, ∀ b ∈ p.val.dom ∩ q.val.dom, a ≠ b →
      p.val.value a ∩ p.val.value b = q.val.value a ∩ q.val.value b) :
    ∃ r : Thinning F c, r.val ≤ p.val ∧ r.val ≤ q.val :=
  ⟨⟨joinRaw hc p.val q.val, fun a => union_subset (p.property a) (q.property a)⟩,
    joinRaw_le_both hc htrace hlock⟩

end LockedRows






set_option warningAsError true


namespace DeltaCount
open Cardinal Order Set Ordinal

/-- Exact cardinal count of strict-small subsets, including finite and
empty subsets, without a uniform choice of enumerations as input. -/
theorem small_subsets_card_le {A : Type u} {k m : Cardinal.{u}}
    (hm : ℵ₀ ≤ m) (hk : k ≤ m) (hA : #A ≤ m) (hpow : m ^< k ≤ m) :
    #{ S : Set A // #S < k } ≤ m := by
  classical
  let I := k.ord.ToType
  let c (i : I) : Cardinal.{u} := ((Ordinal.ToType.toOrd i).val).card
  have hc (i : I) : c i < k := Cardinal.lt_ord.1 (Ordinal.ToType.toOrd i).property
  let V (i : I) := { S : Set A // #S ≤ c i }
  let f (s : {S : Set A // #S < k}) : (i : I) × V i :=
    let i : I := Ordinal.ToType.mk ⟨(#s.val).ord, Cardinal.ord_lt_ord.2 s.property⟩
    ⟨i, ⟨s.val, by
      simp only [c, i, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply, card_ord, le_refl]⟩⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    exact congrArg (fun z : (i : I) × V i => z.2.val) hst
  have hb (i : I) : #(V i) ≤ m := calc
    #(V i) ≤ (max #A ℵ₀) ^ c i := mk_bounded_set_le A (c i)
    _ ≤ m ^ c i := power_le_power_right (max_le hA hm)
    _ ≤ m ^< k := le_powerlt m (hc i)
    _ ≤ m := hpow
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_sigma]
  exact (sum_le_lift_mk_mul_iSup _).trans <| by
    rw [Cardinal.lift_id, show #I = k from mk_ord_toType _]
    apply (mul_le_mul' hk ?_).trans
    · rw [mul_eq_left hm le_rfl (ne_of_gt (aleph0_pos.trans_le hm))]
    · exact ciSup_le' hb

theorem small_subsets_in_card_le {A : Type u} (S : Set A) {k m : Cardinal.{u}}
    (hm : ℵ₀ ≤ m) (hk : k ≤ m) (hS : #S ≤ m) (hpow : m ^< k ≤ m) :
    #{ T : Set A // T ⊆ S ∧ #T < k } ≤ m := by
  classical
  refine (mk_le_of_injective (f := fun T : {T : Set A // T ⊆ S ∧ #T < k} =>
    (⟨Subtype.val ⁻¹' T.val, by
      exact (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt T.property.2⟩ :
      {U : Set (↥S) // #U < k})) ?_).trans (small_subsets_card_le hm hk hS hpow)
  intro X Y h
  apply Subtype.ext
  have hh : Subtype.val ⁻¹' X.val = (Subtype.val ⁻¹' Y.val : Set (↥S)) := congrArg Subtype.val h
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hy => ?_)
  · have hpre : (⟨x, X.property.1 hx⟩ : S) ∈ Subtype.val ⁻¹' X.val := hx
    rwa [hh] at hpre
  · have hpre : (⟨x, Y.property.1 hy⟩ : S) ∈ Subtype.val ⁻¹' Y.val := hy
    rwa [← hh] at hpre

/-- Strict-small families of entries with at most m choices per entry. -/
theorem dependent_codes_card_le {I : Type u} {k m : Cardinal.{u}}
    (hi : #I < k) (hp : m ^< k ≤ m) (V : I → Type u)
    (h : ∀ i, #(V i) ≤ m) : #((i : I) → V i) ≤ m := by
  rw [mk_pi]
  apply (prod_le_prod _ (fun _ => m) h).trans
  simp only [prod_const, Cardinal.lift_id]
  exact (le_powerlt _ hi).trans hp

end DeltaCount


namespace DeltaCount
open Cardinal Order Set Ordinal

abbrev Stage (m : Cardinal.{u}) := m.ord.ToType

theorem regularStage {m : Cardinal.{u}} (hm : Cardinal.IsRegular m) :
    IsRegularCardinalOrder (Stage m) where
  type_lt_le_ord_cof := by
    change typeLT m.ord.ToType ≤ (Order.cof m.ord.ToType).ord
    rw [type_toType, cof_toType, hm.cof_ord]

theorem stage_cof {m : Cardinal.{u}} (hm : Cardinal.IsRegular m) :
    Order.cof (Stage m) = m := (cof_toType _).trans hm.cof_ord

theorem stage_initial_small {m : Cardinal.{u}} (a : Stage m) : #(Iio a) < m := by
  simpa only [Stage, mk_ord_toType] using
    (Cardinal.mk_Iio_lt a (by
      rw [show #(Stage m) = m from mk_ord_toType _]
      exact (type_toType _).symm))

theorem limit_of_large_cof_Iio {A : Type u} [LinearOrder A] {a : A}
    (h : 1 < Order.cof (Iio a)) : IsSuccLimit a := by
  have hne : Nonempty (Iio a) := by
    by_contra hh
    have := Order.cof_eq_zero_iff.2 (not_nonempty_iff.1 hh)
    rw [this] at h
    exact (by simp : ¬(1 : Cardinal) < 0) h
  have hNoMax : NoMaxOrder (Iio a) := (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 h)
  refine ⟨not_isMin_iff.2 (let ⟨a⟩ := hne; ⟨a, a.property⟩), fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := exists_gt (⟨b, hb.lt⟩ : Iio a)
  exact c.property.not_ge (hb.ge_of_gt hc)

theorem normal_cof_Iio {A B : Type u} [LinearOrder A] [LinearOrder B] {f : A → B}
    (hf : IsNormal f) {a : A} (ha : IsSuccLimit a) :
    Order.cof (Iio (f a)) = Order.cof (Iio a) := by
  let g (b : Iio a) : Iio (f a) := ⟨f b, hf.strictMono b.property⟩
  have hg : StrictMono g := fun _ _ h => hf.strictMono h
  have hcof : IsCofinal (Set.range g) := by
    intro b
    obtain ⟨c, hc, hcb⟩ := (hf.lt_iff_exists_lt ha).1 b.property
    exact ⟨g ⟨c, hc⟩, Set.mem_range_self _, hcb.le⟩
  exact (Order.cof_congr_of_strictMono hg hcof).symm

/-- On a regular larger stage type, there are stationarily many cuts of
any prescribed infinite regular smaller cofinality. -/
theorem stationarity_of_cof {c m : Cardinal.{u}} (hc : Cardinal.IsRegular c)
    (hm : Cardinal.IsRegular m) (hcm : c < m) :
    IsStationary {a : Stage m | Order.cof (Iio a) = c} := by
  let := regularStage hm
  obtain ⟨g⟩ : Nonempty ((c.ord.ToType) <i (Stage m)) := Ordinal.type_lt_iff.1 (by
    rw [type_toType, show typeLT (Stage m) = m.ord from type_toType _]
    exact Cardinal.ord_lt_ord.2 hcm)
  have hg : Order.cof (Iio g.top) = c := by
    rw [Order.cof_Iio, Ordinal.typein_top g, type_toType, hc.cof_ord]
  have hlim : IsSuccLimit g.top :=
    limit_of_large_cof_Iio (by rw [hg]; exact one_lt_aleph0.trans_le hc.aleph0_le)
  intro S hS
  let f : Stage m → Stage m := Subtype.val ∘ Order.enum S hS.isCofinal
  exact ⟨f g.top, (normal_cof_Iio hS.isNormal_enum hlim).trans hg,
    (Order.enum S hS.isCofinal g.top).property⟩

theorem club_Ioi {A : Type u} [LinearOrder A] [NoMaxOrder A] (b : A) : IsClub (Ioi b) where
  dirSupClosed := by
    intro S hS hne _ a ha
    obtain ⟨x, hx⟩ := hne
    exact (hS hx).trans_le (ha.1 hx)
  isCofinal := by
    intro a
    obtain ⟨z, hz⟩ := exists_gt (max b a)
    exact ⟨z, (le_max_left _ _).trans_lt hz, (le_max_right _ _).trans hz.le⟩

theorem stationary_stage_card {m : Cardinal.{u}} (hm : Cardinal.IsRegular m)
    {S : Set (Stage m)} (hS : IsStationary S) :
    #S = m := by
  have hne : Nonempty (Stage m) :=
    Ordinal.nonempty_toType_iff.2 (by simpa using (ne_of_gt (aleph0_pos.trans_le hm.aleph0_le)))
  have hn : NoMaxOrder (Stage m) := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [stage_cof hm]; exact one_lt_aleph0.trans_le hm.aleph0_le))
  have hcof : IsCofinal S := by
    intro a
    obtain ⟨z, hzS, hz⟩ := hS (club_Ioi a)
    exact ⟨z, hzS, hz.le⟩
  exact ((mk_subtype_le _).trans_eq (mk_ord_toType _)).antisymm
    ((stage_cof hm).symm.trans_le (Order.cof_le hcof))

end DeltaCount


namespace DeltaCount
open Order Cardinal Set Ordinal

/-- Generalized Delta thinning on the cardinal order. This is the stationary
pressing-down proof; repeated values of f are allowed. -/
theorem delta_stage {c : Cardinal.{u}} (hc : Cardinal.IsRegular c) (hp : c ^< c ≤ c)
    (f : Stage (succ c) → Set (Stage (succ c))) (hsmall : ∀ i, #(f i) < c) :
    ∃ T : Set (Stage (succ c)), #T = succ c ∧
      ∃ r, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ∩ f j = r := by
  classical
  let m := succ c
  let K := Stage m
  have hm : Cardinal.IsRegular m := isRegular_succ hc.aleph0_le
  have hca : c < m := lt_succ _
  have hω : ℵ₀ < Order.cof K := (hc.aleph0_le.trans_lt hca).trans_eq (stage_cof hm).symm
  let := regularStage hm
  have hne : Nonempty K := Ordinal.nonempty_toType_iff.2 (by
    simpa using ne_of_gt (aleph0_pos.trans_le hm.aleph0_le))
  have hn : NoMaxOrder K := (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1
    (one_lt_aleph0.trans hω))
  have H (i : K) : ∃ b : K, f i ⊆ Iio b := by
    have hnc : ¬ IsCofinal (f i) := fun h =>
      ((hsmall i).trans (hca.trans_eq (stage_cof hm).symm)).not_ge (Order.cof_le h)
    obtain ⟨b, hb⟩ := not_isCofinal_iff_bddAbove.1 hnc
    obtain ⟨z, hz⟩ := exists_gt b
    exact ⟨z, fun x hx => (hb hx).trans_lt hz⟩
  choose b hb using H
  let C : Set K := {j | ∀ i < j, b i < j}
  have hC : IsClub C := IsClub.diag hω.ne' (fun i => club_Ioi (b i))
  let E : Set K := {i | Order.cof (Iio i) = c}
  let S := E ∩ C
  have hE : IsStationary E := stationarity_of_cof hc hm hca
  have hS : IsStationary S := by
    intro z hz
    obtain ⟨i, hi, hicz⟩ := hE (hC.inter hω.ne' hz)
    exact ⟨i, ⟨hi, hicz.1⟩, hicz.2⟩
  have cut_bound (i : K) (hi : i ∈ S) : ∃ a < i, f i ∩ Iio i ⊆ Iio a := by
    let U : Set (Iio i) := Subtype.val ⁻¹' f i
    have hs : #U < c := (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt (hsmall i)
    have hcof : Order.cof (Iio i) = c := hi.1
    have hnc : ¬ IsCofinal U := fun hh => (hcof ▸ hs).not_ge (Order.cof_le hh)
    change ¬ (∀ a : Iio i, ∃ b ∈ U, a ≤ b) at hnc
    push Not at hnc
    obtain ⟨a, ha⟩ := hnc
    exact ⟨a, a.property, fun x hx => (show x < (a : K) from lt_of_not_ge (ha ⟨x, hx.2⟩ hx.1))⟩
  let g (i : K) : K := if hi : i ∈ S then Classical.choose (cut_bound i hi) else i
  have hg (i : K) (hi : i ∈ S) : g i < i ∧ f i ∩ Iio i ⊆ Iio (g i) := by
    simp only [g, dite_eq_left hi]
    exact Classical.choose_spec (cut_bound i hi)
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton hω.ne' hS (fun i hi => (hg i hi).1)
  let S' := S ∩ g ⁻¹' {a}
  have hsmallA : #(Iio a) ≤ c := le_of_lt_succ (stage_initial_small a)
  let Bank := { r : Set K // r ⊆ Iio a ∧ #r < c }
  have hBank : #Bank ≤ c :=
    small_subsets_in_card_le (Iio a) hc.aleph0_le le_rfl hsmallA hp
  let V (r : Bank) : Set K := {i | i ∈ S' ∧ f i ∩ Iio i = r.val}
  have hcover : S' = ⋃ r : Bank, V r := by
    ext i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have he : g i = a := hi.2
      have hsub : f i ∩ Iio i ⊆ Iio a := he ▸ (hg i hi.1).2
      have hsz : #(↑(f i ∩ Iio i) : Type u) < c :=
        (mk_le_mk_of_subset inter_subset_left).trans_lt (hsmall i)
      exact mem_iUnion.2 ⟨⟨f i ∩ Iio i, hsub, hsz⟩, hi, rfl⟩
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hi
      exact hr.1
  have hcardBank : #Bank < Order.cof K := hBank.trans_lt (hca.trans_eq (stage_cof hm).symm)
  have ih : IsStationary (⋃ r : Bank, V r) := by rw [← hcover]; exact ha
  have unionLemma := (isStationary_iUnion_iff (f := V) hω.ne'
    (by simpa only [Cardinal.lift_id] using hcardBank)).1 ih
  obtain ⟨r, hR⟩ := unionLemma
  refine ⟨V r, stationary_stage_card hm hR, r, ?_⟩
  have main (i j : K) (hi : i ∈ V r) (hj : j ∈ V r) (hij : i < j) :
      f i ∩ f j = r.val := by
    have hjC : j ∈ C := hj.1.1.2
    have hsub : f i ⊆ Iio j := fun x hx => (hb i hx).trans (hjC i hij)
    have hr : r.val ⊆ f i := hi.2 ▸ inter_subset_left
    apply Subset.antisymm
    · intro x hx
      rw [← hj.2]
      exact ⟨hx.2, hsub hx.1⟩
    · intro x hx
      refine ⟨hr hx, ?_⟩
      rw [← hj.2] at hx
      exact hx.1
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j hi hj h
  · exact (inter_comm _ _).trans (main j i hj hi h)

end DeltaCount


namespace DeltaCount
open Cardinal Order Set Ordinal

/-- Generalized Delta-system theorem for arbitrary label sets. The union
of the given family is recoded injectively into the larger cardinal;
the ambient label type is not silently assumed small. -/
theorem delta_general {c : Cardinal.{u}} (hc : Cardinal.IsRegular c) (hp : c ^< c ≤ c)
    {A : Type u} (f : Stage (succ c) → Set A) (hs : ∀ i, #(f i) < c) :
    ∃ T : Set (Stage (succ c)), #T = succ c ∧
      ∃ r, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ∩ f j = r := by
  classical
  let K := Stage (succ c)
  let U := ⋃ i : K, f i
  have hU : #U ≤ #K := by
    have hμ : ℵ₀ ≤ #K := by rw [show #K = succ c from mk_ord_toType _]; exact hc.aleph0_le.trans (lt_succ _).le
    refine (mk_iUnion_le f).trans ?_
    apply (mul_le_mul' le_rfl ?_).trans (le_of_eq
      (mul_eq_left hμ le_rfl (ne_of_gt (aleph0_pos.trans_le hμ))))
    exact ciSup_le' (fun i => (hs i).le.trans (by rw [show #K = succ c from mk_ord_toType _]; exact (lt_succ _).le))
  let e : U ↪ K := Classical.choice ((Cardinal.le_def _ _).1 hU)
  let g (i : K) : Set K := e '' (Subtype.val ⁻¹' f i)
  have hg (i : K) : #(g i) < c :=
    mk_image_le.trans_lt ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt (hs i))
  obtain ⟨T, hT, r, hr⟩ := delta_stage hc hp g hg
  refine ⟨T, hT, (Subtype.val : U → A) '' (e ⁻¹' r), ?_⟩
  intro i hi j hj hij
  have he := congrArg (fun s : Set K => e ⁻¹' s) (hr i hi j hj hij)
  simp only [preimage_inter, g, preimage_image_eq _ e.injective] at he
  rw [← he, ← preimage_inter, image_preimage_eq_inter_range, eq_comm, inter_eq_left]
  intro x hx
  exact ⟨⟨x, Set.mem_iUnion.2 ⟨i, hx.1⟩⟩, rfl⟩

/-- For the successor-sized preparation, the higher-tier exponent
assumption follows from plain GCH at the immediately smaller cardinal. -/
theorem successor_small_power {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (h : (2 : Cardinal) ^ c = succ c) : (succ c) ^< succ c ≤ succ c := by
  rw [powerlt_succ (ne_of_gt ((aleph0_pos.trans_le hc).trans (lt_succ _))), ← h, ← power_mul]
  have hm : c * c = c := mul_eq_left hc le_rfl (ne_of_gt (aleph0_pos.trans_le hc))
  rw [hm]

end DeltaCount


namespace DeltaCount
open Cardinal Order Set Ordinal

/-- GCH strictly below the regular c supplies c^{<c}=c.
The bounded-range argument also covers arbitrary singular smaller exponents. -/
theorem regular_small_power_of_local_gch {c : Cardinal.{u}} (hc : Cardinal.IsRegular c)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < c → (2 : Cardinal) ^ b = succ b) :
    c ^< c = c := by
  classical
  rcases hc.aleph0_le.eq_or_lt with hzero | hlarge
  · subst c
    exact powerlt_aleph0 le_rfl
  apply le_antisymm
  · apply powerlt_le.2
    intro e he
    let I := e.ord.ToType
    let K := Stage c
    have hcK : #K = c := mk_ord_toType _
    have hI : #I = e := mk_ord_toType _
    have hne : Nonempty K := Ordinal.nonempty_toType_iff.2 (by
      simpa using ne_of_gt (aleph0_pos.trans_le hc.aleph0_le))
    have hn : NoMaxOrder K := (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1
      ((one_lt_aleph0.trans_le hc.aleph0_le).trans_eq (stage_cof hc).symm))
    have H (f : I → K) : ∃ b : K, ∀ i, f i < b := by
      have hnc : ¬ IsCofinal (Set.range f) := fun h =>
        (mk_range_le.trans_lt (hI.trans_lt (he.trans_eq (stage_cof hc).symm))).not_ge (Order.cof_le h)
      obtain ⟨b, hb⟩ := not_isCofinal_iff_bddAbove.1 hnc
      obtain ⟨z, hz⟩ := exists_gt b
      exact ⟨z, fun i => (hb (Set.mem_range_self i)).trans_lt hz⟩
    let f (g : I → K) : (b : K) × (I → Iio b) :=
      ⟨Classical.choose (H g), fun i => ⟨g i, Classical.choose_spec (H g) i⟩⟩
    have hf : Function.Injective f := by
      intro g g' hh
      exact congrArg (fun x : (b : K) × (I → Iio b) => (fun i => (x.2 i).val)) hh
    have hcodes (b : K) : #(I → Iio b) ≤ c := by
      let a := max (max #I #(Iio b)) ℵ₀
      have ha : a < c := max_lt_iff.2 ⟨max_lt_iff.2 ⟨hI.trans_lt he, stage_initial_small b⟩, hlarge⟩
      have haω : ℵ₀ ≤ a := le_max_right _ _
      have hs : #(Iio b) ≤ a := (le_max_right _ _).trans (le_max_left _ _)
      have hIs : #I ≤ a := (le_max_left _ _).trans (le_max_left _ _)
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      calc
        #(Iio b) ^ #I ≤ a ^ a :=
          (power_le_power_right hs).trans (power_le_power_left (ne_of_gt (aleph0_pos.trans_le haω)) hIs)
        _ = 2 ^ a := power_self_eq haω
        _ = succ a := hGCH a haω ha
        _ ≤ c := succ_le_of_lt ha
    have hcard : #(I → K) ≤ c := (mk_le_of_injective hf).trans (by
      rw [mk_sigma]
      exact (sum_le_lift_mk_mul_iSup _).trans <| by
        rw [Cardinal.lift_id, hcK]
        exact (mul_le_mul' le_rfl (ciSup_le' hcodes)).trans
          (le_of_eq (mul_eq_left hc.aleph0_le le_rfl (ne_of_gt (aleph0_pos.trans_le hc.aleph0_le)))))
    simpa only [mk_arrow, Cardinal.lift_id, hcK, hI] using hcard
  · exact (power_one c).symm.le.trans (le_powerlt c (one_lt_aleph0.trans_le hc.aleph0_le))

end DeltaCount


namespace DeltaCount
open Cardinal Order Set
/-- The exact output of generalized Delta thinning, ready for the
compatibility/counting step. -/
def CommonRoot {I A : Type u} (T : Set I) (f : I → Set A) (r : Set A) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ∩ f j = r

theorem root_subset {I A : Type u} {T : Set I} {f : I → Set A} {r : Set A}
    (h : CommonRoot T f r) {i j : I} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    r ⊆ f i := by
  rw [← h i hi j hj hne]
  exact inter_subset_left

theorem collision_of_card_lt {I X : Type u} {c : Cardinal.{u}} (T : Set I)
    (hT : c < #T) (f : T → X) (hX : #X ≤ c) :
    ∃ i j : T, i ≠ j ∧ f i = f j := by
  classical
  by_contra! h
  exact hT.not_ge ((mk_le_of_injective (f := f) (fun a b hab => Classical.byContradiction fun hn => h a b hn hab)).trans hX)

end DeltaCount

namespace LockedRows
open Cardinal Order Set

variable {A B : Type u} {ν : Cardinal.{u}}

theorem membership_implies_active {p : Row A B ν} {a : A} {x : B} (h : x ∈ p.value a) :
    a ∈ p.dom := by
  by_contra ha
  exact notMem_empty x (p.off_dom a ha ▸ h)

theorem payload_eq_union_active (p : Row A B ν) :
    payload p = ⋃ a : p.dom, p.value a := by
  ext x
  constructor
  · rintro hx
    obtain ⟨a, h⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨a, membership_implies_active h⟩, h⟩
  · rintro hx
    obtain ⟨a, h⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨a, h⟩

theorem payload_card_lt (hν : Cardinal.IsRegular ν) (p : Row A B ν) : #(payload p) < ν := by
  rw [payload_eq_union_active]
  exact (card_iUnion_lt_iff_forall_of_isRegular hν p.dom_small).2 (fun a => p.value_small a)

def ticket (p : Row A B ν) : Set (A ⊕ B) :=
  Sum.inl '' p.dom ∪ Sum.inr '' payload p

theorem ticket_card_lt (hν : Cardinal.IsRegular ν) (p : Row A B ν) : #(ticket p) < ν := by
  apply (mk_union_le _ _).trans_lt
  exact add_lt_of_lt hν.aleph0_le (mk_image_le.trans_lt p.dom_small)
    (mk_image_le.trans_lt (payload_card_lt hν p))

@[simp] theorem inl_mem_ticket {p : Row A B ν} {a : A} :
    Sum.inl a ∈ ticket p ↔ a ∈ p.dom := by simp [ticket]

@[simp] theorem inr_mem_ticket {p : Row A B ν} {b : B} :
    Sum.inr b ∈ ticket p ↔ b ∈ payload p := by simp [ticket]

/-- From one generalized Delta family to an actual compatible pair of
thinning conditions. The trace and lock codes use only the bounded
common root, not the whole ambient allowed row. -/
theorem thinning_compatible_of_delta {I : Type u} (hν : Cardinal.IsRegular ν)
    (hpow : ν ^< ν ≤ ν) {F : A → Set B}
    (hF : ∀ a b, a ≠ b → #(↑(F a ∩ F b) : Type u) ≤ ν)
    (f : I → Thinning F ν) (T : Set I) (hT : ν < #T) (r : Set (A ⊕ B))
    (hroot : DeltaCount.CommonRoot T (fun i => ticket (f i).val) r) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ∃ p : Thinning F ν, p.val ≤ (f i).val ∧ p.val ≤ (f j).val := by
  classical
  have hsub : ∃ i ∈ T, r ⊆ ticket (f i).val := by
    have hne : Nontrivial (↥T) := Cardinal.one_lt_iff_nontrivial.1 (one_lt_aleph0.trans_le hν.aleph0_le |>.trans hT)
    obtain ⟨i, j, h⟩ := exists_pair_ne (↥T)
    exact ⟨i, i.property, DeltaCount.root_subset hroot i.property j.property (fun e => h (Subtype.ext e))⟩
  obtain ⟨k, _, hk⟩ := hsub
  let AR : Set A := Sum.inl ⁻¹' r
  let BR : Set B := Sum.inr ⁻¹' r
  let PA := { a : AR × AR // a.1.val ≠ a.2.val }
  have hrsize : #r < ν := (mk_le_mk_of_subset hk).trans_lt (ticket_card_lt hν (f k).val)
  have ha : #AR < ν := (mk_preimage_of_injective _ _ Sum.inl_injective).trans_lt hrsize
  have hb : #BR < ν := (mk_preimage_of_injective _ _ Sum.inr_injective).trans_lt hrsize
  have hp : #PA < ν := (mk_subtype_le _).trans_lt (by
    rw [mk_prod, Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le ha ha)
  let Trace := {S : Set B // S ⊆ BR ∧ #S < ν}
  let Lock (a : PA) := {S : Set B // S ⊆ F a.val.1 ∩ F a.val.2 ∧ #S < ν}
  have ht : #Trace ≤ ν := DeltaCount.small_subsets_in_card_le BR hν.aleph0_le le_rfl hb.le hpow
  have hl (a : PA) : #(Lock a) ≤ ν :=
    DeltaCount.small_subsets_in_card_le _ hν.aleph0_le le_rfl (hF _ _ a.property) hpow
  let code (i : T) : (AR → Trace) × ((a : PA) → Lock a) :=
    (fun a => ⟨(f i).val.value a ∩ BR, inter_subset_right,
      (mk_le_mk_of_subset inter_subset_left).trans_lt ((f i).val.value_small a)⟩,
    fun a => ⟨(f i).val.value a.val.1 ∩ (f i).val.value a.val.2,
      inter_subset_inter ((f i).property a.val.1) ((f i).property a.val.2),
      (mk_le_mk_of_subset inter_subset_left).trans_lt ((f i).val.value_small a.val.1)⟩)
  have hcode : #((AR → Trace) × ((a : PA) → Lock a)) ≤ ν := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (DeltaCount.dependent_codes_card_le ha hpow _ (fun _ => ht))
      (DeltaCount.dependent_codes_card_le hp hpow _ hl)).trans
      (le_of_eq (mul_eq_left hν.aleph0_le le_rfl (ne_of_gt (aleph0_pos.trans_le hν.aleph0_le))))
  obtain ⟨i, j, hij, hEq⟩ := DeltaCount.collision_of_card_lt T hT code hcode
  have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hpair := hroot i i.property j j.property hij'
  have hAR (a : A) (h : a ∈ (f i).val.dom ∩ (f j).val.dom) : a ∈ AR := by
    change Sum.inl a ∈ r
    rw [← hpair]
    exact ⟨inl_mem_ticket.2 h.1, inl_mem_ticket.2 h.2⟩
  have hBR (x : B) (h : x ∈ payload (f i).val ∩ payload (f j).val) : x ∈ BR := by
    change Sum.inr x ∈ r
    rw [← hpair]
    exact ⟨inr_mem_ticket.2 h.1, inr_mem_ticket.2 h.2⟩
  refine ⟨i, i.property, j, j.property, hij', thinning_compatible hν.aleph0_le ?_ ?_⟩
  · intro a ha x hx
    have h := congrArg (fun z => (z.1 ⟨a, hAR a ha⟩).val) hEq
    change (f i).val.value a ∩ BR = (f j).val.value a ∩ BR at h
    constructor
    · intro hxa
      have h' : x ∈ (f i).val.value a ∩ BR := ⟨hxa, hBR x hx⟩
      rw [h] at h'
      exact h'.1
    · intro hxa
      have h' : x ∈ (f j).val.value a ∩ BR := ⟨hxa, hBR x hx⟩
      rw [← h] at h'
      exact h'.1
  · intro a ha b hb hab
    let ix : PA := ⟨(⟨a, hAR a ha⟩, ⟨b, hAR b hb⟩), hab⟩
    exact congrArg (fun z => (z.2 ix).val) hEq

end LockedRows


namespace LockedRows
open Cardinal Order Set

variable {A B : Type u}

/-- Universe-small tiers: the actual active entries are a small subset of
tier × row, even though the row labels themselves may be arbitrarily many. -/
def taggedDom {K : Type u} [Preorder K] {μ : K → Cardinal.{u}}
    (p : Coherent (A := A) (B := B) μ) : Set (K × A) :=
  {z | z.2 ∈ (p.val z.1).dom}

theorem taggedDom_card_lt {K : Type u} [Preorder K] {μ : K → Cardinal.{u}}
    {c : Cardinal.{u}} (hc : Cardinal.IsRegular c) (hK : #K < c) (hμ : ∀ k, μ k ≤ c)
    (p : Coherent (A := A) (B := B) μ) : #(taggedDom p) < c := by
  have he : taggedDom p = ⋃ k : K, (Prod.mk k) '' (p.val k).dom := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.2 ⟨z.1, z.2, hz, Prod.eta _⟩
    · intro hz
      obtain ⟨k, a, ha, h⟩ := mem_iUnion.1 hz
      subst z
      exact ha
  rw [he]
  exact (card_iUnion_lt_iff_forall_of_isRegular hc hK).2 (fun k =>
    mk_image_le.trans_lt (((p.val k).dom_small).trans_le (hμ k)))

/-- The two raw payload unions preserve tier coherence, before testing locks. -/
def joinCoherent {K : Type u} [Preorder K] {μ : K → Cardinal.{u}}
    (hμ : ∀ k, ℵ₀ ≤ μ k) (p q : Coherent (A := A) (B := B) μ) :
    Coherent (A := A) (B := B) μ :=
  ⟨fun k => joinRaw (hμ k) (p.val k) (q.val k), fun _ _ h =>
    ⟨union_subset_union (p.property h).1 (q.property h).1,
      fun a => union_subset_union ((p.property h).2 a) ((q.property h).2 a)⟩⟩

theorem coherent_compatible_of_equal_common {K : Type u} [Preorder K]
    {μ : K → Cardinal.{u}} (hμ : ∀ k, ℵ₀ ≤ μ k)
    {p q : Coherent (A := A) (B := B) μ}
    (h : ∀ z ∈ taggedDom p ∩ taggedDom q,
      (p.val z.1).value z.2 = (q.val z.1).value z.2) :
    ∃ r : Coherent (A := A) (B := B) μ, ∀ k, r.val k ≤ p.val k ∧ r.val k ≤ q.val k := by
  refine ⟨joinCoherent hμ p q, fun k => joinRaw_le_both (hμ k) ?_ ?_⟩
  · intro a ha x _
    rw [h (k, a) ha]
  · intro a ha b hb _
    rw [h (k, a) ha, h (k, b) hb]

/-- Positive-cut threshold: the coherent preparation is c⁺-cc if
the tier family has size <c, each tier bound is at most c, the payload
label space has size at most c, and c^{<c}=c.
This conclusion concerns only compatibility in the actual raw partial order. -/
theorem coherent_chain_condition {K : Type u} [Preorder K]
    {μ : K → Cardinal.{u}} {c : Cardinal.{u}} (hc : Cardinal.IsRegular c)
    (hp : c ^< c ≤ c) (hB : #B ≤ c) (hK : #K < c) (hbound : ∀ k, μ k ≤ c)
    (hinf : ∀ k, ℵ₀ ≤ μ k)
    (f : DeltaCount.Stage (succ c) → Coherent (A := A) (B := B) μ) :
    ∃ i j, i ≠ j ∧ ∃ r : Coherent (A := A) (B := B) μ,
      ∀ k, r.val k ≤ (f i).val k ∧ r.val k ≤ (f j).val k := by
  classical
  obtain ⟨T, hT, V, hV⟩ := DeltaCount.delta_general hc hp (fun i => taggedDom (f i))
    (fun i => taggedDom_card_lt hc hK hbound (f i))
  have hTc : c < #T := (lt_succ c).trans_eq hT.symm
  have hVsmall : #V < c := by
    have hnon : Nontrivial (↥T) := Cardinal.one_lt_iff_nontrivial.1
      ((one_lt_aleph0.trans_le hc.aleph0_le).trans hTc)
    obtain ⟨i, j, hij⟩ := exists_pair_ne (↥T)
    have hsub := DeltaCount.root_subset hV i.property j.property (fun h => hij (Subtype.ext h))
    exact (mk_le_mk_of_subset hsub).trans_lt (taggedDom_card_lt hc hK hbound (f i))
  let Code := { X : Set B // #X < c }
  let code (i : T) : V → Code :=
    fun z => ⟨((f i).val z.val.1).value z.val.2,
      (((f i).val z.val.1).value_small z.val.2).trans_le (hbound z.val.1)⟩
  have hCd : #(V → Code) ≤ c := DeltaCount.dependent_codes_card_le hVsmall hp _
    (fun _ => DeltaCount.small_subsets_card_le hc.aleph0_le le_rfl hB hp)
  obtain ⟨i, j, hn, he⟩ := DeltaCount.collision_of_card_lt T hTc code hCd
  have hn' : i.val ≠ j.val := fun h => hn (Subtype.ext h)
  refine ⟨i, j, hn', coherent_compatible_of_equal_common hinf ?_⟩
  intro z hz
  have hzV : z ∈ V := hV i i.property j j.property hn' ▸ hz
  exact congrArg (fun a => (a ⟨z, hzV⟩).val) he

/-- The c⁺-cc lower thinning, from the literal pointwise pair intersection
bound from the top-tier family. -/
theorem thinning_chain_condition (hc : Cardinal.IsRegular ν) (hpow : ν ^< ν ≤ ν)
    {F : A → Set B}
    (hF : ∀ a b, a ≠ b → #(↑(F a ∩ F b) : Type u) ≤ ν)
    (f : DeltaCount.Stage (succ ν) → Thinning F ν) :
    ∃ i j, i ≠ j ∧ ∃ p : Thinning F ν, p.val ≤ (f i).val ∧ p.val ≤ (f j).val := by
  obtain ⟨T, hT, r, hr⟩ := DeltaCount.delta_general hc hpow (fun i => ticket (f i).val)
    (fun i => ticket_card_lt hc (f i).val)
  obtain ⟨i, _, j, _, hij, p, hp⟩ := thinning_compatible_of_delta hc hpow hF f T
    ((lt_succ ν).trans_eq hT.symm) r hr
  exact ⟨i, j, hij, p, hp⟩

/-- The exact higher preparation chain-condition parameter in 17.7.2
under GCH at ν. No extra arithmetic at ν⁺ is assumed. -/
theorem coherent_successor_chain_condition {K : Type u} [Preorder K]
    {μ : K → Cardinal.{u}} (hν : ℵ₀ ≤ ν) (gch : (2 : Cardinal) ^ ν = succ ν)
    (hB : #B ≤ succ ν) (hK : #K < succ ν) (hbound : ∀ k, μ k ≤ succ ν)
    (hinf : ∀ k, ℵ₀ ≤ μ k)
    (f : DeltaCount.Stage (succ (succ ν)) → Coherent (A := A) (B := B) μ) :
    ∃ i j, i ≠ j ∧ ∃ r : Coherent (A := A) (B := B) μ,
      ∀ k, r.val k ≤ (f i).val k ∧ r.val k ≤ (f j).val k :=
  coherent_chain_condition (isRegular_succ hν) (DeltaCount.successor_small_power hν gch)
    hB hK hbound hinf f

end LockedRows


namespace DeltaCount
open Cardinal Order Set
/-- Cardinal chain condition formulated without requiring a particular
choice of Boolean completion or any generic filters. -/
def ChainCondition {P : Type u} (c : Cardinal.{u}) (Compat : P → P → Prop) : Prop :=
  ∀ S : Set P, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Compat i j) → #S < c

theorem cc_of_stage {P : Type u} {c : Cardinal.{u}} {C : P → P → Prop}
    (h : ∀ f : Stage c → P, ∃ i j, i ≠ j ∧ C (f i) (f j)) :
    ChainCondition c C := by
  classical
  intro S hS
  by_contra! hn
  have hbound : #(Stage c) ≤ #S := (mk_ord_toType c).trans_le hn
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hbound
  obtain ⟨i, j, hij, he⟩ := h (fun i => (e i).val)
  exact hS _ (e i).property _ (e j).property
    (fun hV => hij (e.injective (Subtype.ext hV))) he

end DeltaCount

namespace LockedRows
open Cardinal Order Set
variable {A B : Type u} {ν : Cardinal.{u}}

/-- Projection of the checked coherent family to one literal row tier. -/
theorem top_row_chain_condition (hν : ℵ₀ ≤ ν) (hG : (2 : Cardinal) ^ ν = succ ν)
    (hB : #B ≤ succ ν) :
    DeltaCount.ChainCondition (succ (succ ν))
      (fun p q : Row A B (succ ν) => ∃ r, r ≤ p ∧ r ≤ q) := by
  refine DeltaCount.cc_of_stage ?_
  intro f
  let K : Type u := PUnit
  let μ (_ : K) := succ ν
  let g (i : DeltaCount.Stage (succ (succ ν))) : Coherent (A := A) (B := B) μ :=
    ⟨fun _ => f i, fun j k h => (h.ne (Subsingleton.elim j k)).elim⟩
  have hK : #K < succ ν := by
    change #PUnit < succ ν
    rw [mk_punit]
    exact (one_lt_aleph0.trans_le hν).trans (lt_succ _)
  obtain ⟨i, j, hij, r, hr⟩ := coherent_successor_chain_condition hν hG hB hK
    (fun _ => le_rfl) (fun _ => hν.trans (lt_succ _).le) g
  exact ⟨i, j, hij, r.val PUnit.unit, hr PUnit.unit⟩

noncomputable def twoThreshold (ν : Cardinal.{u}) : Bool → Cardinal.{u}
  | false => ν
  | true => succ ν

/- Bool belongs to universe zero. ULift places the two actual tiers at the
same cardinal universe used for raw set labels. -/
abbrev TwoIndex := ULift.{u} Bool

theorem twoTier_chain_condition (hν : ℵ₀ ≤ ν) (hG : (2 : Cardinal) ^ ν = succ ν)
    (hB : #B ≤ succ ν) :
    DeltaCount.ChainCondition (succ (succ ν)) (fun p q : TwoTier A B ν (succ ν) =>
      ∃ r : TwoTier A B ν (succ ν), (r.val.1 ≤ p.val.1 ∧ r.val.2 ≤ p.val.2) ∧
        (r.val.1 ≤ q.val.1 ∧ r.val.2 ≤ q.val.2)) := by
  refine DeltaCount.cc_of_stage ?_
  intro f
  let μ (a : TwoIndex) := twoThreshold ν a.down
  let vals (p : TwoTier A B ν (succ ν)) (a : Bool) : Row A B (twoThreshold ν a) :=
    match a with
    | false => p.val.1
    | true => p.val.2
  let g (i : DeltaCount.Stage (succ (succ ν))) : Coherent (A := A) (B := B) μ :=
    ⟨fun k => vals (f i) k.down, fun a b h => by
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      cases a <;> cases b
      · exact (lt_irrefl _ h).elim
      · exact (f i).property
      · have hf : ¬ true < false := by decide
        exact (hf h).elim
      · exact (lt_irrefl _ h).elim⟩
  have hK : #(TwoIndex : Type u) < succ ν := by
    change #(ULift.{u} Bool) < succ ν
    rw [mk_uLift, mk_bool]
    simpa only [lift_ofNat] using
      (ofNat_lt_aleph0 (n := 2)).trans (hν.trans_lt (lt_succ ν))
  have hbound : ∀ k, μ k ≤ succ ν := fun ⟨b⟩ => by
    cases b
    · exact (lt_succ _).le
    · exact le_rfl
  have hinf : ∀ k, ℵ₀ ≤ μ k := fun ⟨b⟩ => by
    cases b
    · exact hν
    · exact hν.trans (lt_succ _).le
  obtain ⟨i, j, hij, r, hr⟩ :=
    coherent_successor_chain_condition hν hG hB hK hbound hinf g
  let r' : TwoTier A B ν (succ ν) :=
    ⟨(r.val (ULift.up false), r.val (ULift.up true)), r.property (j := ULift.up false) (k := ULift.up true) (show false < true from by decide)⟩
  exact ⟨i, j, hij, r', ⟨(hr (ULift.up false)).1, (hr (ULift.up true)).1⟩,
    ⟨(hr (ULift.up false)).2, (hr (ULift.up true)).2⟩⟩

/-- The actual thinning of the top-union rows is ν⁺-cc if ν is
regular and its exact local GCH arithmetic holds in the universe in
which the thinning is calculated. No generic extension is manufactured. -/
theorem thinning_after_top_cc {I : Type u} (hν : Cardinal.IsRegular ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (f : I → Row A B (succ ν)) (hdir : DirectedBelow f)
    (hpair : ∀ a b : A, a ≠ b → ∃ i, a ∈ (f i).dom ∧ b ∈ (f i).dom) :
    DeltaCount.ChainCondition (succ ν)
      (fun p q : Thinning (fun a => ⋃ i, (f i).value a) ν =>
        ∃ r : Thinning (fun a => ⋃ i, (f i).value a) ν, r.val ≤ p.val ∧ r.val ≤ q.val) := by
  refine DeltaCount.cc_of_stage (thinning_chain_condition hν
    (DeltaCount.regular_small_power_of_local_gch hν hGCH).le ?_)
  exact fun a b hne => le_of_lt_succ (union_inter_small_of_occupied hdir hpair hne)

end LockedRows


namespace DeltaCount
open Cardinal Order Set

theorem stage_of_cc {P : Type u} {c : Cardinal.{u}} {C : P → P → Prop}
    (h : ChainCondition c C) (hrefl : ∀ p, C p p) (f : Stage c → P) :
    ∃ i j, i ≠ j ∧ C (f i) (f j) := by
  classical
  by_contra! hnc
  have hf : Function.Injective f := by
    intro i j e
    by_contra! hn
    exact hnc i j hn (e ▸ hrefl (f i))
  have hS : #(Set.range f) < c := h _ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hnc i j (fun e => hij (congrArg f e)))
  rw [mk_range_eq _ hf, show #(Stage c) = c from mk_ord_toType _] at hS
  exact lt_irrefl _ hS

theorem full_size_fiber {I T : Type u} {c : Cardinal.{u}} (hc : Cardinal.IsRegular c)
    (hI : c ≤ #I) (hT : #T < c) (f : I → T) :
    ∃ t : T, c ≤ #{ i // f i = t } := by
  classical
  by_contra! h
  let U (t : T) : Set I := {i | f i = t}
  have hU : (⋃ t, U t) = Set.univ := Set.eq_univ_of_forall fun i => mem_iUnion.2 ⟨f i, rfl⟩
  have hh := (card_iUnion_lt_iff_forall_of_isRegular (t := U) hc hT).2 h
  rw [hU, mk_univ] at hh
  exact hh.not_ge hI

/-- A product with a genuinely smaller factor has the chain condition.
This is a one-universe proof, not an assumption that chain conditions
are preserved under arbitrary forcing extensions. -/
theorem small_factor_product_cc {P Q : Type u} [Preorder P] [Preorder Q] {c : Cardinal.{u}}
    (hc : Cardinal.IsRegular c) (hP : #P < c)
    (hQ : ChainCondition c (fun p q : Q => ∃ r, r ≤ p ∧ r ≤ q)) :
    ChainCondition c (fun p q : P × Q => ∃ r, r ≤ p ∧ r ≤ q) := by
  classical
  refine cc_of_stage ?_
  intro f
  obtain ⟨p, hp⟩ := full_size_fiber hc (mk_ord_toType c).symm.le hP (fun i => (f i).1)
  have h : #(Stage c) ≤ #{ i : Stage c // (f i).1 = p } := (mk_ord_toType c).trans_le hp
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h
  obtain ⟨i, j, hij, q, hqi, hqj⟩ := stage_of_cc hQ (fun x => ⟨x, le_rfl, le_rfl⟩)
    (fun i => (f (e i).val).2)
  refine ⟨(e i).val, (e j).val, fun h => hij (e.injective (Subtype.ext h)), (p, q), ?_, ?_⟩
  · exact ⟨(e i).property.symm.le, hqi⟩
  · exact ⟨(e j).property.symm.le, hqj⟩

end DeltaCount


namespace DeltaCount
open Cardinal Order Set

/-- The included head is the literal product of its strict head with
its last coordinate, expressed on the dependent raw condition type. -/
noncomputable def joinClosedHead {I : Type u} [LinearOrder I] {Q : I → Type u} (i : I)
    (p : (j : Set.Iio i) → Q j) (q : Q i) (j : Set.Iic i) : Q j := by
  classical
  exact if hj : j.val < i then p ⟨j, hj⟩
    else (eq_of_le_of_not_lt j.property hj).symm ▸ q

theorem joinClosedHead_earlier {I : Type u} [LinearOrder I] {Q : I → Type u}
    {i : I} (p : (j : Set.Iio i) → Q j) (q : Q i) (j : Set.Iio i) :
    joinClosedHead i p q ⟨j, Set.mem_Iic.2 (Set.mem_Iio.1 j.property).le⟩ = p j := by
  classical
  have hj : j.val < i := j.property
  simp only [joinClosedHead, dite_eq_left hj]

theorem joinClosedHead_here {I : Type u} [LinearOrder I] {Q : I → Type u}
    {i : I} (p : (j : Set.Iio i) → Q j) (q : Q i) :
    joinClosedHead i p q ⟨i, Set.mem_Iic.2 le_rfl⟩ = q := by
  classical
  simp only [joinClosedHead, dite_eq_right (lt_irrefl i)]

/-- Original `P_{≤i}` chain-condition arithmetic: once the isolated
block has η_i-cc, the literal full head has that same chain condition.
There is no inference from cardinal size η_i alone. -/
theorem actual_sparse_inclusive_head_cc {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (S : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)]
    (hsize : ∀ i, #(Q i) = succ (succ (S.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : SparseSpectrum.Index κ)
    (hq : ChainCondition (succ (succ (S.ν i)))
      (fun p q : Q i => ∃ r, r ≤ p ∧ r ≤ q)) :
    ChainCondition (succ (succ (S.ν i))) (fun p q : ((j : Set.Iic i) → Q j) =>
      ∃ r, r ≤ p ∧ r ≤ q) := by
  classical
  have hν := (S.regular i).aleph0_le
  have hη : Cardinal.IsRegular (succ (succ (S.ν i))) := isRegular_succ (hν.trans (lt_succ _).le)
  have hhead := (S.product_bounds hκ Q hsize gch).1 i
  have hproduct := small_factor_product_cc hη (P := (j : Set.Iio i) → Q j)
    (hhead.trans ((lt_succ _).trans (lt_succ _))) hq
  refine cc_of_stage ?_
  intro f
  let code (x : Stage (succ (succ (S.ν i)))) : ((j : Set.Iio i) → Q j) × Q i :=
    (fun j => f x ⟨j, Set.mem_Iic.2 (Set.mem_Iio.1 j.property).le⟩, f x ⟨i, Set.mem_Iic.2 le_rfl⟩)
  obtain ⟨x, y, hxy, ⟨p, q⟩, hp, hq⟩ :=
    stage_of_cc hproduct (fun x => ⟨x, le_rfl, le_rfl⟩) code
  refine ⟨x, y, hxy, joinClosedHead i p q, ?_, ?_⟩
  · intro j
    obtain ⟨j, hj⟩ := j
    rcases (Set.mem_Iic.1 hj).eq_or_lt with rfl | hj'
    · exact (joinClosedHead_here p q).trans_le hp.2
    · exact (joinClosedHead_earlier p q ⟨j, hj'⟩).trans_le (hp.1 ⟨j, hj'⟩)
  · intro j
    obtain ⟨j, hj⟩ := j
    rcases (Set.mem_Iic.1 hj).eq_or_lt with rfl | hj'
    · exact (joinClosedHead_here p q).trans_le hq.2
    · exact (joinClosedHead_earlier p q ⟨j, hj'⟩).trans_le (hq.1 ⟨j, hj'⟩)

end DeltaCount


namespace SparseNames
open Cardinal Order Set

def DenseBelow {P : Type u} [Preorder P] (S : P → Prop) : Prop :=
  ∀ p, ∃ q ≤ p, S q

end SparseNames
namespace SparseNames
open Cardinal Order Set

def Compatible {P : Type u} [Preorder P] (p q : P) : Prop :=
  ∃ r, r ≤ p ∧ r ≤ q

theorem compatible_comm {P : Type u} [Preorder P] {p q : P} :
    Compatible p q ↔ Compatible q p :=
  ⟨fun ⟨r, hp, hq⟩ => ⟨r, hq, hp⟩, fun ⟨r, hq, hp⟩ => ⟨r, hp, hq⟩⟩

/-- Actual maximal deciding antichain. The union of a chain of incompatible
deciding subsets is still an incompatible subset of the deciding set. -/
theorem exists_deciding_antichain {P : Type u} [Preorder P]
    (S : P → Prop) (hS : DenseBelow S) :
    ∃ A : Set P, (∀ p ∈ A, S p) ∧
      A.Pairwise (fun p q => ¬ Compatible p q) ∧
      ∀ p, ∃ q ∈ A, Compatible p q := by
  classical
  let F : Set (Set P) := {T : Set P | (∀ p ∈ T, S p) ∧ T.Pairwise (fun p q => ¬Compatible p q)}
  obtain ⟨A, hA⟩ := zorn_subset F (by
    intro C hc hchain
    refine ⟨⋃₀ C, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨T, hTC, hpt⟩ := mem_sUnion.1 hp
      exact (hc hTC).1 p hpt
    · intro p hp q hq hpq
      obtain ⟨T, hTC, hpt⟩ := mem_sUnion.1 hp
      obtain ⟨U, hUC, hqu⟩ := mem_sUnion.1 hq
      obtain h | h := hchain.total hTC hUC
      · exact (hc hUC).2 (h hpt) hqu hpq
      · exact (hc hTC).2 hpt (h hqu) hpq)
  have hA' := (maximal_iff.1 hA)
  refine ⟨A, hA'.1.1, hA'.1.2, ?_⟩
  intro p
  by_contra! hp
  obtain ⟨q, hqp, hq⟩ := hS p
  have hn : ∀ r ∈ A, ¬ Compatible q r := by
    intro r hr hqr
    obtain ⟨s, hsq, hsr⟩ := hqr
    exact hp r hr ⟨s, hsq.trans hqp, hsr⟩
  have hqA : q ∉ A := fun h => hn q h ⟨q, le_rfl, le_rfl⟩
  have hnew : insert q A ∈ F := by
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases mem_insert_iff.1 hr with rfl | hr
      · exact hq
      · exact hA'.1.1 r hr
    · intro a ha b hb hab
      rcases mem_insert_iff.1 ha with rfl | haa <;> rcases mem_insert_iff.1 hb with rfl | hbb
      · exact (hab rfl).elim
      · exact hn b hbb
      · exact fun h => hn a haa (compatible_comm.1 h)
      · exact hA'.1.2 haa hbb hab
  have eq := hA'.2 hnew (fun a ha => mem_insert_of_mem _ ha)
  exact hqA (eq.symm ▸ mem_insert _ _)

end SparseNames
namespace EastonGround
open Cardinal Order Set
def regularize {P : Type u} [Preorder P] (U : P → Prop) (p : P) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, U s

theorem regularize_down {P : Type u} [Preorder P] {U : P → Prop}
    {p q : P} (hqp : q ≤ p) (hp : regularize U p) : regularize U q :=
  fun r hr => hp r (hr.trans hqp)


end EastonGround



set_option warningAsError true




set_option warningAsError true


namespace LockedRows
open Set Cardinal Order Ordinal
variable {A P L : Type u} [Preorder P] [LinearOrder L]

/-- Ground Boolean contents of a club name. The final field uses the
regular-open countable/uncountable joins of positive hits below a limit,
rather than supposing one condition names a common ground cofinal subset. -/
structure NamedClub (P L : Type u) [Preorder P] [LinearOrder L] where
  pos : L → P → Prop
  regular : ∀ z p, EastonGround.regularize (pos z) p ↔ pos z p
  unbounded : ∀ a p, ∃ q ≤ p, ∃ z > a, pos z q
  limit : ∀ p z, IsSuccLimit z →
    (∀ a < z, EastonGround.regularize (fun q => ∃ b, a < b ∧ b < z ∧ pos b q) p) → pos z p

theorem NamedClub.down (C : NamedClub P L) (z : L) {p q : P} (h : q ≤ p) :
    C.pos z p → C.pos z q :=
  fun g => (C.regular z q).1 (EastonGround.regularize_down h ((C.regular z p).2 g))

/-- The exact ground-club lemma at the printed Λ-cc cut. Its club is
common to ALL conditions, obtained from actual predense antichains. -/
theorem namedClub_groundSubclub {m : Cardinal.{u}} (hm : m.IsRegular) (hω : ℵ₀ < m)
    (cc : DeltaCount.ChainCondition m (@SparseNames.Compatible P _))
    (C : NamedClub P (DeltaCount.Stage m)) :
    ∃ D : Set (DeltaCount.Stage m), IsClub D ∧
      ∀ z ∈ D, ∀ p, C.pos z p := by
  classical
  let V := DeltaCount.Stage m
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hm
  have hc : Order.cof V = m := DeltaCount.stage_cof hm
  have hne : Order.cof V ≠ ℵ₀ := by rw [hc]; exact hω.ne'
  let z₀ : V := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2 (aleph0_pos.trans hω)⟩
  let : Nonempty V := ⟨z₀⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hc]; exact one_lt_aleph0.trans hω))
  have hf (a : V) := SparseNames.exists_deciding_antichain
    (fun p : P => ∃ b > a, C.pos b p) (C.unbounded a)
  choose F hF hpair hhit using hf
  have hchoose (a : V) (p : F a) := hF a p.val p.property
  choose f hflt hfp using hchoose
  have hsmall (a : V) : #(range (f a)) < m :=
    Cardinal.mk_range_le.trans_lt (cc _ (hpair a))
  have hb (a : V) : ∃ b : V, a < b ∧ ∀ z ∈ range (f a), z ≤ b := by
    have bdd : BddAbove (range (f a)) := BddAbove.of_not_isCofinal
      (fun g => ((hsmall a).trans_eq hc.symm).not_ge (cof_le g))
    obtain ⟨b,hb⟩ := bdd
    obtain ⟨d,hd⟩ := exists_gt (max a b)
    exact ⟨d,(le_max_left _ _).trans_lt hd,
      fun z hz => (hb hz).trans ((le_max_right _ _).trans hd.le)⟩
  choose b hb using hb
  let D : Set V := Ioi z₀ ∩ {z | ∀ i < z, z ∈ Ioi (b i)}
  have hD : IsClub D := (DeltaCount.club_Ioi z₀).inter hne
    (IsClub.diag hne (fun i => DeltaCount.club_Ioi (b i)))
  refine ⟨D,hD,?_⟩
  intro z hz p
  apply C.limit p z
  · exact ⟨not_isMin_iff.2 ⟨z₀,hz.1⟩,fun a ha =>
      (hz.2 a ha.lt).not_ge (ha.ge_of_gt (hb a).1)⟩
  · intro a ha q hq
    obtain ⟨q',hq',r,hr,hr'⟩ := hhit a q
    let u : F a := ⟨q',hq'⟩
    exact ⟨r,hr,f a u,hflt a u,
      ((hb a).2 _ (mem_range_self u)).trans_lt (hz.2 a ha),
      C.down _ hr' (hfp a u)⟩

variable {V : Type u} {ν : Cardinal.{u}}

noncomputable def plantFresh (hν : ℵ₀ ≤ ν) (p : Row A V ν) (a : A) (z : V) :
    Row A V ν := by
  classical
  let v := Function.update p.value a (insert z (p.value a))
  refine ⟨insert a p.dom,v,insert_card_lt hν p.dom_small a,?_,?_⟩
  · intro b
    dsimp only [v]
    by_cases h : b = a
    · subst b
      rw [Function.update_self]
      exact insert_card_lt hν (p.value_small a) z
    · rw [Function.update_of_ne h]
      exact p.value_small b
  · intro b hb
    dsimp only [v]
    rw [mem_insert_iff,not_or] at hb
    rw [Function.update_of_ne hb.1,p.off_dom _ hb.2]

theorem plantFresh_here (hν : ℵ₀ ≤ ν) (p : Row A V ν) (a : A) (z : V) :
    (plantFresh hν p a z).value a = insert z (p.value a) := by
  classical
  unfold plantFresh
  apply Function.update_self

theorem plantFresh_there (hν : ℵ₀ ≤ ν) (p : Row A V ν) (a : A) (z : V) {b : A}
    (hb : b ≠ a) : (plantFresh hν p a z).value b = p.value b := by
  classical
  unfold plantFresh
  exact Function.update_of_ne hb _ _

theorem plantFresh_le (hν : ℵ₀ ≤ ν) (p : Row A V ν) {a : A} {z : V}
    (hz : z ∉ payload p) : plantFresh hν p a z ≤ p := by
  classical
  have hn (b : A) : z ∉ p.value b := fun h => hz (mem_iUnion.2 ⟨b,h⟩)
  refine ⟨subset_insert _ _,?_,?_⟩
  · intro b
    by_cases h : b = a
    · subst b
      rw [plantFresh_here]
      exact subset_insert _ _
    · rw [plantFresh_there _ _ _ _ h]
  · intro i _ j _ hij
    by_cases hi : i = a
    · subst i
      rw [plantFresh_here,plantFresh_there _ _ _ _ hij.symm]
      ext u
      constructor
      · rintro ⟨hu,hj⟩
        rcases mem_insert_iff.1 hu with rfl | hu
        · exact (hn _ hj).elim
        · exact ⟨hu,hj⟩
      · rintro ⟨hu,hj⟩
        exact ⟨mem_insert_of_mem _ hu,hj⟩
    · rw [plantFresh_there _ _ _ _ hi]
      by_cases hj : j = a
      · subst j
        rw [plantFresh_here]
        ext u
        constructor
        · rintro ⟨hi',hu⟩
          rcases mem_insert_iff.1 hu with rfl | hu
          · exact (hn _ hi').elim
          · exact ⟨hi',hu⟩
        · rintro ⟨hi',hu⟩
          exact ⟨hi',mem_insert_of_mem _ hu⟩
      · rw [plantFresh_there _ _ _ _ hj]

theorem fresh_beyond_payload (hν : ν.IsRegular) (p : Row A (DeltaCount.Stage (succ ν)) ν) :
    ∃ b : DeltaCount.Stage (succ ν), ∀ x ∈ payload p, x ≤ b := by
  let V := DeltaCount.Stage (succ ν)
  let hm := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hm
  have hc : Order.cof V = succ ν := DeltaCount.stage_cof hm
  have hs := (LockedRows.payload_card_lt hν p).trans (lt_succ ν)
  exact BddAbove.of_not_isCofinal (fun h => (hs.trans_eq hc.symm).not_ge (cof_le h))

instance thinningPartialOrder {F : A → Set V} : PartialOrder (Thinning F ν) :=
  inferInstanceAs (PartialOrder {p : Row A V ν // ∀ a, p.value a ⊆ F a})

/-- Lower thinning preserves trimmed stationarity in the precise
forcing sense: every condition can plant one witness for each club name. -/
theorem thinning_named_stationarity (hν : ν.IsRegular) (hp : ν ^< ν ≤ ν)
    (F : A → Set (DeltaCount.Stage (succ ν)))
    (hF : ∀ a b, a ≠ b → #(↑(F a ∩ F b) : Type u) ≤ ν) (a : A)
    (S : Set (DeltaCount.Stage (succ ν))) (hS : IsStationary (F a ∩ S))
    (C : NamedClub (Thinning F ν) (DeltaCount.Stage (succ ν))) :
    SparseNames.DenseBelow (fun q : Thinning F ν =>
      ∃ z ∈ S, z ∈ q.val.value a ∧ C.pos z q) := by
  classical
  let V := DeltaCount.Stage (succ ν)
  let hm := isRegular_succ hν.aleph0_le
  have hω := hν.aleph0_le.trans_lt (lt_succ ν)
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hm
  have hc : Order.cof V = succ ν := DeltaCount.stage_cof hm
  let : Nonempty V := ⟨Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2 (aleph0_pos.trans hω)⟩⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hc]; exact one_lt_aleph0.trans hω))
  obtain ⟨D,hD,hforce⟩ := namedClub_groundSubclub hm hω (DeltaCount.cc_of_stage (thinning_chain_condition hν hp hF)) C
  intro p
  obtain ⟨b,hb⟩ := fresh_beyond_payload hν p.val
  obtain ⟨z,⟨hzF,hzS⟩,hzD,hzb⟩ := hS (hD.inter (by rw [hc]; exact hω.ne') (DeltaCount.club_Ioi b))
  let r := plantFresh hν.aleph0_le p.val a z
  have hr : ∀ i, r.value i ⊆ F i := by
    intro i
    change (plantFresh hν.aleph0_le _ _ _).value i ⊆ F i
    by_cases h : i = a
    · subst i
      rw [plantFresh_here]
      exact insert_subset hzF (p.property a)
    · rw [plantFresh_there _ _ _ _ h]
      exact p.property i
  let q : Thinning F ν := ⟨r,hr⟩
  refine ⟨q,plantFresh_le hν.aleph0_le p.val (fun hz => hzb.not_ge (hb z hz)),z,hzS,?_,hforce z hzD q⟩
  change (z ∈ (plantFresh hν.aleph0_le p.val a z).value a)
  rw [plantFresh_here]
  exact mem_insert _ _

end LockedRows






set_option warningAsError true


namespace LockedRows
open Set Cardinal Order
variable {A B I : Type u} {ν : Cardinal.{u}}

noncomputable def retainRows (K : Set A) (p : Row A B ν) : Row A B ν := by
  classical
  refine ⟨p.dom ∩ K,fun a => if a ∈ K then p.value a else ∅,
    (mk_le_mk_of_subset inter_subset_left).trans_lt p.dom_small,?_,?_⟩
  · intro a
    by_cases ha : a ∈ K
    · simpa only [ite_eq_left ha] using p.value_small a
    · simpa only [ite_eq_right ha] using
        ((mk_le_mk_of_subset (empty_subset (p.value a))).trans_lt (p.value_small a))
  · intro a ha
    by_cases hk : a ∈ K
    · rw [ite_eq_left hk]
      exact p.off_dom a (fun h => ha ⟨h,hk⟩)
    · exact ite_eq_right hk

theorem retained_here (K : Set A) (p : Row A B ν) {a : A} (ha : a ∈ K) :
    (retainRows K p).value a = p.value a := by
  unfold retainRows
  exact ite_eq_left ha

theorem retained_there (K : Set A) (p : Row A B ν) {a : A} (ha : a ∉ K) :
    (retainRows K p).value a = ∅ := by
  unfold retainRows
  exact ite_eq_right ha

theorem retain_le (K : Set A) {p q : Row A B ν} (h : q ≤ p) :
    retainRows K q ≤ retainRows K p := by
  refine ⟨inter_subset_inter h.1 fun _ h => h,?_,?_⟩
  · intro a
    by_cases ha : a ∈ K
    · rw [retained_here _ _ ha,retained_here _ _ ha]
      exact h.2.1 a
    · rw [retained_there _ _ ha,retained_there _ _ ha]
  · intro a ha b hb hab
    rw [retained_here _ _ ha.2,retained_here _ _ hb.2,
      retained_here _ _ ha.2,retained_here _ _ hb.2]
    exact lock h ha.1 hb.1 hab

abbrev Retained (F : A → Set B) (ν : Cardinal.{u}) (K : Set A) :=
  {p : Thinning F ν // p.val.dom ⊆ K}

noncomputable def restrictThinning {F : A → Set B} (K : Set A) (p : Thinning F ν) :
    Retained F ν K := by
  refine ⟨⟨retainRows K p.val,?_⟩,inter_subset_right⟩
  intro a
  by_cases h : a ∈ K
  · rw [retained_here _ _ h]
    exact p.property a
  · rw [retained_there _ _ h]
    exact empty_subset _

theorem restrictThinning_mono {F : A → Set B} (K : Set A) :
    Monotone (restrictThinning (F := F) (ν := ν) K) := fun _ _ h => retain_le K h

theorem restrictThinning_rt {F : A → Set B} {K : Set A} (p : Retained F ν K) :
    restrictThinning K p.val = p := by
  apply Subtype.ext
  apply Subtype.ext
  refine Row.ext (inter_eq_left.2 p.property) ?_
  funext a
  by_cases ha : a ∈ K
  · exact retained_here _ _ ha
  · exact (retained_there _ _ ha).trans (p.val.val.off_dom a (fun h => ha (p.property h))).symm

noncomputable def addClone (hν : ℵ₀ ≤ ν) (p : Row A B ν) (c : A) (U : Set B)
    (hU : #U < ν) : Row A B ν := by
  classical
  refine ⟨insert c p.dom,Function.update p.value c U,insert_card_lt hν p.dom_small c,?_,?_⟩
  · intro a
    by_cases ha : a = c
    · subst a
      rw [Function.update_self]
      exact hU
    · rw [Function.update_of_ne ha]
      exact p.value_small a
  · intro a ha
    rw [mem_insert_iff,not_or] at ha
    rw [Function.update_of_ne ha.1,p.off_dom a ha.2]

theorem clone_here (hν : ℵ₀ ≤ ν) (p : Row A B ν) (c : A) (U : Set B) (hU : #U < ν) :
    (addClone hν p c U hU).value c = U := by
  classical
  exact Function.update_self _ _ _

theorem clone_there (hν : ℵ₀ ≤ ν) (p : Row A B ν) {c a : A} (U : Set B)
    (hU : #U < ν) (ha : a ≠ c) :
    (addClone hν p c U hU).value a = p.value a := by
  classical
  exact Function.update_of_ne ha _ _

theorem clone_le (hν : ℵ₀ ≤ ν) (p : Row A B ν) {c : A} (U : Set B)
    (hU : #U < ν) (hc : c ∉ p.dom) : addClone hν p c U hU ≤ p := by
  refine ⟨subset_insert _ _,?_,?_⟩
  · intro a
    by_cases ha : a = c
    · subst a
      rw [p.off_dom c hc]
      exact empty_subset _
    · rw [clone_there _ _ _ _ ha]
  · intro a ha b hb _
    have hna : a ≠ c := fun e => hc (by simpa only [← e] using ha)
    have hnb : b ≠ c := fun e => hc (by simpa only [← e] using hb)
    rw [clone_there _ _ _ _ hna,clone_there _ _ _ _ hnb]

noncomputable def restoreRows (hν : ℵ₀ ≤ ν) (K : Set A) (p r : Row A B ν) : Row A B ν := by
  classical
  refine ⟨(p.dom \ K) ∪ r.dom,fun a => if a ∈ K then r.value a else p.value a,?_,?_,?_⟩
  · exact (mk_union_le _ _).trans_lt (add_lt_of_lt hν
      ((mk_le_mk_of_subset sdiff_subset).trans_lt p.dom_small) r.dom_small)
  · intro a
    by_cases h : a ∈ K
    · simpa only [ite_eq_left h] using r.value_small a
    · simpa only [ite_eq_right h] using p.value_small a
  · intro a ha
    by_cases haK : a ∈ K
    · rw [ite_eq_left haK]
      exact r.off_dom a (fun h => ha (Or.inr h))
    · rw [ite_eq_right haK]
      exact p.off_dom a (fun h => ha (Or.inl ⟨h,haK⟩))

theorem restored_here (hν : ℵ₀ ≤ ν) (K : Set A) (p r : Row A B ν) {a : A} (h : a ∈ K) :
    (restoreRows hν K p r).value a = r.value a := by
  unfold restoreRows
  exact ite_eq_left h

theorem restored_there (hν : ℵ₀ ≤ ν) (K : Set A) (p r : Row A B ν) {a : A} (h : a ∉ K) :
    (restoreRows hν K p r).value a = p.value a := by
  unfold restoreRows
  exact ite_eq_right h

theorem restored_restriction (hν : ℵ₀ ≤ ν) (K : Set A) (p r : Row A B ν)
    (hr : r.dom ⊆ K) : retainRows K (restoreRows hν K p r) = r := by
  refine Row.ext ?_ ?_
  · ext a
    change ((a ∈ p.dom ∧ a ∉ K) ∨ a ∈ r.dom) ∧ a ∈ K ↔ a ∈ r.dom
    exact ⟨fun h => h.1.elim (fun ha => (ha.2 h.2).elim) id,fun h => ⟨Or.inr h,hr h⟩⟩
  · funext a
    by_cases ha : a ∈ K
    · rw [retained_here _ _ ha,restored_here _ _ _ _ ha]
    · rw [retained_there _ _ ha,r.off_dom a (fun h => ha (hr h))]

/-- One retained clone protects the whole erased payload. Mixed old
intersections follow by intersecting the one locked clone overlap
with each original erased value; there is no disjoint-payload assumption. -/
theorem restored_le (hν : ℵ₀ ≤ ν) (K : Set A) (p r : Row A B ν)
    {c : A} (hc : c ∉ p.dom)
    (U : Set B) (hU : #U < ν) (hPayload : payload p ⊆ U)
    (hr : r ≤ addClone hν (retainRows K p) c U hU) :
    restoreRows hν K p r ≤ p := by
  let q := addClone hν (retainRows K p) c U hU
  have hcq : c ∈ q.dom := mem_insert _ _
  have hq a (ha : a ∈ p.dom) (haK : a ∈ K) : a ∈ q.dom :=
    mem_insert_of_mem _ ⟨ha,haK⟩
  have hqv a (ha : a ∈ p.dom) (haK : a ∈ K) : q.value a = p.value a :=
    (clone_there _ _ _ _ (show a ≠ c from fun e => hc (by simpa only [← e] using ha))).trans
      (retained_here _ _ haK)
  have hle : r ≤ q := hr
  have hUrc : U ⊆ r.value c := by
    rw [← clone_here hν (retainRows K p) c U hU]
    exact value_mono hle _
  have hMix {a b} (ha : a ∈ p.dom) (haK : a ∈ K) :
      r.value a ∩ p.value b = p.value a ∩ p.value b := by
    have hqac := lock hle (hq a ha haK) hcq (fun e => hc (e ▸ ha))
    rw [hqv a ha haK,clone_here hν (retainRows K p) c U hU] at hqac
    have hPb : p.value b ⊆ U := (subset_iUnion (fun j => p.value j) b).trans hPayload
    apply Subset.antisymm
    · intro x hx
      have hqr : x ∈ r.value a ∩ r.value c := ⟨hx.1,hUrc (hPb hx.2)⟩
      rw [hqac] at hqr
      exact ⟨hqr.1,hx.2⟩
    · intro x hx
      refine ⟨(value_mono hle a) ((hqv a ha haK).symm ▸ hx.1),hx.2⟩
  refine ⟨?_,?_,?_⟩
  · intro a ha
    by_cases haK : a ∈ K
    · exact Or.inr (dom_mono hle (hq a ha haK))
    · exact Or.inl ⟨ha,haK⟩
  · intro a x hx
    by_cases haK : a ∈ K
    · rw [restored_here _ _ _ _ haK]
      have ha := membership_implies_active hx
      exact (value_mono hle a) ((hqv a ha haK).symm ▸ hx)
    · rwa [restored_there _ _ _ _ haK]
  · intro a ha b hb hab
    by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
    · rw [restored_here _ _ _ _ haK,restored_here _ _ _ _ hbK]
      have h := lock hle (hq a ha haK) (hq b hb hbK) hab
      rwa [hqv a ha haK,hqv b hb hbK] at h
    · rw [restored_here _ _ _ _ haK,restored_there _ _ _ _ hbK]
      exact hMix ha haK
    · rw [restored_there _ _ _ _ haK,restored_here _ _ _ _ hbK,inter_comm (p.value a) (r.value b),inter_comm (p.value a) (p.value b)]
      exact hMix hb hbK
    · rw [restored_there _ _ _ _ haK,restored_there _ _ _ _ hbK]

def Reserve (F : A → Set B) (ν : Cardinal.{u}) (K : Set A) : Prop :=
  ∀ U : Set B, #U < ν → ν ≤ #({c ∈ K | U ⊆ F c} : Set A)

/-- The retained order is a complete suborder: find one common
reduction, not a different reduction after seeing a strengthening.
The family form includes the two opposite omitted-bit conditions. -/
theorem common_retained_reduction (hν : ν.IsRegular) {F : A → Set B} {K : Set A}
    (hK : Reserve F ν K) (hI : #I < ν) (p : I → Thinning F ν) (p₀ : Retained F ν K)
    (hSame : ∀ i, restrictThinning K (p i) = p₀) :
    ∃ q : Retained F ν K, q ≤ p₀ ∧
      ∀ r ≤ q, ∀ i, ∃ s : Thinning F ν, s ≤ p i ∧ restrictThinning K s = r := by
  classical
  let U := ⋃ i, payload (p i).val
  have hU : #U < ν :=
    (card_iUnion_lt_iff_forall_of_isRegular hν hI).2 (fun i => payload_card_lt hν (p i).val)
  obtain ⟨c,hcK,hcU,hc⟩ : ∃ c ∈ K, U ⊆ F c ∧ c ∉ p₀.val.val.dom := by
    by_contra! h
    have hs : {c ∈ K | U ⊆ F c} ⊆ p₀.val.val.dom := fun c hc => h c hc.1 hc.2
    exact (p₀.val.val.dom_small.not_ge) ((hK U hU).trans (mk_le_mk_of_subset hs))
  let q₀ := addClone hν.aleph0_le p₀.val.val c U hU
  have hqF : ∀ a, q₀.value a ⊆ F a := by
    intro a
    by_cases e : a = c
    · subst a
      exact (clone_here hν.aleph0_le p₀.val.val c U hU).symm ▸ hcU
    · exact (clone_there hν.aleph0_le p₀.val.val U hU e).symm ▸ p₀.val.property a
  let q : Retained F ν K := ⟨⟨q₀,hqF⟩,insert_subset hcK p₀.property⟩
  refine ⟨q,clone_le hν.aleph0_le p₀.val.val U hU hc,?_⟩
  intro r hr i
  have he : retainRows K (p i).val = p₀.val.val :=
    congrArg (fun s : Retained F ν K => s.val.val) (hSame i)
  have hci : c ∉ (p i).val.dom := fun hi =>
    hc (show c ∈ p₀.val.val.dom from he ▸ (show c ∈ (retainRows K (p i).val).dom from ⟨hi,hcK⟩))
  let s₀ := restoreRows hν.aleph0_le K (p i).val r.val.val
  have hsF a : s₀.value a ⊆ F a := by
    by_cases ha : a ∈ K
    · change (restoreRows hν.aleph0_le K _ _).value a ⊆ _
      rw [restored_here _ _ _ _ ha]
      exact r.val.property a
    · change (restoreRows hν.aleph0_le K _ _).value a ⊆ _
      rw [restored_there _ _ _ _ ha]
      exact (p i).property a
  let s : Thinning F ν := ⟨s₀,hsF⟩
  have hrl : r.val.val ≤ addClone hν.aleph0_le (retainRows K (p i).val) c U hU := by
    rw [he]
    exact hr
  exact ⟨s,restored_le hν.aleph0_le K (p i).val r.val.val hci U hU
    (subset_iUnion (fun j => payload (p j).val) i) hrl,
    Subtype.ext (Subtype.ext (restored_restriction hν.aleph0_le K (p i).val r.val.val r.property))⟩

end LockedRows







set_option warningAsError true


namespace LockedRows
open Set Cardinal Order
variable {A B : Type u} {ν : Cardinal.{u}}

theorem retainRows_same {K : Set A} {p q : Row A B ν}
    (hdom : ∀ a ∈ K, a ∈ p.dom ↔ a ∈ q.dom)
    (hval : ∀ a ∈ K, p.value a = q.value a) : retainRows K p = retainRows K q := by
  refine Row.ext ?_ ?_
  · ext a
    change ((a ∈ p.dom ∧ a ∈ K) ↔ a ∈ q.dom ∧ a ∈ K)
    exact ⟨fun ⟨h,hk⟩ => ⟨(hdom a hk).1 h,hk⟩,fun ⟨h,hk⟩ => ⟨(hdom a hk).2 h,hk⟩⟩
  · funext a
    by_cases hk : a ∈ K
    · rw [retained_here _ _ hk,retained_here _ _ hk,hval a hk]
    · rw [retained_there _ _ hk,retained_there _ _ hk]

theorem reserve_complete (hν : ν.IsRegular) {F : A → Set B} {K : Set A}
    (hK : Reserve F ν K) (p : Thinning F ν) :
    ∃ q ≤ restrictThinning K p, ∀ r ≤ q, ∃ s : Thinning F ν,
      s ≤ p ∧ restrictThinning K s = r := by
  have hI : #(ULift.{u} PUnit) < ν := by
    simpa using one_lt_aleph0.trans_le hν.aleph0_le
  obtain ⟨q,hq,h⟩ := common_retained_reduction hν hK hI
    (fun _ => p) (restrictThinning K p) (fun _ => rfl)
  exact ⟨q,hq,fun r hr => h r hr ⟨PUnit.unit⟩⟩

/-- If the omitted row is kept vacant at the probe, insert the probe
into one off-reserve fresh row; this freezes the omission forever.
If the omitted row receives the probe, the exact same retained rows
remain. Both variants are produced from the original condition. -/
theorem raw_omitted_bit_variants (hν : ℵ₀ ≤ ν) {F : A → Set B} {K : Set A}
    (p : Thinning F ν) {a e : A} {b : B}
    (haK : a ∉ K) (heK : e ∉ K) (hea : e ≠ a) (hep : e ∉ p.val.dom)
    (hb : b ∉ payload p.val) (hba : b ∈ F a) (hbe : b ∈ F e) :
    ∃ s₀ s₁ : Thinning F ν, s₀ ≤ p ∧ s₁ ≤ p ∧
      restrictThinning K s₀ = restrictThinning K p ∧
      restrictThinning K s₁ = restrictThinning K p ∧
      (∀ r : Thinning F ν, r ≤ s₀ → b ∉ r.val.value a) ∧
      (∀ r : Thinning F ν, r ≤ s₁ → b ∈ r.val.value a) := by
  classical
  let p₀ := insertDomain p.val (subset_insert a p.val.dom) (insert_card_lt hν p.val.dom_small a)
  let p₁ := plantFresh hν p.val a b
  have hp₀ : p₀ ≤ p.val := insertDomain_le _ _ _
  have hp₁ : p₁ ≤ p.val := plantFresh_le _ _ hb
  have he₀ : e ∉ p₀.dom :=
    fun h => (mem_insert_iff.1 h).elim hea hep
  have he₁ : e ∉ p₁.dom :=
    fun h => (mem_insert_iff.1 h).elim hea hep
  have hb₁ : #({b} : Set B) < ν := by
    rw [mk_singleton]; exact one_lt_aleph0.trans_le hν
  let t₀ := addClone hν p₀ e {b} hb₁
  let t₁ := addClone hν p₁ e {b} hb₁
  have h₀ : t₀ ≤ p₀ := clone_le hν _ _ _ he₀
  have h₁ : t₁ ≤ p₁ := clone_le hν _ _ _ he₁
  have hp₀F (z : A) : p₀.value z ⊆ F z := p.property z
  have hp₁F (z : A) : p₁.value z ⊆ F z := by
    by_cases hz : z = a
    · subst z
      change (plantFresh hν p.val a b).value a ⊆ F a
      rw [plantFresh_here]
      exact insert_subset hba (p.property a)
    · change (plantFresh hν p.val a b).value z ⊆ F z
      rw [plantFresh_there _ _ _ _ hz]
      exact p.property z
  have htF (r : Row A B ν) (hr : ∀ z, r.value z ⊆ F z) :
      ∀ z, (addClone hν r e {b} hb₁).value z ⊆ F z := by
    intro z
    by_cases hz : z = e
    · subst z
      rw [clone_here]
      exact singleton_subset_iff.2 hbe
    · rw [clone_there _ _ _ _ hz]
      exact hr z
  let s₀ : Thinning F ν := ⟨t₀,htF p₀ hp₀F⟩
  let s₁ : Thinning F ν := ⟨t₁,htF p₁ hp₁F⟩
  have heRet (z : A) (hz : z ∈ K) : z ≠ e := fun h => heK (h ▸ hz)
  have haRet (z : A) (hz : z ∈ K) : z ≠ a := fun h => haK (h ▸ hz)
  have hdom z (hz : z ∈ K) :
      z ∈ insert e (insert a p.val.dom) ↔ z ∈ p.val.dom := by
    simp only [mem_insert_iff,heRet z hz,haRet z hz,false_or]
  have hr₀ : restrictThinning K s₀ = restrictThinning K p := by
    apply Subtype.ext
    apply Subtype.ext
    exact retainRows_same hdom (fun z hz =>
      clone_there hν p₀ {b} hb₁ (heRet z hz))
  have hr₁ : restrictThinning K s₁ = restrictThinning K p := by
    apply Subtype.ext
    apply Subtype.ext
    exact retainRows_same hdom (fun z hz =>
      (clone_there hν p₁ {b} hb₁ (heRet z hz)).trans (plantFresh_there hν p.val a b (haRet z hz)))
  have hbe₀ : b ∈ t₀.value e := (clone_here hν p₀ e {b} hb₁).symm ▸ mem_singleton b
  have hba₀ : b ∉ t₀.value a := by
    change b ∉ (addClone hν p₀ e {b} hb₁).value a
    rw [clone_there _ _ _ _ hea.symm]
    exact fun h => hb (mem_iUnion.2 ⟨a,h⟩)
  have hba₁ : b ∈ t₁.value a := by
    change b ∈ (addClone hν p₁ e {b} hb₁).value a
    rw [clone_there _ _ _ _ hea.symm]
    change b ∈ (plantFresh hν p.val a b).value a
    rw [plantFresh_here]
    exact mem_insert _ _
  have ha₀ : a ∈ t₀.dom := mem_insert_of_mem _ (mem_insert _ _)
  have he₀' : e ∈ t₀.dom := mem_insert _ _
  refine ⟨s₀,s₁,h₀.trans hp₀,h₁.trans hp₁,hr₀,hr₁,?_,?_⟩
  · intro r hr hbr
    have hbr' := value_mono (show r.val ≤ t₀ from hr) e hbe₀
    have hh : b ∈ r.val.value a ∩ r.val.value e := ⟨hbr,hbr'⟩
    rw [lock (show r.val ≤ t₀ from hr) ha₀ he₀' hea.symm] at hh
    exact hba₀ hh.1
  · intro r hr
    exact value_mono (show r.val ≤ t₁ from hr) a hba₁

theorem omitted_bit_common (hν : ν.IsRegular) {F : A → Set B} {K : Set A}
    (hK : Reserve F ν K) (p : Thinning F ν) {a e : A} {b : B}
    (haK : a ∉ K) (heK : e ∉ K) (hea : e ≠ a) (hep : e ∉ p.val.dom)
    (hb : b ∉ payload p.val) (hba : b ∈ F a) (hbe : b ∈ F e) :
    ∃ s₀ s₁ : Thinning F ν, ∃ q : Retained F ν K,
      s₀ ≤ p ∧ s₁ ≤ p ∧ q ≤ restrictThinning K p ∧
      (∀ r : Thinning F ν, r ≤ s₀ → b ∉ r.val.value a) ∧
      (∀ r : Thinning F ν, r ≤ s₁ → b ∈ r.val.value a) ∧
      ∀ r ≤ q, ∃ u₀ u₁ : Thinning F ν,
        u₀ ≤ s₀ ∧ u₁ ≤ s₁ ∧ restrictThinning K u₀ = r ∧ restrictThinning K u₁ = r := by
  obtain ⟨s₀,s₁,hs₀,hs₁,hret₀,hret₁,hb₀,hb₁⟩ :=
    raw_omitted_bit_variants hν.aleph0_le p haK heK hea hep hb hba hbe
  let s (i : ULift.{u} Bool) : Thinning F ν := if i.down then s₁ else s₀
  have hI : #(ULift.{u} Bool) < ν :=
    (Cardinal.lt_aleph0_iff_finite.2 inferInstance).trans_le hν.aleph0_le
  have hRet (i : ULift.{u} Bool) : restrictThinning K (s i) = restrictThinning K p := by
    rcases i with ⟨i⟩; cases i <;> simp [s,hret₀,hret₁]
  obtain ⟨q,hq,hlift⟩ := common_retained_reduction hν hK hI s (restrictThinning K p) hRet
  refine ⟨s₀,s₁,q,hs₀,hs₁,hq,hb₀,hb₁,?_⟩
  intro r hr
  obtain ⟨u₀,hu₀,he₀⟩ := hlift r hr ⟨false⟩
  obtain ⟨u₁,hu₁,he₁⟩ := hlift r hr ⟨true⟩
  exact ⟨u₀,u₁,hu₀,hu₁,he₀,he₁⟩

end LockedRows






namespace LockedRows
open Cardinal Order
abbrev TopRows (A : Type u) (ν : Cardinal.{u}) := Row A (DeltaCount.Stage (succ ν)) (succ ν)
end LockedRows




set_option warningAsError true


namespace LockedRows
open Set Cardinal Order Ordinal
variable {A B : Type u} {ν θ : Cardinal.{u}}

theorem omitted_bit_eligible (hν : ν.IsRegular) {F : A → Set B} {K : Set A}
    (hK : Reserve F ν K) (hKsize : #K ≤ succ ν) (p : Thinning F ν) {a : A} (haK : a ∉ K)
    (S : Set B) (hS : #S = ν) (haS : S ⊆ F a)
    (hPool : succ ν < #({e : A | S ⊆ F e} : Set A)) :
    ∃ b ∈ S, ∃ s₀ s₁ : Thinning F ν, ∃ q : Retained F ν K,
      s₀ ≤ p ∧ s₁ ≤ p ∧ q ≤ restrictThinning K p ∧
      (∀ r : Thinning F ν, r ≤ s₀ → b ∉ r.val.value a) ∧
      (∀ r : Thinning F ν, r ≤ s₁ → b ∈ r.val.value a) ∧
      ∀ r ≤ q, ∃ u₀ u₁ : Thinning F ν,
        u₀ ≤ s₀ ∧ u₁ ≤ s₁ ∧ restrictThinning K u₀ = r ∧ restrictThinning K u₁ = r := by
  classical
  obtain ⟨b,hb,hbp⟩ : ∃ b ∈ S, b ∉ payload p.val := by
    by_contra! H
    exact (payload_card_lt hν p.val).not_ge (hS.symm.trans_le (mk_le_mk_of_subset H))
  let T := insert a (K ∪ p.val.dom)
  have hΩ := hν.aleph0_le.trans (lt_succ ν).le
  have hAdd : succ ν + succ ν = succ ν := by rw [add_eq_max hΩ,max_self]
  have hT : #T ≤ succ ν := calc
    #T ≤ #({a} : Set A) + #((K ∪ p.val.dom) : Set A) := by
      dsimp [T]
      rw [← singleton_union]
      exact mk_union_le _ _
    _ ≤ succ ν + (succ ν + succ ν) := add_le_add (by rw [mk_singleton]; exact one_le_aleph0.trans hΩ)
      ((mk_union_le _ _).trans (add_le_add hKsize (p.val.dom_small.le.trans (lt_succ ν).le)))
    _ = succ ν := by rw [hAdd,hAdd]
  obtain ⟨e,heF,he⟩ : ∃ e, S ⊆ F e ∧ e ∉ T := by
    by_contra! H
    exact hPool.not_ge ((mk_le_mk_of_subset (show {e : A | S ⊆ F e} ⊆ T from fun e he => H e he)).trans hT)
  have hea : e ≠ a := fun he' => he (he'.symm ▸ mem_insert a (K ∪ p.val.dom))
  have heK : e ∉ K := fun h => he (mem_insert_of_mem _ (Or.inl h))
  have hep : e ∉ p.val.dom := fun h => he (mem_insert_of_mem _ (Or.inr h))
  exact ⟨b,hb,omitted_bit_common hν hK p haK heK hea hep hbp (haS hb) (heF hb)⟩

/-- One required payload can be placed in a prescribed row block of
size at least Λ. This is the exact top-tier reserve test, and unlike
'fresh beyond any bound' it scales to singular θ. -/
theorem top_payload_in_block (hν : ν.IsRegular) (U : Set (DeltaCount.Stage (succ ν))) (hU : #U ≤ ν)
    (D : Set A) (hD : succ ν ≤ #D) :
    SparseNames.DenseBelow (fun q : TopRows A ν => ∃ a ∈ D, U ⊆ q.value a) := by
  classical
  intro p
  obtain ⟨a,ha,hp⟩ : ∃ a ∈ D, a ∉ p.dom := by
    by_contra! H
    exact p.dom_small.not_ge (hD.trans (mk_le_mk_of_subset H))
  let q := addClone ((isRegular_succ hν.aleph0_le).aleph0_le) p a U (hU.trans_lt (lt_succ ν))
  exact ⟨q,clone_le _ _ _ _ hp,a,ha,(clone_here _ _ _ _ _).symm ▸ subset_rfl⟩

theorem top_blocks_of_size (hν : ℵ₀ ≤ ν) (hθ : succ ν ≤ θ) (hA : #A = θ) :
    ∃ D : DeltaCount.Stage θ → Set A,
      (∀ i, #(D i) = succ ν) ∧ ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
  classical
  let I := DeltaCount.Stage θ
  let J := DeltaCount.Stage (succ ν)
  have hI : #I = θ := mk_ord_toType _
  have hJ : #J = succ ν := mk_ord_toType _
  have hΩ := hν.trans (lt_succ ν).le
  have hcard : #(I × J) = #A := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,hI,hJ,hA,mul_eq_max (hΩ.trans hθ) hΩ,max_eq_left hθ]
  let f : I × J ≃ A := Classical.choice (Cardinal.eq.1 hcard)
  let D (i : I) := range (fun j : J => f (i,j))
  refine ⟨D,?_,?_⟩
  · intro i
    exact (mk_range_eq _ (fun j k he => congrArg Prod.snd (f.injective he))).trans hJ
  · intro i j hne
    rw [Set.disjoint_left]
    rintro x ⟨u,hu⟩ ⟨v,hv⟩
    exact hne (congrArg Prod.fst (f.injective (hu.trans hv.symm)))

end LockedRows









set_option warningAsError true


namespace EastonGround
open Set Order Cardinal
variable (P : Type u) [Preorder P]

abbrev PosetRO := Heyting.Regular (LowerSet P)

instance : CompleteBooleanAlgebra (PosetRO P) :=
  { (inferInstance : BooleanAlgebra (PosetRO P)),
    (Heyting.Regular.gi (α := LowerSet P)).liftCompleteLattice with }

def principalDown (p : P) : LowerSet P :=
  ⟨Iic p, fun _ _ h h' => h.trans h'⟩

variable {P}
theorem lower_mem_hnot (U : LowerSet P) (p : P) :
    p ∈ (Uᶜ : LowerSet P) ↔ ∀ q ≤ p, q ∉ U := by
  constructor
  · intro hp q hq hU
    have hd : Disjoint U Uᶜ := disjoint_compl_right
    have hh : q ∈ U ⊓ Uᶜ := ⟨hU,(Uᶜ).lower hq hp⟩
    exact (disjoint_iff_inf_le.1 hd hh).elim
  · intro h
    have hd : Disjoint (principalDown P p) U := by
      rw [disjoint_iff_inf_le]
      intro q hq
      exact (h q hq.1 hq.2).elim
    exact (le_compl_iff_disjoint_right.2 hd) (show p ∈ principalDown P p from le_rfl)

theorem lower_mem_double (U : LowerSet P) (p : P) :
    p ∈ (Uᶜᶜ : LowerSet P) ↔ regularize (fun q => q ∈ U) p := by
  classical
  rw [lower_mem_hnot]
  simp only [lower_mem_hnot,regularize]
  push Not
  rfl

def roSet (B : PosetRO P) : Set P := ((B : LowerSet P) : Set P)

def condition (p : P) : PosetRO P :=
  Heyting.Regular.toRegular (principalDown P p)

theorem condition_le_iff (p : P) (B : PosetRO P) : condition p ≤ B ↔ p ∈ roSet B := by
  change Heyting.Regular.toRegular (principalDown P p) ≤ B ↔ p ∈ roSet B
  rw [Heyting.Regular.gi.gc]
  exact ⟨fun h => h (show p ∈ principalDown P p from le_rfl),
    fun h _ hq => (B : LowerSet P).lower hq h⟩

theorem regularize_roSet (B : PosetRO P) (p : P) :
    regularize (fun q => q ∈ roSet B) p ↔ p ∈ roSet B := by
  change (regularize (fun q => q ∈ (B : LowerSet P)) p ↔ p ∈ (B : LowerSet P))
  refine (lower_mem_double _ _).symm.trans ?_
  exact Iff.of_eq (congrArg (fun U : LowerSet P => p ∈ U) B.property)

theorem roSet_bot (p : P) : p ∉ roSet (⊥ : PosetRO P) := by
  intro h
  exact h.elim

theorem roSet_top (p : P) : p ∈ roSet (⊤ : PosetRO P) := by
  trivial

theorem roSet_inf (A B : PosetRO P) (p : P) :
    p ∈ roSet (A ⊓ B) ↔ p ∈ roSet A ∧ p ∈ roSet B := by
  exact Iff.rfl

theorem roSet_iSup {I : Type u} (B : I → PosetRO P) (p : P) :
    p ∈ roSet (⨆ i, B i) ↔ regularize (fun q => ∃ i, q ∈ roSet (B i)) p := by
  have hs : (⨆ i, B i) = Heyting.Regular.toRegular (⨆ i, ((B i : PosetRO P) : LowerSet P)) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      simpa only [Heyting.Regular.toRegular_coe] using
        Heyting.Regular.toRegular.monotone (le_iSup (fun j => ((B j : PosetRO P) : LowerSet P)) i)
    · exact ((Heyting.Regular.gi (α := LowerSet P)).gc _ _).2 (iSup_le fun i => Heyting.Regular.coe_le_coe.2 (le_iSup B i))
  rw [hs]
  apply (lower_mem_double _ _).trans
  simp only [roSet,SetLike.mem_coe,LowerSet.mem_iSup_iff]

theorem roSet_iInf {I : Type u} (B : I → PosetRO P) (p : P) :
    p ∈ roSet (⨅ i, B i) ↔ ∀ i, p ∈ roSet (B i) := by
  simp only [← condition_le_iff,le_iInf_iff]

/-- The forcing algebra has the *same* chain bound, not just ccc for
the original illustrative Cohen algebra. -/
theorem ro_cc {c : Cardinal.{u}}
    (cc : DeltaCount.ChainCondition c (@SparseNames.Compatible P _))
    (S : Set (PosetRO P)) (h₀ : ⊥ ∉ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) : #S < c := by
  classical
  have hex (a : S) : ∃ p, p ∈ roSet a.val := by
    by_contra! h
    apply h₀
    have he : a.val = ⊥ := by
      apply Heyting.Regular.coe_injective
      ext p
      exact ⟨fun g => (h p g).elim,fun g => g.elim⟩
    exact he ▸ a.property
  choose f hf using hex
  have hbad (a b : S) (hn : a ≠ b) : ¬SparseNames.Compatible (f a) (f b) := by
    rintro ⟨r,hra,hrb⟩
    have hab := hS _ a.property _ b.property (fun e => hn (Subtype.ext e))
    have h : r ∈ roSet (a.val ⊓ b.val) := (roSet_inf _ _ _).2
      ⟨(a.val : LowerSet P).lower hra (hf a),(b.val : LowerSet P).lower hrb (hf b)⟩
    rw [disjoint_iff.1 hab] at h
    exact roSet_bot r h
  have hi : Function.Injective f := by
    intro a b h
    by_contra hn
    exact hbad _ _ hn ⟨f a,le_rfl,h ▸ le_rfl⟩
  have hR : ∀ a ∈ range f, ∀ b ∈ range f, a ≠ b → ¬SparseNames.Compatible a b := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hn
    exact hbad a b (fun e => hn (congrArg f e))
  exact (Cardinal.mk_range_eq f hi).symm.trans_lt (cc _ hR)


def regularOpenOfLower (U : Set P) (hU : IsLowerSet U) : PosetRO P :=
  Heyting.Regular.toRegular ⟨U,hU⟩

theorem mem_regularOpenOfLower (U : Set P) (hU : IsLowerSet U) (p : P) :
    p ∈ roSet (regularOpenOfLower U hU) ↔ regularize (fun q => q ∈ U) p :=
  lower_mem_double ⟨U,hU⟩ p

theorem eq_top_of_all_roSet (B : PosetRO P) (h : ∀ p, p ∈ roSet B) : B = ⊤ :=
  le_antisymm le_top (fun p _ => h p)

end EastonGround




set_option warningAsError true


namespace LockedRows
open Set Cardinal Order EastonGround
variable {A B C : Type u} [Preorder C] {ν : Cardinal.{u}} {F : A → Set B} {K : Set A}

theorem retain_weaken (p : Row A B ν) : p ≤ retainRows K p := by
  refine ⟨inter_subset_left,?_,?_⟩
  · intro a
    by_cases ha : a ∈ K
    · rw [retained_here _ _ ha]
    · rw [retained_there _ _ ha]
      exact empty_subset _
  · intro a ha b hb _
    rw [retained_here _ _ ha.2,retained_here _ _ hb.2]

noncomputable def retainedPair (p : Thinning F ν × C) : Retained F ν K × C :=
  (restrictThinning K p.1,p.2)

def includePair (r : Retained F ν K × C) : Thinning F ν × C :=
  (r.1.val,r.2)

theorem retainedPair_mono : Monotone (retainedPair (F := F) (ν := ν) (K := K) (C := C)) :=
  fun _ _ h => ⟨restrictThinning_mono _ h.1,h.2⟩

omit [Preorder C] in
theorem retainedPair_retract (q : Retained F ν K × C) : retainedPair (includePair q) = q :=
  Prod.ext (restrictThinning_rt q.1) rfl

theorem includePair_le_iff (p : Thinning F ν × C) (r : Retained F ν K × C) :
    p ≤ includePair r ↔ retainedPair p ≤ r := by
  constructor
  · intro h
    have hn := retainedPair_mono (K := K) h
    rwa [retainedPair_retract] at hn
  · intro h
    exact ⟨(retain_weaken (K := K) p.1.val).trans h.1,h.2⟩

def retainedEventLower (H : PosetRO (Retained F ν K × C)) : LowerSet (Thinning F ν × C) :=
  ⟨{p | ∃ r ∈ roSet H, p ≤ includePair r},
    fun _ _ h ⟨r,hr,hle⟩ => ⟨r,hr,h.trans hle⟩⟩

/-- Canonical forcing lift from the retained suborder, keeping the
second forcing coordinate literal and untouched. -/
def retainedRO (H : PosetRO (Retained F ν K × C)) : PosetRO (Thinning F ν × C) :=
  Heyting.Regular.toRegular (retainedEventLower H)

theorem retained_bit_pos (H : PosetRO (Retained F ν K × C)) (p : Thinning F ν × C)
    (h : retainedPair p ∈ roSet H) : p ∈ roSet (retainedRO H) := by
  apply (lower_mem_double _ _).2
  intro q hq
  exact ⟨q,le_rfl,retainedPair p,h,hq.trans ((includePair_le_iff p (retainedPair p)).2 le_rfl)⟩

theorem retained_bit_neg (H : PosetRO (Retained F ν K × C)) (p : Thinning F ν × C)
    (h : retainedPair p ∈ roSet Hᶜ) : p ∉ roSet (retainedRO H) := by
  intro hp
  obtain ⟨q,hq,r,hr,hqr⟩ := (lower_mem_double _ _).1 hp p le_rfl
  have hb := (lower_mem_hnot (H : LowerSet (Retained F ν K × C)) (retainedPair p)).1 h
  exact hb (retainedPair q) (retainedPair_mono hq)
    ((H : LowerSet (Retained F ν K × C)).lower ((includePair_le_iff q r).1 hqr) hr)

def wordBitLower (a : A) (b : B) : LowerSet (Thinning F ν × C) :=
  ⟨{p | b ∈ p.1.val.value a}, fun _ _ h hb => value_mono h.1 a hb⟩

def wordBit (a : A) (b : B) : PosetRO (Thinning F ν × C) :=
  Heyting.Regular.toRegular (wordBitLower a b)

theorem wordBit_pos (a : A) (b : B) (p : Thinning F ν × C)
    (h : b ∈ p.1.val.value a) : p ∈ roSet (wordBit a b) := by
  apply (lower_mem_double _ _).2
  exact fun q hq => ⟨q,le_rfl,value_mono hq.1 a h⟩

theorem wordBit_neg (a : A) (b : B) (p : Thinning F ν × C)
    (h : ∀ r : Thinning F ν, r ≤ p.1 → b ∉ r.val.value a) : p ∉ roSet (wordBit a b) := by
  intro hp
  obtain ⟨q,hq,hb⟩ := (lower_mem_double _ _).1 hp p le_rfl
  exact h q.1 hq.1 hb

theorem ordered_event_apply {P : Type u} [Preorder P] {U V : PosetRO P} {p : P}
    (h : p ∈ roSet (U ⇨ V)) (hp : p ∈ roSet U) : p ∈ roSet V := by
  apply (condition_le_iff p V).1
  exact (le_inf ((condition_le_iff p _).2 h) ((condition_le_iff p _).2 hp)).trans
    himp_inf_le

/-- Boolean value zero for equality of an omitted word (at all probes)
with any word named by the actual retained-row suborder, including a
second forcing factor kept in its entirety. No generic-filter existence
or names represented by an unproved selector are used. -/
theorem omitted_word_ro_zero (hν : ν.IsRegular) (hK : Reserve F ν K)
    (hKsize : #K ≤ succ ν) {a : A} (haK : a ∉ K)
    (S : Set B) (hS : #S = ν) (haS : S ⊆ F a)
    (hPool : succ ν < #({e : A | S ⊆ F e} : Set A))
    (H : S → PosetRO (Retained F ν K × C)) :
    (⨅ b : S, (wordBit a b.val ⇨ retainedRO (H b)) ⊓
      (retainedRO (H b) ⇨ wordBit a b.val)) = (⊥ : PosetRO (Thinning F ν × C)) := by
  classical
  apply bot_unique
  intro p hp
  obtain ⟨b,hb,s₀,s₁,q,hs₀,hs₁,_,hb₀,hb₁,hLift⟩ :=
    omitted_bit_eligible hν hK hKsize p.1 haK S hS haS hPool
  let b' : S := ⟨b,hb⟩
  let D : PosetRO (Retained F ν K × C) := H b'
  let E : PosetRO (Thinning F ν × C) := wordBit a b
  let L : PosetRO (Thinning F ν × C) := retainedRO D
  let Q : PosetRO (Thinning F ν × C) := (E ⇨ L) ⊓ (L ⇨ E)
  have hp' : p ∈ roSet Q := (roSet_iInf _ _).1 hp b'
  have hcmp (r : Thinning F ν × C) (hr : r ≤ p) :
      r ∈ roSet E ↔ r ∈ roSet L := by
    have hmem : r ∈ roSet Q := (Q : LowerSet (Thinning F ν × C)).lower hr hp'
    have h := (roSet_inf _ _ r).1 hmem
    exact ⟨ordered_event_apply h.1,ordered_event_apply h.2⟩
  let p' : Retained F ν K × C := (q,p.2)
  by_cases hPos : ∃ r : Retained F ν K × C, r ≤ p' ∧ r ∈ roSet D
  · obtain ⟨r,hr,hR⟩ := hPos
    obtain ⟨u₀,_,hu₀,_,he₀,_⟩ := hLift r.1 hr.1
    let v : Thinning F ν × C := (u₀,r.2)
    have hv : v ≤ p := ⟨hu₀.trans hs₀,hr.2⟩
    have hret : retainedPair (K := K) v = r := Prod.ext he₀ rfl
    have hR' : retainedPair (K := K) v ∈ roSet D := by rw [hret]; exact hR
    have ht : v ∈ roSet L := retained_bit_pos D v hR'
    exact (wordBit_neg a b v (fun r hr => hb₀ r (hr.trans hu₀)) ((hcmp v hv).2 ht)).elim
  · have hR : p' ∈ roSet Dᶜ := (lower_mem_hnot (D : LowerSet (Retained F ν K × C)) p').2
      (fun r hr h => hPos ⟨r,hr,h⟩)
    obtain ⟨_,u₁,_,hu₁,_,he₁⟩ := hLift q le_rfl
    let v : Thinning F ν × C := (u₁,p.2)
    have hv : v ≤ p := ⟨hu₁.trans hs₁,le_rfl⟩
    have hret : retainedPair (K := K) v = p' := Prod.ext he₁ rfl
    have hR' : retainedPair (K := K) v ∈ roSet Dᶜ := by rw [hret]; exact hR
    exact (retained_bit_neg D v hR' ((hcmp v hv).1 (wordBit_pos a b v (hb₁ _ hu₁)))).elim

end LockedRows







set_option warningAsError true


namespace LockedRows
open Set Cardinal Order EastonGround
variable {A B C I : Type u} [Preorder C] {ν : Cardinal.{u}}
variable {F : A → Set B} {K : Set A}

theorem reserve_complete_pair (hν : ν.IsRegular) (hK : Reserve F ν K)
    (p : Thinning F ν × C) :
    ∃ q : Retained F ν K × C, q ≤ retainedPair (K := K) p ∧ ∀ r ≤ q, ∃ s : Thinning F ν × C,
      s ≤ p ∧ retainedPair (K := K) s = r := by
  obtain ⟨q,hq,h⟩ := reserve_complete hν hK p.1
  refine ⟨(q,p.2),⟨hq,le_rfl⟩,?_⟩
  intro r hr
  obtain ⟨s,hs,he⟩ := h r.1 hr.1
  exact ⟨(s,r.2),⟨hs,hr.2⟩,Prod.ext he rfl⟩

theorem retainedRO_monotone :
    Monotone (retainedRO (F := F) (ν := ν) (K := K) (C := C)) :=
  fun _ _ h => Heyting.Regular.toRegular.monotone
    (fun _ ⟨r,hr,hle⟩ => ⟨r,h hr,hle⟩)

theorem retainedRO_condition (hν : ν.IsRegular) (hK : Reserve F ν K)
    (r : Retained F ν K × C) : retainedRO (condition r) = condition (includePair r) := by
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro p
  change p ∈ roSet (retainedRO (condition r)) ↔ p ∈ roSet (condition (includePair r))
  refine Iff.trans (lower_mem_double _ _) (Iff.trans ?_ (lower_mem_double _ _).symm)
  constructor
  · intro hp s hs
    obtain ⟨t,ht,u,hu,htu⟩ := hp s hs
    obtain ⟨q,hq,hlift⟩ := reserve_complete_pair hν hK t
    have hqu := hq.trans ((includePair_le_iff t u).1 htu)
    obtain ⟨v,hv,hvr⟩ := (lower_mem_double (principalDown (Retained F ν K × C) r) u).1 hu q hqu
    obtain ⟨t',ht',he⟩ := hlift v hv
    exact ⟨t',ht'.trans ht,(includePair_le_iff t' r).2 (he.symm ▸ hvr)⟩
  · intro hp s hs
    obtain ⟨t,ht,htr⟩ := hp s hs
    have hr : r ∈ roSet (condition r) := (condition_le_iff r _).1 le_rfl
    exact ⟨t,ht,r,hr,htr⟩

theorem retainedRO_iSup (hν : ν.IsRegular) (hK : Reserve F ν K)
    (H : I → PosetRO (Retained F ν K × C)) :
    retainedRO (⨆ i, H i) = ⨆ i, retainedRO (H i) := by
  apply le_antisymm
  · intro p hp
    apply (roSet_iSup _ _).2
    intro s hs
    obtain ⟨t,ht,u,hu,htu⟩ := (lower_mem_double _ _).1 hp s hs
    obtain ⟨q,hq,hlift⟩ := reserve_complete_pair hν hK t
    have hqu := hq.trans ((includePair_le_iff t u).1 htu)
    obtain ⟨v,hv,i,hi⟩ := (roSet_iSup _ _).1 hu q hqu
    obtain ⟨t',ht',he⟩ := hlift v hv
    exact ⟨t',ht'.trans ht,i,retained_bit_pos _ _ (he.symm ▸ hi)⟩
  · exact iSup_le (fun i => retainedRO_monotone (le_iSup H i))

theorem retainedRO_inf (U V : PosetRO (Retained F ν K × C)) :
    retainedRO (U ⊓ V) = retainedRO U ⊓ retainedRO V := by
  apply le_antisymm
  · exact le_inf (retainedRO_monotone inf_le_left) (retainedRO_monotone inf_le_right)
  · intro p hp
    obtain ⟨hU,hV⟩ := (roSet_inf _ _ p).1 hp
    apply (lower_mem_double _ _).2
    intro s hs
    obtain ⟨t,ht,u,hu,htu⟩ := (lower_mem_double _ _).1 hU s hs
    obtain ⟨t',ht',v,hv,htv⟩ := (lower_mem_double _ _).1 hV t (ht.trans hs)
    let r := retainedPair (K := K) t'
    have hru : r ≤ u := (includePair_le_iff t' u).1 (ht'.trans htu)
    have hrv : r ≤ v := (includePair_le_iff t' v).1 htv
    have h : r ∈ roSet (U ⊓ V) := (roSet_inf _ _ r).2
      ⟨(U : LowerSet _).lower hru hu,(V : LowerSet _).lower hrv hv⟩
    exact ⟨t',ht'.trans ht,r,h,(includePair_le_iff t' r).2 le_rfl⟩

theorem retainedRO_compl (hν : ν.IsRegular) (hK : Reserve F ν K)
    (U : PosetRO (Retained F ν K × C)) :
    retainedRO Uᶜ = (retainedRO U)ᶜ := by
  apply le_antisymm
  · intro p hp
    apply (lower_mem_hnot _ _).2
    intro s hs hu
    obtain ⟨t,ht,u,hu',htu⟩ := (lower_mem_double _ _).1 hp s hs
    obtain ⟨t',ht',v,hv,htv⟩ := (lower_mem_double _ _).1 hu t ht
    let r := retainedPair (K := K) t'
    have hru : r ≤ u := (includePair_le_iff t' u).1 (ht'.trans htu)
    have hrv : r ≤ v := (includePair_le_iff t' v).1 htv
    exact ((lower_mem_hnot _ _).1 hu' r hru) ((U : LowerSet _).lower hrv hv)
  · intro p hp
    apply (lower_mem_double _ _).2
    intro s hs
    obtain ⟨q,hq,hlift⟩ := reserve_complete_pair hν hK s
    have hn : q ∈ roSet Uᶜ := by
      apply (lower_mem_hnot _ _).2
      intro u hu hmem
      obtain ⟨t,ht,he⟩ := hlift u hu
      exact ((lower_mem_hnot _ _).1 hp t (ht.trans hs))
        (retained_bit_pos U t (he.symm ▸ hmem))
    obtain ⟨t,ht,he⟩ := hlift q le_rfl
    have hq' : retainedPair (K := K) t ≤ q := by rw [he]
    exact ⟨t,ht,q,hn,(includePair_le_iff t q).2 hq'⟩

end LockedRows








set_option warningAsError true


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround
variable {A B C I X : Type u} [Preorder C] {ν : Cardinal.{u}}
variable {F : A → Set B}

def Supported (G : I → X → PosetRO (Thinning F ν × C)) (K : Set A) : Prop :=
  ∀ i x, ∃ W : Set (Thinning F ν × C),
    (∀ p ∈ W, p.1.val.dom ⊆ K) ∧
    G i x = ⨆ p : W, condition p.val

theorem supported_mono {G : I → X → PosetRO (Thinning F ν × C)}
    {K L : Set A} (h : Supported G K) (hKL : K ⊆ L) : Supported G L := by
  intro i x
  obtain ⟨W,hW,he⟩ := h i x
  exact ⟨W,fun p hp => (hW p hp).trans hKL,he⟩

/-- Actual Boolean function-name support. One predense deciding
antichain per original index suffices (not one per possible value).
The size cap is ν⁺ for ν probes and (ν⁺)⁺ for ν⁺ host cells. -/
theorem ro_name_supported {m : Cardinal.{u}} (hm : m.IsRegular) (hνm : succ ν ≤ m)
    (hI : #I < m)
    (cc : DeltaCount.ChainCondition (succ ν)
      (@SparseNames.Compatible (Thinning F ν × C) _))
    (G : I → X → PosetRO (Thinning F ν × C))
    (hTot : ∀ i, (⨆ x, G i x) = ⊤) (hUnique : ∀ i x y, x ≠ y → Disjoint (G i x) (G i y)) :
    ∃ K : Set A, #K < m ∧ Supported G K := by
  classical
  let P := Thinning F ν × C
  have hAnt (i : I) := SparseNames.exists_deciding_antichain
    (fun p : P => ∃ x, p ∈ roSet (G i x)) (by
      intro p
      have hp : p ∈ roSet (⨆ x, G i x) := (hTot i).symm ▸ roSet_top p
      exact (roSet_iSup _ _).1 hp p le_rfl)
  choose E hE hPair hhit using hAnt
  let K : Set A := ⋃ i, ⋃ p : E i, p.val.1.val.dom
  have hEsmall (i : I) : #(E i) < m := (cc _ (hPair i)).trans_le hνm
  have hK : #K < m := (card_iUnion_lt_iff_forall_of_isRegular hm hI).2 fun i =>
    (card_iUnion_lt_iff_forall_of_isRegular hm (hEsmall i)).2 fun p =>
      (p.val.1.val.dom_small.trans (lt_succ ν)).trans_le hνm
  refine ⟨K,hK,?_⟩
  intro i x
  let W : Set P := E i ∩ roSet (G i x)
  refine ⟨W,(fun p hp a ha => mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨⟨p,hp.1⟩,ha⟩⟩),?_⟩
  apply le_antisymm
  · intro p hp
    apply (roSet_iSup _ _).2
    intro q hq
    obtain ⟨r,hr,s,hsq,hsr⟩ := hhit i q
    obtain ⟨y,hy⟩ := hE i r hr
    have hxs : s ∈ roSet (G i x) := (G i x : LowerSet P).lower (hsq.trans hq) hp
    have hys : s ∈ roSet (G i y) := (G i y : LowerSet P).lower hsr hy
    have he : y = x := by
      by_contra hn
      have h := (roSet_inf _ _ s).2 ⟨hys,hxs⟩
      rw [disjoint_iff.1 (hUnique i y x hn)] at h
      exact roSet_bot s h
    let d : W := ⟨r,hr,he ▸ hy⟩
    have hs : s ∈ roSet (condition r) := (lower_mem_double (principalDown P r) s).2
      (fun t ht => ⟨t,le_rfl,ht.trans hsr⟩)
    exact ⟨s,hsq,d,hs⟩
  · exact iSup_le (fun p => (condition_le_iff p.val (G i x)).2 p.property.2)

/-- A supported name comes from the actual retained complete algebra,
not an independently postulated smaller model. -/
theorem supported_retained_name (hν : ν.IsRegular) {K : Set A} (hK : Reserve F ν K)
    {G : I → X → PosetRO (Thinning F ν × C)} (hG : Supported G K) :
    ∃ H : I → X → PosetRO (Retained F ν K × C),
      ∀ i x, retainedRO (H i x) = G i x := by
  classical
  choose W hW he using hG
  let lift i x (p : W i x) : Retained F ν K × C := (⟨p.val.1,hW i x _ p.property⟩,p.val.2)
  refine ⟨fun i x => ⨆ p : W i x, condition (lift i x p),?_⟩
  intro i x
  rw [retainedRO_iSup hν hK,he i x]
  exact iSup_congr (fun p => retainedRO_condition hν hK (lift i x p))

end LockedRows






set_option warningAsError true


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround
variable {A B C M Y J L : Type u} [Preorder C] {ν : Cardinal.{u}}
variable {F : A → Set B}

def binaryValues {I : Type u} (G : I → PosetRO (Thinning F ν × C))
    (i : I) (b : ULift.{u} Bool) : PosetRO (Thinning F ν × C) :=
  match b.down with
  | true => G i
  | false => (G i)ᶜ

theorem binaryValues_total {I : Type u} (G : I → PosetRO (Thinning F ν × C)) (i : I) :
    (⨆ b, binaryValues G i b) = ⊤ := by
  apply top_unique
  have h₁ := le_iSup (binaryValues G i) ⟨true⟩
  have h₀ := le_iSup (binaryValues G i) ⟨false⟩
  have h : G i ⊔ (G i)ᶜ ≤ ⨆ b, binaryValues G i b := by
    apply sup_le
    · exact h₁
    · exact h₀
  rwa [sup_compl_eq_top] at h

theorem binaryValues_disjoint {I : Type u} (G : I → PosetRO (Thinning F ν × C))
    (i : I) (b c : ULift.{u} Bool) (h : b ≠ c) :
    Disjoint (binaryValues G i b) (binaryValues G i c) := by
  rcases b with ⟨b⟩
  rcases c with ⟨c⟩
  cases b <;> cases c
  · exact (h rfl).elim
  · simpa only [binaryValues] using (disjoint_compl_left : Disjoint (G i)ᶜ (G i))
  · simpa only [binaryValues] using (disjoint_compl_right : Disjoint (G i) (G i)ᶜ)
  · exact (h rfl).elim

def biimp {D : Type u} [CompleteBooleanAlgebra D] (a b : D) : D :=
  (a ⇨ b) ⊓ (b ⇨ a)

/-- Boolean partition substitution for one retained ordinal probe
name; no selector of all probe labels in the ground is required. -/
theorem partition_biimp {D : Type u} [CompleteBooleanAlgebra D] {J : Type u}
    (Γ a : D) (mask b : J → D) (hTot : (⨆ j, mask j) = ⊤)
    (h : ∀ j, Γ ⊓ mask j ≤ biimp a (b j)) :
    Γ ≤ biimp a (⨆ j, mask j ⊓ b j) := by
  apply le_inf <;> apply le_himp_iff.2
  · calc
      Γ ⊓ a = (Γ ⊓ a) ⊓ (⨆ j, mask j) := by rw [hTot,inf_top_eq]
      _ = ⨆ j, (Γ ⊓ a) ⊓ mask j := inf_iSup_eq _ _
      _ ≤ ⨆ j, mask j ⊓ b j := by
        apply iSup_mono
        intro j
        apply le_inf inf_le_right
        have hb := le_himp_iff.1 ((h j).trans inf_le_left)
        exact (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (inf_le_left.trans inf_le_right)).trans hb
  · rw [inf_iSup_eq]
    apply iSup_le
    intro j
    have ha := le_himp_iff.1 ((h j).trans inf_le_right)
    exact (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)).trans ha

theorem merge_reserve {K₀ K₁ K₂ : Set A} (hν : ℵ₀ ≤ ν)
    (h₀ : Reserve F ν K₀) (h₀c : #K₀ ≤ succ ν) (h₁c : #K₁ ≤ succ ν) (h₂c : #K₂ ≤ succ ν) :
    Reserve F ν (K₀ ∪ K₁ ∪ K₂) ∧ #((K₀ ∪ K₁ ∪ K₂) : Set A) ≤ succ ν := by
  have hΛ := hν.trans (lt_succ ν).le
  have hAdd : succ ν + succ ν = succ ν := by rw [add_eq_max hΛ,max_self]
  refine ⟨?_,?_⟩
  · intro T hT
    exact (h₀ T hT).trans (mk_le_mk_of_subset (fun _ h => ⟨Or.inl (Or.inl h.1),h.2⟩))
  · exact (mk_union_le _ _).trans ((add_le_add
      ((mk_union_le _ _).trans ((add_le_add h₀c h₁c).trans_eq hAdd)) h₂c).trans_eq hAdd)

theorem host_union_small {K₀ : Set A} {K : M → Set A} (hν : ℵ₀ ≤ ν)
    (h₀ : #K₀ ≤ succ ν) (hK : ∀ m, #(K m) ≤ succ ν)
    (hY : succ ν < #Y) (hM : #M < #Y) : #((K₀ ∪ ⋃ m, K m) : Set A) < #Y := by
  have hΛ := hν.trans (lt_succ ν).le
  have hU : #(⋃ m, K m) ≤ #M * succ ν :=
    mk_iUnion_le_sum_mk.trans ((sum_le_sum _ _ hK).trans_eq (sum_const' _ _))
  have hUM := hU.trans (mul_le_max_of_aleph0_le_right hΛ)
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt (hΛ.trans hY.le)
    (h₀.trans_lt hY) (hUM.trans_lt (max_lt_iff.2 ⟨hM,hY⟩)))

/-- A single family of Λ many words from one repeated block defeats any
given shorter list of named Λ-sized binary hosts, in the actual
regular-open algebra before positing a generic. The factors of a proposed
embedding are genuine total Boolean function names on ground rosters.
No injectivity assumption on either embedding component is needed. -/
theorem binary_hosts_boolean_lower (hν : ν.IsRegular) {K₀ : Set A}
    (reserve : Reserve F ν K₀) (hK₀ : #K₀ ≤ succ ν)
    (cc : DeltaCount.ChainCondition (succ ν)
      (@SparseNames.Compatible (Thinning F ν × C) _))
    (hY : succ ν < #Y) (hM : #M < #Y) (hJ : #J = succ ν) (hL : #L ≤ succ ν)
    (S : Set B) (hS : #S = ν)
    (rows : (Y × J) ↪ A) (hrows : ∀ y j, S ⊆ F (rows (y,j)))
    (host : M → L → L → PosetRO (Thinning F ν × C)) :
    ∃ y : Y, ∀ m : M,
      ∀ (R : J → L → PosetRO (Thinning F ν × C)) (T : S → L → PosetRO (Thinning F ν × C)),
      (∀ j, (⨆ ell, R j ell) = ⊤) →
      (∀ b, (⨆ ell, T b ell) = ⊤) →
      (∀ b ell rho, ell ≠ rho → Disjoint (T b ell) (T b rho)) →
      (⨅ j : J, ⨅ b : S, ⨅ ell : L, ⨅ rho : L, (R j ell ⊓ T b rho) ⇨
        biimp (wordBit (rows (y,j)) b.val) (host m ell rho)) = ⊥ := by
  classical
  let P := Thinning F ν × C
  have hΛ := hν.aleph0_le.trans (lt_succ ν).le
  have hLL : #(L × L) ≤ succ ν := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_max _ _).trans (max_le (max_le hL hL) hΛ)
  have hSupports (m : M) := ro_name_supported (isRegular_succ hΛ) (lt_succ _).le
    (hLL.trans_lt (lt_succ _)) cc (binaryValues (fun ij : L × L => host m ij.1 ij.2))
    (binaryValues_total _) (binaryValues_disjoint _)
  choose KH hKHsmall hKH using hSupports
  let Bad := K₀ ∪ ⋃ m, KH m
  have hBad : #Bad < #Y := host_union_small hν.aleph0_le hK₀ (fun m => le_of_lt_succ (hKHsmall m)) hY hM
  obtain ⟨y,hy⟩ : ∃ y : Y, ∀ j : J, rows (y,j) ∉ Bad := by
    by_contra! h
    choose j hj using h
    let f (y : Y) : Bad := ⟨rows (y,j y),hj y⟩
    have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst
      (rows.injective (congrArg Subtype.val e))
    exact hBad.not_ge (mk_le_of_injective hi)
  refine ⟨y,?_⟩
  intro m R T hR hT hTun
  obtain ⟨KT,hKT,hTS⟩ := ro_name_supported (isRegular_succ hν.aleph0_le)
    (show succ ν ≤ succ ν from le_rfl) (hS.trans_lt (lt_succ ν)) cc T hT hTun
  obtain ⟨j,hj⟩ : ∃ j : J, rows (y,j) ∉ KT := by
    by_contra! hh
    let f (j : J) : KT := ⟨rows (y,j),hh j⟩
    have hi : Function.Injective f := fun _ _ e => congrArg Prod.snd
      (rows.injective (congrArg Subtype.val e))
    exact hKT.not_ge (hJ.symm.trans_le (mk_le_of_injective hi))
  let K := K₀ ∪ KH m ∪ KT
  obtain ⟨hK,hKsize⟩ := merge_reserve (K₁ := KH m) (K₂ := KT) hν.aleph0_le reserve hK₀
    (le_of_lt_succ (hKHsmall m)) hKT.le
  have hjK : rows (y,j) ∉ K := by
    intro h
    rcases h with (h | h) | h
    · exact hy j (Or.inl h)
    · exact hy j (Or.inr (mem_iUnion.2 ⟨m,h⟩))
    · exact hj h
  have hPool : succ ν < #({e : A | S ⊆ F e} : Set A) := by
    have hJne : Nonempty J := Cardinal.mk_ne_zero_iff.1 (hJ.symm ▸ ne_of_gt (aleph0_pos.trans_le hΛ))
    let d := hJne.some
    let f (z : Y) : {e : A | S ⊆ F e} := ⟨rows (z,d),hrows z d⟩
    have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst
      (rows.injective (congrArg Subtype.val e))
    exact hY.trans_le (mk_le_of_injective hi)
  obtain ⟨HH,hh⟩ := supported_retained_name hν hK (supported_mono (hKH m)
    (fun _ hz => Or.inl (Or.inr hz)))
  obtain ⟨TT,ht⟩ := supported_retained_name hν hK (supported_mono hTS (fun _ hz => Or.inr hz))
  apply bot_unique
  intro p hp
  have hpR : p ∈ roSet (⨆ ell : L, R j ell) := (hR j).symm ▸ roSet_top p
  obtain ⟨q,hqp,ell,hell⟩ := (roSet_iSup _ _).1 hpR p le_rfl
  let Γ := condition q
  have hΓR : Γ ≤ R j ell := (condition_le_iff _ _).2 hell
  let Z (b : S) := ⨆ rho : L, TT b rho ⊓ HH (ell,rho) ⟨true⟩
  have hZ (b : S) : retainedRO (Z b) = ⨆ rho : L, T b rho ⊓ host m ell rho := by
    change retainedRO (⨆ rho : L, TT b rho ⊓ HH (ell,rho) ⟨true⟩) = _
    rw [retainedRO_iSup hν hK]
    apply iSup_congr
    intro rho
    rw [retainedRO_inf,ht,hh]; rfl
  have hz : Γ ≤ (⨅ b : S, biimp (wordBit (rows (y,j)) b.val) (retainedRO (Z b))) := by
    apply le_iInf
    intro b
    rw [hZ b]
    apply partition_biimp _ _ _ _ (hT b)
    intro rho
    have hhyp := (roSet_iInf _ _).1 ((roSet_iInf _ _).1
      ((roSet_iInf _ _).1 ((roSet_iInf _ _).1 hp j) b) ell) rho
    have hΓ : Γ ≤ (R j ell ⊓ T b rho) ⇨
        biimp (wordBit (rows (y,j)) b.val) (host m ell rho) :=
      (condition_le_iff _ _).2 ((_ : LowerSet P).lower hqp hhyp)
    have hv := (le_inf (inf_le_left.trans hΓ)
      (le_inf (inf_le_left.trans hΓR) inf_le_right)).trans himp_inf_le
    exact hv
  have hbot := omitted_word_ro_zero hν hK hKsize hjK S hS (hrows y j) hPool Z
  have hz' : q ∈ roSet (⊥ : PosetRO P) := (condition_le_iff _ _).1 (hz.trans_eq hbot)
  exact (roSet_bot q hz').elim

end LockedRows


universe v

set_option warningAsError true

namespace EastonGround
open Set Order
variable {P : Type u} [Preorder P]

/-- The indexing universe of a Boolean existential can contain all
well-founded names. This is not a bounded list of syntactic witnesses. -/
theorem roSet_iSup_any {I : Type v} (D : I → PosetRO P) (p : P) :
    p ∈ roSet (⨆ i, D i) ↔ regularize (fun q => ∃ i, q ∈ roSet (D i)) p := by
  have hs : (⨆ i, D i) = Heyting.Regular.toRegular (⨆ i, ((D i : PosetRO P) : LowerSet P)) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      simpa only [Heyting.Regular.toRegular_coe] using
        Heyting.Regular.toRegular.monotone (le_iSup (fun j => ((D j : PosetRO P) : LowerSet P)) i)
    · exact ((Heyting.Regular.gi (α := LowerSet P)).gc _ _).2
        (iSup_le fun i => Heyting.Regular.coe_le_coe.2 (le_iSup D i))
  rw [hs]
  apply (lower_mem_double _ _).trans
  simp only [roSet,SetLike.mem_coe,LowerSet.mem_iSup_iff]

theorem condition_mono {p q : P} (h : q ≤ p) : condition q ≤ condition p :=
  (condition_le_iff _ _).2 ((lower_mem_double _ _).2
    (fun r hr => ⟨r,le_rfl,hr.trans h⟩))

theorem condition_choose {I : Type v} {D : I → PosetRO P} {p : P}
    (h : condition p ≤ ⨆ i, D i) : ∃ q ≤ p, ∃ i, condition q ≤ D i := by
  obtain ⟨q,hq,i,hi⟩ := (roSet_iSup_any _ _).1 ((condition_le_iff _ _).1 h) p le_rfl
  exact ⟨q,hq,i,(condition_le_iff _ _).2 hi⟩

end EastonGround

namespace EastonGround
open Cardinal Order Ordinal Set
theorem lowerBound_wellOrder {Q J : Type u} [Preorder Q] [LinearOrder J]
    [WellFoundedLT J] {c : Cardinal.{u}} (h : SparseSpectrum.ClosedBelow c Q)
    (hs : #J < c) (a : J → Q) (ha : Antitone a) : ∃ q : Q, ∀ i, q ≤ a i := by
  let e : (typeLT J).ToType ≃o J := Ordinal.ToType.mk.symm.trans (OrderIso.ofRelIsoLT (Ordinal.enum (α := J) (· < ·)))
  obtain ⟨q, hq⟩ := h (typeLT J) (by rw [show (typeLT J).card = #J from Ordinal.card_type _]; exact hs) (a ∘ e)
    (fun _ _ hle => ha (e.monotone hle))
  exact ⟨q, fun i => by simpa only [Function.comp_apply, OrderIso.apply_symm_apply] using hq (e.symm i)⟩

theorem lowerBound_below_wellOrder {Q J : Type u} [Preorder Q] [LinearOrder J]
    [WellFoundedLT J] {c : Cardinal.{u}} (h : SparseSpectrum.ClosedBelow c Q)
    (hs : #J < c) (a : J → Q) (ha : Antitone a) {base : Q} (hbase : ∀ i, a i ≤ base) :
    ∃ q : Q, q ≤ base ∧ ∀ i, q ≤ a i := by
  by_cases hne : Nonempty J
  · obtain ⟨i⟩ := hne
    obtain ⟨q, hq⟩ := lowerBound_wellOrder h hs a ha
    exact ⟨q, (hq i).trans (hbase i), hq⟩
  · exact ⟨base, le_rfl, fun i => (hne ⟨i⟩).elim⟩

/-- Genuine well-ordered recursion meets a small ground sequence of
downward open dense demands below one prescribed starting condition. -/
theorem meet_wellOrdered_dense {Q J : Type u} [Preorder Q] [LinearOrder J]
    [WellFoundedLT J] {c : Cardinal.{u}} (h : SparseSpectrum.ClosedBelow c Q)
    (hs : #J < c) (D : J → Q → Prop)
    (hd : ∀ i q, ∃ r ≤ q, D i r)
    (hop : ∀ i {q r}, r ≤ q → D i q → D i r) (base : Q) :
    ∃ q ≤ base, ∀ i, D i q := by
  classical
  let select (i : J) (a : ∀ j : J, j < i → Q) : Q :=
    if hb : ∃ q : Q, q ≤ base ∧ ∀ j (hj : j < i), q ≤ a j hj then
      Classical.choose (hd i (Classical.choose hb))
    else base
  let g : J → Q := wellFounded_lt.fix select
  have step (i : J) :
      g i = select i (fun j _ => g j) := wellFounded_lt.fix_eq select i
  have inv (i : J) : g i ≤ base ∧ D i (g i) ∧ ∀ j, j < i → g i ≤ g j := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have anti : Antitone (fun j : Set.Iio i => g j) := by
        intro a b hab
        change (a : J) ≤ b at hab
        rcases hab.eq_or_lt with he | hl
        · change g (b : J) ≤ g (a : J)
          rw [he]
        · exact (ih b b.property).2.2 a hl
      obtain ⟨q, hqbase, hq⟩ := lowerBound_below_wellOrder h
        ((mk_subtype_le _).trans_lt hs) (fun j : Set.Iio i => g j) anti
        (fun j => (ih j j.property).1)
      have H : ∃ q : Q, q ≤ base ∧ ∀ j (hj : j < i), q ≤ g j :=
        ⟨q, hqbase, fun j hj => hq ⟨j, hj⟩⟩
      rw [step]
      simp only [select, dite_eq_left H]
      have hh := Classical.choose_spec (hd i (Classical.choose H))
      exact ⟨hh.1.trans (Classical.choose_spec H).1, hh.2,
        fun j hj => hh.1.trans ((Classical.choose_spec H).2 j hj)⟩
  have hg : Antitone g := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (inv b).2.2 a hlt
  obtain ⟨q, hq, hqg⟩ := lowerBound_below_wellOrder h hs g hg (fun i => (inv i).1)
  exact ⟨q, hq, fun i => hop i (hqg i) (inv i).2.1⟩

/-- Small in the actual ground cardinal, without a preselected well-order. -/
theorem meet_small_dense {Q J : Type u} [Preorder Q] {c : Cardinal.{u}}
    (h : SparseSpectrum.ClosedBelow c Q) (hs : #J < c)
    (D : J → Q → Prop) (hd : ∀ i q, ∃ r ≤ q, D i r)
    (hop : ∀ i {q r}, r ≤ q → D i q → D i r) (base : Q) :
    ∃ q ≤ base, ∀ i, D i q := by
  classical
  let e := Classical.choice (Cardinal.eq.1 (mk_ord_toType (#J)))
  obtain ⟨q, hq, hD⟩ := meet_wellOrdered_dense h
    (by simpa only [mk_ord_toType] using hs) (fun i => D (e i))
    (fun i => hd (e i)) (fun i => hop (e i)) base
  exact ⟨q, hq, fun j => by simpa only [Equiv.apply_symm_apply] using hD (e.symm j)⟩

end EastonGround

namespace ShelahDensity
open Cardinal Order Ordinal Set
theorem below_closed {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : SparseSpectrum.ClosedBelow κ P) (p : P) :
    SparseSpectrum.ClosedBelow κ (Set.Iic p) := by
  intro o ho a ha
  obtain ⟨q, hqp, hqa⟩ := EastonGround.lowerBound_below_wellOrder h
    (by simpa only [Cardinal.mk_toType] using ho)
    (fun j => (a j).val) (fun _ _ hle => ha hle) (fun j => (a j).property)
  exact ⟨⟨q, hqp⟩, hqa⟩


end ShelahDensity

set_option warningAsError true

namespace EastonGround
open Set Order Ordinal Cardinal
variable {P I X : Type u} [Preorder P]

/-- An actual Boolean-valued function (specified on check indices)
has its whole short sequence decided below a stronger condition
of the genuinely closed ground order. This is a density theorem;
it neither assumes nor constructs a same-universe generic. -/
theorem ro_decide_short (c : Cardinal.{u}) (hc : SparseSpectrum.ClosedBelow c P)
    (hI : #I < c) (f : I → X → PosetRO P) (p : P)
    (hTot : ∀ i, condition p ≤ ⨆ x, f i x) :
    ∃ q ≤ p, ∃ a : I → X, ∀ i, condition q ≤ f i (a i) := by
  let D (i : I) (q : Iic p) := ∃ x, q.val ∈ roSet (f i x)
  have hD i (q : Iic p) : ∃ r ≤ q, D i r := by
    have hpos := hTot i (show q.val ∈ roSet (condition p) from
      (lower_mem_double (principalDown P p) q.val).2
        (fun r hr => ⟨r,le_rfl,hr.trans q.property⟩))
    obtain ⟨r,hr,x,hx⟩ := (roSet_iSup _ _).1 hpos q.val le_rfl
    exact ⟨⟨r,hr.trans q.property⟩,hr,x,hx⟩
  have hd i {r q : Iic p} (h : r ≤ q) : D i q → D i r := by
    rintro ⟨x,hx⟩
    exact ⟨x,(f i x : LowerSet P).lower h hx⟩
  obtain ⟨q,_,h⟩ := EastonGround.meet_small_dense (ShelahDensity.below_closed hc p) hI D hD
    (fun i _ _ h => hd i h) ⟨p,le_rfl⟩
  choose a ha using h
  exact ⟨q.val,q.property,a,fun i => (condition_le_iff _ _).2 (ha i)⟩

/-- Boolean antichains bound the actual supports of all possible
values of a name at each check index. If the index set is too short
and the ground target regular, no nonzero context forces cofinality. -/
theorem ro_no_short_cofinal {c m : Cardinal.{u}} (hm : m.IsRegular) (hcm : c ≤ m)
    (hI : #I < m) (cc : DeltaCount.ChainCondition c (@SparseNames.Compatible P _))
    (Γ : PosetRO P) (f : I → DeltaCount.Stage m → PosetRO P)
    (hUnique : ∀ i x y, x ≠ y → Disjoint (Γ ⊓ f i x) (Γ ⊓ f i y)) :
    (((⨅ b : DeltaCount.Stage m, ⨆ i : I, ⨆ x : Ioi b, Γ ⊓ f i x.val)) : PosetRO P) = ⊥ := by
  classical
  let V := DeltaCount.Stage m
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hm
  have hcof : Order.cof V = m := DeltaCount.stage_cof hm
  let D (i : I) := {x : V | Γ ⊓ f i x ≠ ⊥}
  have hsmall (i : I) : #(D i) < c := by
    let a (x : D i) := Γ ⊓ f i x.val
    have h₀ : ⊥ ∉ range a := fun ⟨x,hx⟩ => x.property hx
    have hinj : Function.Injective a := by
      intro x y he
      by_contra hn
      have h := hUnique i x.val y.val (fun eq => hn (Subtype.ext eq))
      change Disjoint (a x) (a y) at h
      rw [he] at h
      exact y.property (disjoint_self.1 h)
    have hdis : ∀ a' ∈ range a, ∀ b' ∈ range a, a' ≠ b' → Disjoint a' b' := by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
      exact hUnique i x.val y.val (fun eq => h (congrArg a (Subtype.ext eq)))
    exact (Cardinal.mk_range_eq a hinj).symm.trans_lt (ro_cc cc _ h₀ hdis)
  have hu : #(⋃ i, D i) < m :=
    (card_iUnion_lt_iff_forall_of_isRegular hm hI).2 (fun i => (hsmall i).trans_le hcm)
  obtain ⟨b,hb⟩ : BddAbove (⋃ i, D i) :=
    BddAbove.of_not_isCofinal (fun h => (hu.trans_eq hcof.symm).not_ge (cof_le h))
  apply bot_unique
  refine (iInf_le _ b).trans ?_
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  apply le_of_eq
  by_contra hn
  exact x.property.not_ge (hb (mem_iUnion.2 ⟨i,hn⟩))

end EastonGround


namespace LockedRows
open Cardinal Order Ordinal Set EastonGround
variable {A B : Type u} {c : Cardinal.{u}}

theorem row_closedBelow (hc : c.IsRegular) : SparseSpectrum.ClosedBelow c (Row A B c) := by
  intro o ho f hf
  have hd : DirectedBelow f := fun i j => ⟨max i j,hf (le_max_left _ _),hf (le_max_right _ _)⟩
  have ho' : #(o.ToType) < c := (mk_toType o).trans_lt ho
  exact ⟨rowUnion hc ho' f,rowUnion_stronger hc ho' hd⟩

theorem thinning_closedBelow (hc : c.IsRegular) (F : A → Set B) :
    SparseSpectrum.ClosedBelow c (Thinning F c) := by
  intro o ho f hf
  have hd : DirectedBelow (fun i => (f i).val) :=
    fun i j => ⟨max i j,hf (le_max_left _ _),hf (le_max_right _ _)⟩
  have ho' : #(o.ToType) < c := (mk_toType o).trans_lt ho
  exact ⟨thinningUnion hc ho' f,(thinningUnion_greatest_lower hc ho' hd).1⟩

theorem top_ro_decide_ordinal_bank {ν : Cardinal.{u}} (hν : ν.IsRegular) {I : Type u}
    (hI : #I ≤ ν)
    (f : I → B → PosetRO (TopRows A ν)) (p : TopRows A ν)
    (hTot : ∀ i, condition p ≤ ⨆ x, f i x) :
    ∃ q ≤ p, ∃ a : I → B, ∀ i, condition q ≤ f i (a i) :=
  ro_decide_short (succ ν) (row_closedBelow (isRegular_succ hν.aleph0_le))
    (hI.trans_lt (lt_succ ν)) f p hTot

end LockedRows


set_option warningAsError true

namespace EastonGround
open Set Cardinal Ordinal Order
variable {P Q I X : Type u} [Preorder P] [Preorder Q]

def CofEvent {P J V : Type u} [Preorder P] [Preorder V]
    (F : J → V → PosetRO P) : PosetRO P :=
  ⨅ b : V, ⨆ j : J, ⨆ v : Ioi b, F j v.val

def Protects (P V : Type u) [Preorder P] [Preorder V] (ρ : Cardinal.{u}) : Prop :=
  ∀ (J : Type u), #J ≤ ρ → ∀ F : J → V → PosetRO P,
    (∀ j, (⨆ v, F j v) = ⊤) →
    (∀ j x y, x ≠ y → Disjoint (F j x) (F j y)) →
    CofEvent F = ⊥

theorem Protects.of_cc {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ)
    (hcc : DeltaCount.ChainCondition ψ (@SparseNames.Compatible P _)) :
    Protects P (DeltaCount.Stage ψ) ρ := by
  intro J hJ F _ hu
  have h := ro_no_short_cofinal hψ le_rfl (hJ.trans_lt hρψ) hcc (⊤ : PosetRO P)
    F (by simpa only [top_inf_eq] using hu)
  simpa only [CofEvent,top_inf_eq] using h

theorem Protects.mono {V : Type u} [Preorder V] {ρ τ : Cardinal.{u}}
    (h : Protects P V τ) (hr : ρ ≤ τ) : Protects P V ρ :=
  fun J hj F ht hu => h J (hj.trans hr) F ht hu

theorem totalize_partial {D : Type u} [CompleteBooleanAlgebra D]
    {I : Type u} (d : I) (f : I → D)
    (hDisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ g : I → D, (⨆ i, g i) = ⊤ ∧ (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧
      ∀ i, f i ≤ g i := by
  classical
  let U := ⨆ i, f i
  let g (i : I) := f i ⊔ if i = d then Uᶜ else ⊥
  have hg i : f i ≤ g i := le_sup_left
  refine ⟨g,top_unique ?_,?_,hg⟩
  · have hU : U ≤ ⨆ i, g i := iSup_le (fun i => (hg i).trans (le_iSup _ i))
    have hd : Uᶜ ≤ ⨆ i, g i := (show Uᶜ ≤ g d by
      unfold g; rw [ite_eq_left rfl]; exact le_sup_right).trans (le_iSup _ d)
    simpa only [sup_compl_eq_top] using (sup_le hU hd)
  · intro i j hn
    have hfU (k : I) : Disjoint (f k) Uᶜ :=
      le_compl_iff_disjoint_right.1 (by rw [compl_compl]; exact le_iSup _ k)
    by_cases hi : i = d
    · have hj : j ≠ d := fun hj => hn (hi.trans hj.symm)
      unfold g
      rw [ite_eq_left hi,ite_eq_right hj,sup_bot_eq,disjoint_sup_left]
      exact ⟨hDisj _ _ hn,(hfU _).symm⟩
    · by_cases hj : j = d
      · unfold g
        rw [ite_eq_right hi,ite_eq_left hj,sup_bot_eq,disjoint_sup_right]
        exact ⟨hDisj _ _ hn,hfU _⟩
      · unfold g
        rw [ite_eq_right hi,ite_eq_right hj,sup_bot_eq,sup_bot_eq]
        exact hDisj _ _ hn

def rightSlice (U : PosetRO (P × Q)) (p : P) : LowerSet Q :=
  ⟨{q | (p,q) ∈ roSet U},fun _ _ h => (U : LowerSet (P × Q)).lower ⟨le_rfl,h⟩⟩

def rightRead (U : PosetRO (P × Q)) (p : P) : PosetRO Q :=
  Heyting.Regular.toRegular (rightSlice U p)

theorem rightRead_pos {U : PosetRO (P × Q)} {p : P} {q : Q}
    (h : (p,q) ∈ roSet U) : q ∈ roSet (rightRead U p) :=
  (lower_mem_double _ _).2 (fun r hr => ⟨r,le_rfl,(U : LowerSet (P × Q)).lower
    (show (p,r) ≤ (p,q) from ⟨le_rfl,hr⟩) h⟩)

theorem rightRead_disjoint {U V : PosetRO (P × Q)} (p : P) (h : Disjoint U V) :
    Disjoint (rightRead U p) (rightRead V p) := by
  apply disjoint_iff_inf_le.2
  intro q hq
  obtain ⟨ha,hb⟩ := (roSet_inf _ _ _).1 hq
  obtain ⟨r,hr,hrU⟩ := (lower_mem_double _ _).1 ha q le_rfl
  obtain ⟨s,hs,hsV⟩ := (lower_mem_double _ _).1 hb r hr
  have hsU := (U : LowerSet (P × Q)).lower (show (p,s) ≤ (p,r) from ⟨le_rfl,hs⟩) hrU
  have hh := (roSet_inf U V (p,s)).2 ⟨hsU,hsV⟩
  rw [(disjoint_iff_inf_le.1 h).antisymm bot_le] at hh
  exact (roSet_bot _ hh).elim

/-- Actual small forcing over any factor already protecting this
regular target. A product name yields a single right-factor name
indexed by its old lookup indices × all small head conditions.
This does not assume cardinal arithmetic in an extension. -/
theorem Protects.small_left {V : Type u} [Preorder V] [Nonempty V]
    {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hP : #P ≤ ρ)
    (hQ : Protects Q V ρ) : Protects (P × Q) V ρ := by
  classical
  intro J hJ F _ hFU
  let d : V := Classical.choice inferInstance
  have all (j : J × P) := totalize_partial d (fun x => rightRead (F j.1 x) j.2)
    (fun x y h => rightRead_disjoint j.2 (hFU j.1 x y h))
  choose G hT hU hG using all
  have hFlat : #(J × P) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_max _ _).trans (max_le (max_le hJ hP) hρ)
  have hbot := hQ (J × P) hFlat G hT hU
  apply bot_unique
  rintro ⟨p,q⟩ h
  have hq : q ∈ roSet (CofEvent G) := by
    apply (roSet_iInf _ _).2
    intro b
    apply (roSet_iSup _ _).2
    intro r hr
    let B : PosetRO (P × Q) := ⨆ j : J, ⨆ x : Ioi b, F j x.val
    have hh : (p,r) ∈ roSet B := (B : LowerSet (P × Q)).lower
      (show (p,r) ≤ (p,q) from ⟨le_rfl,hr⟩) ((roSet_iInf _ _).1 h b)
    obtain ⟨v,hv,j,hvJ⟩ := (roSet_iSup _ _).1 hh (p,r) le_rfl
    obtain ⟨s,hs,x,hx⟩ := (roSet_iSup _ _).1 hvJ v le_rfl
    have hm : s.2 ∈ roSet (G (j,s.1) x.val) := hG _ _ (rightRead_pos hx)
    have hm' : s.2 ∈ roSet (⨆ x : Ioi b, G (j,s.1) x.val) :=
      (condition_le_iff _ _).1 (((condition_le_iff _ _).2 hm).trans
        (le_iSup (fun u : Ioi b => G (j,s.1) u.val) x))
    exact ⟨s.2,hs.2.trans hv.2,(j,s.1),hm'⟩
  rw [hbot] at hq
  exact (roSet_bot q hq).elim

/-- Cofinality is inherited through one literal dense head capture,
without comparing the tail with a closure notion after forcing. -/
theorem Protects.of_head_capture {V : Type u} [Preorder V] {ρ : Cardinal.{u}}
    (hP : Protects P V ρ)
    (hCapture : ∀ (J : Type u), #J ≤ ρ → ∀ F : J → V → PosetRO (P × Q),
      (∀ j, (⨆ x, F j x) = ⊤) →
      (∀ j x y, x ≠ y → Disjoint (F j x) (F j y)) →
      ∀ q₀ : Q, ∃ q ≤ q₀, ∃ H : J → V → PosetRO P,
        (∀ j, (⨆ x, H j x) = ⊤) ∧
        (∀ j x y, x ≠ y → Disjoint (H j x) (H j y)) ∧
        ∀ j x p r, r ≤ q → ((p,r) ∈ roSet (F j x) ↔ p ∈ roSet (H j x))) :
    Protects (P × Q) V ρ := by
  intro J hJ F ht hu
  apply bot_unique
  rintro ⟨p,q₀⟩ hp
  obtain ⟨q,hq,H,hT,hU,hRead⟩ := hCapture J hJ F ht hu q₀
  have hbot := hP J hJ H hT hU
  have hcof : p ∈ roSet (CofEvent H) := by
    apply (roSet_iInf _ _).2
    intro b
    apply (roSet_iSup _ _).2
    intro r hr
    let B : PosetRO (P × Q) := ⨆ j : J, ⨆ x : Ioi b, F j x.val
    have hb : (r,q) ∈ roSet B := (B : LowerSet (P × Q)).lower
      (show (r,q) ≤ (p,q₀) from ⟨hr,hq⟩) ((roSet_iInf _ _).1 hp b)
    obtain ⟨v,hv,j,hvJ⟩ := (roSet_iSup _ _).1 hb (r,q) le_rfl
    obtain ⟨s,hs,x,hx⟩ := (roSet_iSup _ _).1 hvJ v le_rfl
    have hm : s.1 ∈ roSet (H j x.val) := (hRead j x.val s.1 s.2 (hs.2.trans hv.2)).1 hx
    exact ⟨s.1,hs.1.trans hv.1,j,(condition_le_iff _ _).1
      (((condition_le_iff _ _).2 hm).trans (le_iSup (fun u : Ioi b => H j u.val) x))⟩
  rw [hbot] at hcof
  exact (roSet_bot p hcof).elim

end EastonGround

namespace EastonGround
open Cardinal Order Set
def Captures {P Q J : Type u} [Preorder P] (R : J → P → Q → Prop) (q : Q) : Prop :=
  ∀ i p, ∃ p' ≤ p, R i p' q

/-- Easton's dense-demand construction in the actual small-head case needed
by 17.7.2. The joint refinement property is an interface for the forcing
theorem's interpretation of a name for a dense open subset of the tail.
It does not presume the name already has a ground dense-open reading. -/
theorem small_head_capture_dense {P Q J : Type u} [Preorder P] [Preorder Q]
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hq : SparseSpectrum.ClosedBelow c Q)
    (hP : #P < c) (hJ : #J < c) (R : J → P → Q → Prop)
    (hjoint : ∀ i p q, ∃ p' ≤ p, ∃ q' ≤ q, R i p' q')
    (hdown : ∀ i p {q q'}, q' ≤ q → R i p q → R i p q')
    (base : Q) :
    ∃ q ≤ base, Captures R q := by
  have hprod : #(J × P) < c := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt hc hJ hP
  obtain ⟨q, hq₀, hqR⟩ := meet_small_dense hq hprod
    (fun ip q => ∃ p' ≤ ip.2, R ip.1 p' q)
    (fun ip q => by
      obtain ⟨p', hp', q', hq', hr⟩ := hjoint ip.1 ip.2 q
      exact ⟨q', hq', p', hp', hr⟩)
    (fun ip _ _ hr => by
      rintro ⟨p', hp', hpR⟩
      exact ⟨p', hp', hdown ip.1 p' hr hpR⟩) base
  exact ⟨q, hq₀, fun i p => hqR (i, p)⟩

theorem scale_full_tail_capture {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : SparseSpectrum.Index κ) {J : Type u} (hJ : #J < A.ν i)
    (R : J → ((j : Set.Iio i) → Q j) → ((j : Set.Ici i) → Q j) → Prop)
    (hjoint : ∀ a p q, ∃ p' ≤ p, ∃ q' ≤ q, R a p' q')
    (hdown : ∀ a p {q q'}, q' ≤ q → R a p q → R a p q')
    (base : (j : Set.Ici i) → Q j) :
    ∃ q ≤ base, Captures R q := by
  let tail := A.tail_closed_dense Q D hdense hclosed i
  let raw : ((j : Set.Ici i) → Subtype (D j)) → ((j : Set.Ici i) → Q j) :=
    fun f j => (f j).val
  obtain ⟨q₀, h₀⟩ := tail.2 base
  obtain ⟨q, hq, hcap⟩ := small_head_capture_dense (A.regular i).aleph0_le tail.1
    ((A.product_bounds hκ Q hsize hGCH).1 i) hJ (fun a p f => R a p (raw f))
    (fun a p f => by
      obtain ⟨p', hp', r', hr', hR⟩ := hjoint a p (raw f)
      obtain ⟨f', hf'⟩ := tail.2 r'
      exact ⟨p', hp', f', fun j => (hf' j).trans (hr' j), hdown a p' hf' hR⟩)
    (fun a p _ _ h => hdown a p (fun j => h j)) q₀
  exact ⟨raw q, fun j => (show raw q j ≤ raw q₀ j from hq j).trans (h₀ j), hcap⟩

end EastonGround
namespace SparseNames
open Cardinal Order Set
structure DecisionTable (P Q J X : Type u) [Preorder P] [Preorder Q] where
  holds : J → P → Q → X → Prop
  decide : ∀ i p q, ∃ p' ≤ p, ∃ q' ≤ q, ∃ x, holds i p' q' x
  persist : ∀ i {p p' q q' x}, p' ≤ p → q' ≤ q → holds i p q x → holds i p' q' x
  unique : ∀ i p q {x y}, holds i p q x → holds i p q y → x = y

abbrev HeadDecides {P Q J X : Type u} [Preorder P] [Preorder Q]
    (N : DecisionTable P Q J X) (q : Q) : Prop :=
  ∀ i p, ∃ p' ≤ p, ∃ x, N.holds i p' q x

/-- After passing to a dense supply of original tail conditions, every
coordinate can already be read from the head. This uses named decisions
and joint refinement, not closure in the head extension. -/
theorem head_decisions_dense {P Q J X : Type u} [Preorder P] [Preorder Q]
    {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hQ : SparseSpectrum.ClosedBelow ν Q)
    (hP : #P < ν) (hJ : #J < ν) (N : DecisionTable P Q J X) (base : Q) :
    ∃ q ≤ base, HeadDecides N q :=
  EastonGround.small_head_capture_dense hν hQ hP hJ (fun i p q => ∃ x, N.holds i p q x)
    N.decide (fun i _ _ _ h => by
      rintro ⟨x, hx⟩
      exact ⟨x, N.persist i le_rfl h hx⟩) base

theorem actual_cut_head_decisions_dense {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : SparseSpectrum.Index κ) {J X : Type u} (hJ : #J < A.ν i)
    (N : DecisionTable ((j : Set.Iio i) → Q j) ((j : Set.Ici i) → Q j) J X)
    (base : (j : Set.Ici i) → Q j) :
    ∃ q ≤ base, HeadDecides N q :=
  EastonGround.scale_full_tail_capture hκ A Q D hdense hclosed hsize gch i hJ
    (fun a p q => ∃ x, N.holds a p q x) N.decide
    (fun a _ _ _ h => by rintro ⟨x, hx⟩; exact ⟨x, N.persist a le_rfl h hx⟩) base


end SparseNames

set_option warningAsError true

namespace EastonGround
open Cardinal Order Ordinal Set
variable {P Q J X : Type u} [Preorder P] [Preorder Q]

def roDecisionTable (F : J → X → PosetRO (P × Q))
    (ht : ∀ i, (⨆ x, F i x) = ⊤) (hu : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) :
    SparseNames.DecisionTable P Q J X where
  holds i p q x := (p,q) ∈ roSet (F i x)
  decide i p q := by
    have h : (p,q) ∈ roSet (⨆ x, F i x) := (ht i).symm ▸ roSet_top (p,q)
    obtain ⟨⟨p',q'⟩,h',x,hm⟩ := (roSet_iSup _ _).1 h (p,q) le_rfl
    exact ⟨p',h'.1,q',h'.2,x,hm⟩
  persist i {_ _ _ _ x} hp hq h := (F i x : LowerSet (P × Q)).lower ⟨hp,hq⟩ h
  unique i p q {x y} h₁ h₂ := by
    by_contra hn
    have hd := hu i _ _ hn
    have hh := (roSet_inf _ _ (p,q)).2 ⟨h₁,h₂⟩
    rw [disjoint_iff.1 hd] at hh
    exact roSet_bot (p,q) hh

def roHeadLower (F : J → X → PosetRO (P × Q)) (q : Q) (i : J) (x : X) :
    LowerSet P :=
  ⟨{p : P | (p,q) ∈ roSet (F i x)},
    fun a b h hp => (F i x : LowerSet (P × Q)).lower
      (show (b,q) ≤ (a,q) from ⟨h,le_rfl⟩) hp⟩

def roHeadFreeze (F : J → X → PosetRO (P × Q)) (q : Q) (i : J) (x : X) :
    PosetRO P :=
  Heyting.Regular.toRegular (roHeadLower F q i x)

theorem roHeadFreeze_exact (F : J → X → PosetRO (P × Q))
    (ht : ∀ i, (⨆ x, F i x) = ⊤) (hu : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y))
    (q : Q) (hread : SparseNames.HeadDecides (roDecisionTable F ht hu) q)
    (i : J) (x : X) (p : P) (r : Q) (hr : r ≤ q) :
    (p,r) ∈ roSet (F i x) ↔ p ∈ roSet (roHeadFreeze F q i x) := by
  have hEq : p ∈ roSet (roHeadFreeze F q i x) ↔
      regularize (fun v => (v,q) ∈ roSet (F i x)) p :=
    lower_mem_double (roHeadLower F q i x) p
  refine Iff.trans ?_ hEq.symm
  constructor
  · intro hp v hv
    obtain ⟨s,hs,y,hy⟩ := hread i v
    have h₁ : (s,r) ≤ (p,r) := ⟨hs.trans hv,le_rfl⟩
    have h₂ : (s,r) ≤ (s,q) := ⟨le_rfl,hr⟩
    have hxy : x = y := (roDecisionTable F ht hu).unique i s r
      ((F i x : LowerSet (P × Q)).lower h₁ hp)
      ((F i y : LowerSet (P × Q)).lower h₂ hy)
    exact ⟨s,hs,hxy.symm ▸ hy⟩
  · intro hp
    apply (regularize_roSet (F i x) (p,r)).1
    rintro ⟨v,s⟩ hvs
    obtain ⟨v',hv',h⟩ := hp v hvs.1
    have h₃ : (v',s) ≤ (v',q) := ⟨le_rfl,hvs.2.trans hr⟩
    exact ⟨(v',s),⟨hv',le_rfl⟩,(F i x : LowerSet (P × Q)).lower h₃ h⟩

theorem ro_headName_of_capture (F : J → X → PosetRO (P × Q))
    (ht : ∀ i, (⨆ x, F i x) = ⊤) (hu : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y))
    (q : Q) (hread : SparseNames.HeadDecides (roDecisionTable F ht hu) q) :
    ∃ H : J → X → PosetRO P,
      (∀ i, (⨆ x, H i x) = ⊤) ∧
      (∀ i x y, x ≠ y → Disjoint (H i x) (H i y)) ∧
      ∀ i x p r, r ≤ q → ((p,r) ∈ roSet (F i x) ↔ p ∈ roSet (H i x)) := by
  let H := roHeadFreeze F q
  have he i x p r hr : (p,r) ∈ roSet (F i x) ↔ p ∈ roSet (H i x) :=
    roHeadFreeze_exact F ht hu q hread i x p r hr
  refine ⟨H,?_,?_,he⟩
  · intro i
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,x,hx⟩ := hread i r
    exact ⟨s,hs,x,(he i x s q le_rfl).1 hx⟩
  · intro i x y hne
    apply disjoint_iff_inf_le.2
    intro p hp
    obtain ⟨hx,hy⟩ := (roSet_inf _ _ _).1 hp
    have hh := (roSet_inf _ _ (p,q)).2 ⟨(he i x p q le_rfl).2 hx,(he i y p q le_rfl).2 hy⟩
    rw [disjoint_iff.1 (hu i x y hne)] at hh
    exact (roSet_bot _ hh).elim

/-- Literal Easton pullback for complete-algebra names of short
sequences. The whole matrix, and not just separately realized
coordinates, is a head name below one ground tail condition. -/
theorem ro_short_product_head (hν : ℵ₀ ≤ ν) (hQ : SparseSpectrum.ClosedBelow ν Q)
    (hP : #P < ν) (hJ : #J < ν) (F : J → X → PosetRO (P × Q))
    (ht : ∀ i, (⨆ x, F i x) = ⊤) (hu : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y))
    (base : Q) :
    ∃ q ≤ base, ∃ H : J → X → PosetRO P,
      (∀ i, (⨆ x, H i x) = ⊤) ∧
      (∀ i x y, x ≠ y → Disjoint (H i x) (H i y)) ∧
      ∀ i x p r, r ≤ q → ((p,r) ∈ roSet (F i x) ↔ p ∈ roSet (H i x)) := by
  obtain ⟨q,hq,hread⟩ := SparseNames.head_decisions_dense hν hQ hP hJ (roDecisionTable F ht hu) base
  exact ⟨q,hq,ro_headName_of_capture F ht hu q hread⟩

/-- Full split at each of the printed sparse cuts, allowing only a
dense subtype of each original block to be ground-closed. -/
theorem ro_short_at_actual_cut {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : SparseSpectrum.Index κ) (hJ : #J < A.ν i) :
    let P₀ := (j : Set.Iio i) → Q j
    let Q₀ := (j : Set.Ici i) → Q j
    ∀ F : J → X → PosetRO (P₀ × Q₀),
    (∀ j, (⨆ x, F j x) = ⊤) → (∀ j x y, x ≠ y → Disjoint (F j x) (F j y)) →
    ∀ base : Q₀, ∃ q ≤ base, ∃ H : J → X → PosetRO P₀,
      (∀ j, (⨆ x, H j x) = ⊤) ∧
      (∀ j x y, x ≠ y → Disjoint (H j x) (H j y)) ∧
      ∀ j x p r, r ≤ q → ((p,r) ∈ roSet (F j x) ↔ p ∈ roSet (H j x)) := by
  intro P₀ Q₀ F ht hu base
  obtain ⟨q,hq,hread⟩ := SparseNames.actual_cut_head_decisions_dense hκ
    A Q D hdense hclosed hsize gch i hJ (roDecisionTable F ht hu) base
  exact ⟨q,hq,ro_headName_of_capture F ht hu q hread⟩

end EastonGround


namespace SparseNames
open Cardinal Order Ordinal Set
theorem cc_of_card_lt {P : Type u} [Preorder P] {c : Cardinal.{u}} (hp : #P < c) :
    DeltaCount.ChainCondition c (fun p q : P => ∃ r, r ≤ p ∧ r ≤ q) :=
  fun _ _ => (mk_subtype_le _).trans_lt hp

theorem cc_mono {P : Type u} [Preorder P] {a b : Cardinal.{u}}
    (h : DeltaCount.ChainCondition a (fun p q : P => ∃ r, r ≤ p ∧ r ≤ q))
    (hab : a ≤ b) :
    DeltaCount.ChainCondition b (fun p q : P => ∃ r, r ≤ p ∧ r ≤ q) :=
  fun S hS => (h S hS).trans_le hab

/-- Exact positive-limit-cut card estimate in a form directly applied to
possible names for new cofinal sequences. All the assumptions about
which case of the printed argument we are in are explicit. -/
theorem limit_cut_head_cc {κ θ : Cardinal.{u}}
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (i : SparseSpectrum.Index κ) (hne : Nonempty (Set.Iio i))
    (hnext : ∀ j : Set.Iio i, ∃ k : Set.Iio i, (j : SparseSpectrum.Index κ) < k)
    {ρ ψ : Cardinal.{u}} (hρ : Cardinal.IsRegular ρ) (hρψ : ρ < ψ)
    (hprev : ∀ j : Set.Iio i, A.ν j ≤ ρ) :
    DeltaCount.ChainCondition ψ
      (fun p q : (j : Set.Iio i) → Q j => ∃ r, r ≤ p ∧ r ≤ q) := by
  have hwidth : ∀ j, #(SparseSpectrum.Index κ) < A.ν j := by
    simpa only [SparseSpectrum.Index, mk_ord_toType] using A.width
  have hgap : ∀ {j k : SparseSpectrum.Index κ}, j < k → succ (succ (A.ν j)) < A.ν k :=
    SparseSpectrum.spacing_all_lt wellFounded_lt A.spacing
  exact cc_of_card_lt ((SparseSpectrum.regular_limit_head_small hsize
    (fun j => (A.regular j).aleph0_le) hwidth hgap gch i hne hnext hρ hprev).trans_lt hρψ)

/-- In the least-cut successor case, the head before the previous
block is too small to affect the target regular cofinality. This
does not assert that the last forcing block itself preserves it. -/
theorem previous_head_small_at_successor {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (j : SparseSpectrum.Index κ) {ρ ψ : Cardinal.{u}}
    (hprev : A.ν j ≤ ρ) (hρψ : ρ < ψ) :
    #((a : Set.Iio j) → Q a) < ψ :=
  (((A.product_bounds hκ Q hsize gch).1 j).trans_le hprev).trans hρψ

theorem index_noMax {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    NoMaxOrder (SparseSpectrum.Index κ) := by
  have hδ : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le))
  refine ⟨fun i => ?_⟩
  let a := Ordinal.ToType.toOrd i
  let b : Set.Iio κ.ord.cof.ord := ⟨succ a.val, (isSuccLimit_ord hδ).succ_lt a.property⟩
  have hb : a < b := (show a.val < succ a.val from lt_succ _)
  refine ⟨Ordinal.ToType.mk b, ?_⟩
  simpa only [a, Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using Ordinal.ToType.mk.strictMono hb


end SparseNames

set_option warningAsError true
set_option autoImplicit false

namespace EastonGround
open Set Order
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Pullback along a dense order embedding is a genuine isomorphism
of the regular-open completions, also for different universes.
No interpretation of generics is needed. -/
def densePull (e : P → Q) (he : ∀ p p', e p ≤ e p' ↔ p ≤ p')
    (hD : ∀ q, ∃ p, e p ≤ q) (D : PosetRO Q) : PosetRO P :=
  ⟨⟨{p | e p ∈ roSet D},fun _ _ h hp => (D : LowerSet Q).lower ((he _ _).2 h) hp⟩,by
    ext p
    apply (lower_mem_double _ _).trans
    change regularize (fun p' => e p' ∈ roSet D) p ↔ e p ∈ roSet D
    constructor
    · intro hp
      apply (regularize_roSet _ _).1
      intro q hq
      obtain ⟨p',hp'⟩ := hD q
      obtain ⟨p'',hp'',hpD⟩ := hp p' ((he _ _).1 (hp'.trans hq))
      exact ⟨e p'',((he _ _).2 hp'').trans hp',hpD⟩
    · intro hp p' hp'
      exact ⟨p',le_rfl,(D : LowerSet Q).lower ((he _ _).2 hp') hp⟩⟩

theorem densePull_order (e : P → Q) (he : ∀ p p', e p ≤ e p' ↔ p ≤ p')
    (hD : ∀ q, ∃ p, e p ≤ q) (U V : PosetRO Q) :
    densePull e he hD U ≤ densePull e he hD V ↔ U ≤ V := by
  constructor
  · intro h q hq
    apply (regularize_roSet _ _).1
    intro r hr
    obtain ⟨p,hp⟩ := hD r
    exact ⟨e p,hp,h ((U : LowerSet Q).lower (hp.trans hr) hq)⟩
  · intro h p hp
    exact h hp

def densePush (e : P → Q) (U : PosetRO P) : PosetRO Q :=
  Heyting.Regular.toRegular ⟨{q | ∃ p ∈ roSet U, q ≤ e p},
    fun _ _ h ⟨p,hp,hq⟩ => ⟨p,hp,h.trans hq⟩⟩

theorem densePull_push (e : P → Q) (he : ∀ p p', e p ≤ e p' ↔ p ≤ p')
    (hD : ∀ q, ∃ p, e p ≤ q) (U : PosetRO P) :
    densePull e he hD (densePush e U) = U := by
  apply Heyting.Regular.coe_injective
  ext p
  change e p ∈ roSet (densePush e U) ↔ p ∈ roSet U
  rw [show e p ∈ roSet (densePush e U) ↔
    regularize (fun q => ∃ q' ∈ roSet U, q ≤ e q') (e p) from lower_mem_double _ _]
  constructor
  · intro h
    apply (regularize_roSet _ _).1
    intro q hq
    obtain ⟨r,hr,q',hq',hre⟩ := h (e q) ((he _ _).2 hq)
    obtain ⟨s,hs⟩ := hD r
    exact ⟨s,(he _ _).1 (hs.trans hr),(U : LowerSet P).lower ((he _ _).1 (hs.trans hre)) hq'⟩
  · intro hp r hr
    exact ⟨r,le_rfl,p,hp,hr⟩

def denseROIso (e : P → Q) (he : ∀ p p', e p ≤ e p' ↔ p ≤ p')
    (hD : ∀ q, ∃ p, e p ≤ q) : PosetRO Q ≃o PosetRO P where
  toFun := densePull e he hD
  invFun := densePush e
  left_inv U := le_antisymm
    ((densePull_order e he hD _ _).1 (by rw [densePull_push]))
    ((densePull_order e he hD _ _).1 (by rw [densePull_push]))
  right_inv := densePull_push e he hD
  map_rel_iff' := densePull_order e he hD _ _

end EastonGround


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Top" => TopRows A ν
local notation "Lower" => Row A V ν
def CoversLower (p : Top) (l : Lower) : Prop := ∀ a, l.value a ⊆ p.value a

abbrev CoherentRows (A : Type u) (ν : Cardinal.{u}) :=
  {qp : TopRows A ν × Row A (DeltaCount.Stage (succ ν)) ν // CoversLower qp.1 qp.2}

noncomputable instance : PartialOrder (CoherentRows A ν) :=
  inferInstanceAs (PartialOrder {qp : Top × Lower // CoversLower qp.1 qp.2})

theorem coherent_project_complete (q : CoherentRows A ν) (p : Top)
    (hp : p ≤ q.val.1) : ∃ q' : CoherentRows A ν, q' ≤ q ∧ q'.val.1 = p ∧ q'.val.2 = q.val.2 := by
  let r : CoherentRows A ν := ⟨(p,q.val.2),fun a => (q.property a).trans (value_mono hp a)⟩
  exact ⟨r,⟨hp,le_rfl⟩,rfl,rfl⟩


end LockedRows

set_option warningAsError true
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {A B : Type u} {c ν : Cardinal.{u}}

theorem joinRaw_le_from_bound (hc : ℵ₀ ≤ c) {p q r : Row A B c}
    (hp : r ≤ p) (hq : r ≤ q) :
    joinRaw hc p q ≤ p ∧ joinRaw hc p q ≤ q := by
  have hsub (a : A) : (joinRaw hc p q).value a ⊆ r.value a :=
    union_subset (value_mono hp a) (value_mono hq a)
  constructor
  · refine ⟨subset_union_left,fun _ => subset_union_left,fun a ha b hb hne => ?_⟩
    refine Subset.antisymm ?_ (inter_subset_inter subset_union_left subset_union_left)
    rw [← lock hp ha hb hne]
    exact inter_subset_inter (hsub a) (hsub b)
  · refine ⟨subset_union_right,fun _ => subset_union_right,fun a ha b hb hne => ?_⟩
    refine Subset.antisymm ?_ (inter_subset_inter subset_union_right subset_union_right)
    rw [← lock hq ha hb hne]
    exact inter_subset_inter (hsub a) (hsub b)

/-- A single current top can merge raw compatible lower data from
earlier times. The common raw extension may contain extra points;
none of them are needed, and no eligibility assumption on them is
made. -/
theorem coherent_common_below (hc : ℵ₀ ≤ ν) (p q : CoherentRows A ν)
    (ht : p.val.1 ≤ q.val.1)
    (h : SparseNames.Compatible p.val.2 q.val.2) :
    ∃ r : CoherentRows A ν, r ≤ p ∧ r ≤ q := by
  obtain ⟨l,hlp,hlq⟩ := h
  let s := joinRaw hc p.val.2 q.val.2
  let r : CoherentRows A ν := ⟨(p.val.1,s),fun a =>
    union_subset (p.property a) ((q.property a).trans (value_mono ht a))⟩
  have hb := joinRaw_le_from_bound hc hlp hlq
  exact ⟨r,⟨le_rfl,hb.1⟩,⟨ht,hb.2⟩⟩

/-- If the directed history does not yet occupy a particular pair
then its union cannot contain a single common payload point. This
allows the actual top chain, of length exactly ν⁺ and not assumed
generic, to witness the lower chain condition. -/
theorem union_inter_size_without_occupancy {J : Type u} {f : J → Row A B c}
    (hd : DirectedBelow f) (a b : A) (hne : a ≠ b) (hc : 0 < c) :
    #(↑((⋃ j, (f j).value a) ∩ (⋃ j, (f j).value b)) : Type u) < c := by
  classical
  by_cases hp : ∃ j, a ∈ (f j).dom ∧ b ∈ (f j).dom
  · obtain ⟨j,ha,hb⟩ := hp
    rw [union_inter_of_directed hd j ha hb hne]
    exact (mk_le_mk_of_subset inter_subset_left).trans_lt ((f j).value_small a)
  · have he : (⋃ j, (f j).value a) ∩ (⋃ j, (f j).value b) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.1 hx.1
      obtain ⟨k,hk⟩ := mem_iUnion.1 hx.2
      obtain ⟨l,hlj,hlk⟩ := hd j k
      apply hp
      refine ⟨l,?_,?_⟩
      · by_contra ha
        exact notMem_empty x ((f l).off_dom a ha ▸ value_mono hlj a hj)
      · by_contra hb
        exact notMem_empty x ((f l).off_dom b hb ▸ value_mono hlk b hk)
    rwa [he,Cardinal.mk_eq_zero (↑(∅ : Set B) : Type u)]

/-- Actual ν⁺-long antitone top histories cannot carry pairwise
incompatible lower rows. The proof uses only the original locked
rows, with no transfer to a top generic extension. -/
theorem coherent_descending_top_cc (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (f : DeltaCount.Stage (succ ν) → CoherentRows A ν)
    (hf : Antitone (fun i => (f i).val.1)) :
    ∃ i j, i ≠ j ∧ SparseNames.Compatible (f i).val.2 (f j).val.2 := by
  let t (i : DeltaCount.Stage (succ ν)) := (f i).val.1
  let F (a : A) := ⋃ j, (t j).value a
  have ht : DirectedBelow t := fun i j => ⟨max i j,hf (le_max_left _ _),hf (le_max_right _ _)⟩
  have hF (a b : A) (h : a ≠ b) : #(↑(F a ∩ F b) : Type u) ≤ ν := by
    apply lt_succ_iff.1
    exact union_inter_size_without_occupancy ht a b h (zero_le.trans_lt (lt_succ ν))
  let g (i : DeltaCount.Stage (succ ν)) : Thinning F ν :=
    ⟨(f i).val.2,fun a => ((f i).property a).trans (subset_iUnion (fun j => (t j).value a) i)⟩
  obtain ⟨i,j,hij,r,hri,hrj⟩ := thinning_chain_condition hν hpow hF g
  exact ⟨i,j,hij,r.val,hri,hrj⟩

end LockedRows

set_option warningAsError true

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround

variable {A X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν

def putTop (p : Q) (t : Top) (ht : t ≤ p.val.1) : Q :=
  ⟨(t,p.val.2),fun a => (p.property a).trans (value_mono ht a)⟩

theorem putTop_le (p : Q) (t : Top) (ht : t ≤ p.val.1) : putTop p t ht ≤ p :=
  ⟨ht,le_rfl⟩

theorem putTop_mono (p : Q) {s t : Top} (hs : s ≤ p.val.1) (ht : t ≤ p.val.1)
    (h : s ≤ t) : putTop p s hs ≤ putTop p t ht := ⟨h,le_rfl⟩

/-- A single ground top strengthening and fewer than ν⁺ possible
values capture an arbitrary ordinal-valued Boolean name. We do not
assume a top-generic filter: an unsuccessful search would give an
actual ν⁺-long descending top history with incompatible lower rows. -/
theorem coherent_small_decision_bank (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (p : Q) (N : X → PosetRO Q) (htot : condition p ≤ ⨆ x, N x) :
    ∃ (t : Top) (ht : t ≤ p.val.1) (S : Set X), #S < succ ν ∧
      ∀ r ≤ putTop p t ht, ∃ s ≤ r, ∃ x ∈ S, condition s ≤ N x := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  obtain ⟨p₀,hp₀,x₀,hx₀⟩ := condition_choose htot
  by_contra hNo
  have hFail (t : Top) (ht : t ≤ p.val.1) (S : Set X) (hs : #S < τ) :
      ∃ r ≤ putTop p t ht, ∀ s ≤ r, ∀ x ∈ S, ¬ condition s ≤ N x := by
    by_contra! h
    exact hNo ⟨t,ht,S,hs,h⟩
  let Req (i : V) (g : ∀ j : V, j < i → Q × X) (w : Q × X) : Prop :=
    w.1 ≤ p ∧ condition w.1 ≤ N w.2 ∧ ∀ j (hj : j < i),
      w.1.val.1 ≤ (g j hj).1.val.1 ∧ ¬ SparseNames.Compatible w.1.val.2 (g j hj).1.val.2
  let make (i : V) (g : ∀ j : V, j < i → Q × X) : Q × X :=
    if h : ∃ w, Req i g w then h.choose else (p₀,x₀)
  let f : V → Q × X := wellFounded_lt.fix make
  have hf (i : V) : f i = make i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have good (i : V) : Req i (fun j _ => f j) (f i) := by
    refine (wellFounded_lt (α := V)).induction (C := fun a => Req a (fun j _ => f j) (f a)) i ?_
    intro i ih
    suffices he : ∃ w, Req i (fun j _ => f j) w by
      rw [hf i]
      dsimp only [make]
      rw [dite_eq_left he]
      exact he.choose_spec
    let topSeries (j : Iio i) := (f j.val).1.val.1
    have hAnti : Antitone topSeries := by
      intro j k hjk
      rcases hjk.lt_or_eq with h | h
      · exact ((ih k.val (mem_Iio.1 k.property)).2.2 j.val h).1
      · exact h ▸ le_rfl
    have hBase (j : Iio i) : topSeries j ≤ p.val.1 := (ih j.val (mem_Iio.1 j.property)).1.1
    obtain ⟨t,ht,hall⟩ := lowerBound_below_wellOrder (row_closedBelow hτ)
      (DeltaCount.stage_initial_small i) topSeries hAnti hBase
    let value (j : Iio i) := (f j.val).2
    let S := range value
    have hS : #S < τ := Cardinal.mk_range_le.trans_lt (DeltaCount.stage_initial_small i)
    obtain ⟨r,hr,hrFail⟩ := hFail t ht S hS
    have hrp := hr.trans (putTop_le p t ht)
    obtain ⟨s,hs,x,hx⟩ := condition_choose ((condition_mono hrp).trans htot)
    refine ⟨(s,x),hs.trans hrp,hx,?_⟩
    intro j hj
    have hst : s.val.1 ≤ t := hs.1.trans hr.1
    have hsj : s.val.1 ≤ (f j).1.val.1 := hst.trans (hall ⟨j,hj⟩)
    refine ⟨hsj,?_⟩
    intro hcomp
    obtain ⟨u,hus,huj⟩ := coherent_common_below hν.aleph0_le s (f j).1 hsj hcomp
    exact hrFail u (hus.trans hs) (f j).2 ⟨⟨j,hj⟩,rfl⟩
      ((condition_mono huj).trans (ih j hj).2.1)
  have hanti : Antitone (fun i => (f i).1.val.1) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact ((good j).2.2 i h).1
    · exact h ▸ le_rfl
  obtain ⟨i,j,hn,hc⟩ := coherent_descending_top_cc hν hpow (fun i => (f i).1) hanti
  rcases lt_or_gt_of_ne hn with h | h
  · exact ((good j).2.2 i h).2 (SparseNames.compatible_comm.1 hc)
  · exact ((good i).2.2 j h).2 hc

end LockedRows

set_option warningAsError true

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround

variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν

/-- Critical local preservation for the literal coherent preparation:
no ν-sequence of names is cofinal in the checked ν⁺. At this missing
cut the coherent order need not be ν⁺-cc or ν⁺-closed. This statement
uses its original two locked tiers and is not conditional on
interpretation inside a separately assumed top-generic model. -/
theorem coherent_preparation_middle_protection (hν : ν.IsRegular)
    (hpow : ν ^< ν ≤ ν) : Protects Q V ν := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hcof : Order.cof V = τ := DeltaCount.stage_cof hτ
  intro J hJ N htot hu
  have hsmallJ : #J < τ := hJ.trans_lt (lt_succ ν)
  apply bot_unique
  intro p hp
  let P := Iic p.val.1
  let Short (j : J) (t : P) : Prop :=
    ∃ S : Set V, #S < τ ∧ ∀ r ≤ putTop p t.val t.property,
      ∃ s ≤ r, ∃ x ∈ S, condition s ≤ N j x
  have hDense (j : J) (t : P) : ∃ s ≤ t, Short j s := by
    let r₀ := putTop p t.val t.property
    obtain ⟨s,hs,S,hS,hRead⟩ := coherent_small_decision_bank hν hpow r₀ (N j)
      (by rw [htot]; exact le_top)
    let s₀ : P := ⟨s,hs.trans t.property⟩
    refine ⟨s₀,hs,S,hS,?_⟩
    intro r hr
    exact hRead r hr
  have hOpen (j : J) (r s : P) (hrs : r ≤ s) : Short j s → Short j r := by
    rintro ⟨S,hS,hRead⟩
    exact ⟨S,hS,fun u hu => hRead u (hu.trans (putTop_mono p r.property s.property hrs))⟩
  obtain ⟨t,_,hT⟩ := meet_small_dense
    (ShelahDensity.below_closed (row_closedBelow hτ) p.val.1) hsmallJ Short hDense (fun j _ _ h => hOpen j _ _ h)
    ⟨p.val.1,mem_Iic.2 le_rfl⟩
  choose S hS hRead using hT
  have hU : #(↑(⋃ j, S j) : Type u) < τ :=
    (card_iUnion_lt_iff_forall_of_isRegular hτ hsmallJ).2 hS
  obtain ⟨b,hb⟩ : BddAbove (⋃ j, S j) :=
    BddAbove.of_not_isCofinal (fun h => (hU.trans_eq hcof.symm).not_ge (cof_le h))
  let q := putTop p t.val t.property
  let U : PosetRO Q := ⨆ j : J, ⨆ x : Ioi b, N j x.val
  have hqU : condition q ≤ U := (condition_le_iff _ _).2
    ((U : LowerSet Q).lower (putTop_le p t.val t.property) ((roSet_iInf _ _).1 hp b))
  obtain ⟨r,hr,j,hj⟩ := condition_choose hqU
  obtain ⟨s,hs,x,hx⟩ := condition_choose hj
  obtain ⟨z,hz,y,hy,hNy⟩ := hRead j s (hs.trans hr)
  have hNz := (condition_mono hz).trans hx
  have hne : x.val ≠ y := fun he => x.property.not_ge (he.symm ▸ hb (mem_iUnion.2 ⟨j,hy⟩))
  have hbot := (le_inf hNz hNy).trans (disjoint_iff_inf_le.1 (hu j _ _ hne))
  exact (roSet_bot z ((condition_le_iff _ _).1 hbot)).elim

theorem coherent_preparation_middle_protection_gch (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b) :
    Protects (CoherentRows A ν) (DeltaCount.Stage (succ ν)) ν :=
  coherent_preparation_middle_protection hν
    (DeltaCount.regular_small_power_of_local_gch hν hGCH).le

end LockedRows

set_option warningAsError true

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {A X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν
theorem coherent_small_decision_certificate (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (p : Q) (N : X → PosetRO Q) (htot : condition p ≤ ⨆ x, N x) :
    ∃ (t : Top) (ht : t ≤ p.val.1) (S : Set (Q × X)), #S < succ ν ∧
      (∀ w ∈ S, t ≤ w.1.val.1 ∧ condition w.1 ≤ N w.2) ∧
      ∀ r ≤ putTop p t ht, ∃ w ∈ S, SparseNames.Compatible r.val.2 w.1.val.2 := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  obtain ⟨p₀,hp₀,x₀,hx₀⟩ := condition_choose htot
  by_contra hNo
  have hFail (t : Top) (ht : t ≤ p.val.1) (S : Set (Q × X)) (hs : #S < τ)
      (hS : ∀ w ∈ S, t ≤ w.1.val.1 ∧ condition w.1 ≤ N w.2) :
      ∃ r ≤ putTop p t ht, ∀ w ∈ S, ¬ SparseNames.Compatible r.val.2 w.1.val.2 := by
    by_contra! h
    exact hNo ⟨t,ht,S,hs,hS,h⟩
  let Req (i : V) (g : ∀ j : V, j < i → Q × X) (w : Q × X) : Prop :=
    w.1 ≤ p ∧ condition w.1 ≤ N w.2 ∧ ∀ j (hj : j < i),
      w.1.val.1 ≤ (g j hj).1.val.1 ∧ ¬ SparseNames.Compatible w.1.val.2 (g j hj).1.val.2
  let make (i : V) (g : ∀ j : V, j < i → Q × X) : Q × X :=
    if h : ∃ w, Req i g w then h.choose else (p₀,x₀)
  let f : V → Q × X := wellFounded_lt.fix make
  have hf (i : V) : f i = make i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have good (i : V) : Req i (fun j _ => f j) (f i) := by
    refine (wellFounded_lt (α := V)).induction (C := fun a => Req a (fun j _ => f j) (f a)) i ?_
    intro i ih
    suffices he : ∃ w, Req i (fun j _ => f j) w by
      rw [hf i]
      dsimp only [make]
      rw [dite_eq_left he]
      exact he.choose_spec
    let topSeries (j : Iio i) := (f j.val).1.val.1
    have hAnti : Antitone topSeries := by
      intro j k hjk
      rcases hjk.lt_or_eq with h | h
      · exact ((ih k.val (mem_Iio.1 k.property)).2.2 j.val h).1
      · exact h ▸ le_rfl
    have hBase (j : Iio i) : topSeries j ≤ p.val.1 := (ih j.val (mem_Iio.1 j.property)).1.1
    obtain ⟨t,ht,hall⟩ := lowerBound_below_wellOrder (row_closedBelow hτ)
      (DeltaCount.stage_initial_small i) topSeries hAnti hBase
    let S := range (fun j : Iio i => f j.val)
    have hS : #S < τ := Cardinal.mk_range_le.trans_lt (DeltaCount.stage_initial_small i)
    have hCert (w : Q × X) (hw : w ∈ S) : t ≤ w.1.val.1 ∧ condition w.1 ≤ N w.2 := by
      obtain ⟨j,rfl⟩ := hw
      exact ⟨hall j,(ih j.val (mem_Iio.1 j.property)).2.1⟩
    obtain ⟨r,hr,hrFail⟩ := hFail t ht S hS hCert
    have hrp := hr.trans (putTop_le p t ht)
    obtain ⟨s,hs,x,hx⟩ := condition_choose ((condition_mono hrp).trans htot)
    refine ⟨(s,x),hs.trans hrp,hx,?_⟩
    intro j hj
    have hst : s.val.1 ≤ t := hs.1.trans hr.1
    have hsj : s.val.1 ≤ (f j).1.val.1 := hst.trans (hall ⟨j,hj⟩)
    refine ⟨hsj,?_⟩
    intro hcomp
    obtain ⟨u,h1,h2⟩ := hcomp
    exact hrFail (f j) ⟨⟨j,hj⟩,rfl⟩ ⟨u,h1.trans hs.2,h2⟩
  have hanti : Antitone (fun i => (f i).1.val.1) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact ((good j).2.2 i h).1
    · exact h ▸ le_rfl
  obtain ⟨i,j,hn,hc⟩ := coherent_descending_top_cc hν hpow (fun i => (f i).1) hanti
  rcases lt_or_gt_of_ne hn with h | h
  · exact ((good j).2.2 i h).2 (SparseNames.compatible_comm.1 hc)
  · exact ((good i).2.2 j h).2 hc

end LockedRows
namespace LockedRows
open Set Cardinal Ordinal Order
variable {A : Type u}
theorem payload_mono {B : Type u} {κ : Cardinal.{u}}
    {p q : Row A B κ} (h : q ≤ p) : payload p ⊆ payload q := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨a,value_mono h a ha⟩

end LockedRows

set_option warningAsError true
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν

def NamedClub.event {P L : Type u} [Preorder P] [LinearOrder L] (C : NamedClub P L)
    (x : L) : PosetRO P :=
  ⟨⟨{p | C.pos x p},fun _ _ h hp => C.down _ h hp⟩,
    by ext p; exact (lower_mem_double _ _).trans (C.regular _ _)⟩

/-- Apply the actual short top decision bank to a genuine club in
the combined two-tier forcing. This gives a bounded window above
the prescribed lower endpoint after strengthening ONLY the top.
Below that top, all coherent conditions may hit the window; no
chosen club point is asserted to be common to them. -/
theorem coherent_club_window (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (C : NamedClub Q V) (p : Q) (a : V) :
    ∃ (t : Top) (ht : t ≤ p.val.1) (b : V), a < b ∧
      ∀ r ≤ putTop p t ht, ∃ s ≤ r, ∃ x, a < x ∧ x ≤ b ∧ C.pos x s := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hcof : Order.cof V = τ := DeltaCount.stage_cof hτ
  let : Nonempty V := ⟨a⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hcof]; exact one_lt_aleph0.trans_le hτ.aleph0_le))
  let N (x : V) := if a < x then C.event x else ⊥
  have hN : (⨆ x, N x) = ⊤ := by
    apply top_unique
    intro r _
    apply (roSet_iSup _ _).2
    intro q hq
    obtain ⟨s,hs,x,hx,hC⟩ := C.unbounded a q
    refine ⟨s,hs,x,?_⟩
    change s ∈ roSet (if a < x then C.event x else ⊥)
    rw [ite_eq_left hx]
    exact hC
  obtain ⟨t,ht,S,hS,hRead⟩ := coherent_small_decision_bank hν hpow p N (hN.symm ▸ le_top)
  obtain ⟨b,hb⟩ : BddAbove S :=
    BddAbove.of_not_isCofinal (fun h => (hS.trans_eq hcof.symm).not_ge (cof_le h))
  obtain ⟨c,hc⟩ := exists_gt (max a b)
  refine ⟨t,ht,c,(le_max_left _ _).trans_lt hc,?_⟩
  intro r hr
  obtain ⟨s,hs,x,hx,hNx⟩ := hRead r hr
  have hax : a < x := by
    by_contra h
    have hn : N x = ⊥ := ite_eq_right h
    exact roSet_bot s ((condition_le_iff _ _).1 (hNx.trans_eq hn))
  refine ⟨s,hs,x,hax,(hb hx).trans ((le_max_right _ _).trans hc.le),?_⟩
  have hh := (condition_le_iff _ _).1 hNx
  change s ∈ roSet (if a < x then C.event x else ⊥) at hh
  rw [ite_eq_left hax] at hh
  exact hh

end LockedRows

set_option warningAsError true
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {A : Type u} {ν : Cardinal.{u}}
local notation "I" => DeltaCount.Stage ν
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν

structure CoherentWindowStep (A : Type u) (ν : Cardinal.{u}) where
  cond : TopRows A ν
  lo : DeltaCount.Stage (succ ν)
  hi : DeltaCount.Stage (succ ν)

def windowGood (C : NamedClub Q V) (p : Q) (b : V) (i : I)
    (past : ∀ j, j < i → CoherentWindowStep A ν) (g : CoherentWindowStep A ν) : Prop :=
  ∃ hp : g.cond ≤ p.val.1,
    b < g.lo ∧ g.lo < g.hi ∧
    (∀ r ≤ putTop p g.cond hp, ∃ s ≤ r, ∃ x, g.lo < x ∧ x ≤ g.hi ∧ C.pos x s) ∧
    ∀ j (hj : j < i), g.cond ≤ (past j hj).cond ∧ (past j hj).hi < g.lo ∧
      payload (past j hj).cond ⊆ Iio g.lo

theorem next_coherentWindowStep (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (C : NamedClub Q V) (p : Q) (b : V) (i : I) (f : Iio i → CoherentWindowStep A ν)
    (hp : ∀ j, (f j).cond ≤ p.val.1) (hm : Antitone (fun j => (f j).cond)) :
    ∃ g, windowGood C p b i (fun j hj => f ⟨j,hj⟩) g := by
  classical
  let τ := succ ν
  have hR : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hR
  have hCof : Order.cof V = τ := DeltaCount.stage_cof hR
  let : Nonempty V := ⟨b⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hCof]; exact one_lt_aleph0.trans_le hR.aleph0_le))
  have hJ : #(Iio i) < τ := (DeltaCount.stage_initial_small i).trans (lt_succ ν)
  obtain ⟨r,hr,hf⟩ := lowerBound_below_wellOrder (row_closedBelow hR) hJ (fun j => (f j).cond) hm hp
  let P := payload r ∪ range (fun j => (f j).hi)
  have hP : #P < τ := (mk_union_le _ _).trans_lt (add_lt_of_lt hR.aleph0_le
    (payload_card_lt hR r) (Cardinal.mk_range_le.trans_lt hJ))
  obtain ⟨u,hu⟩ : BddAbove P := BddAbove.of_not_isCofinal
    (fun h => (hP.trans_eq hCof.symm).not_ge (cof_le h))
  obtain ⟨a,ha⟩ := exists_gt (max u b)
  obtain ⟨t,ht,c,hac,hWindow⟩ := coherent_club_window hν hpow C (putTop p r hr) a
  refine ⟨⟨t,a,c⟩,ht.trans hr,(le_max_right _ _).trans_lt ha,hac,hWindow,?_⟩
  intro j hj
  refine ⟨ht.trans (hf ⟨j,hj⟩),?_,?_⟩
  · exact (hu (Or.inr (mem_range_self ⟨j,hj⟩))).trans_lt ((le_max_left _ _).trans_lt ha)
  · intro x hx
    exact (hu (Or.inl (payload_mono (hf ⟨j,hj⟩) hx))).trans_lt ((le_max_left _ _).trans_lt ha)

theorem coherent_named_club_windows (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (C : NamedClub Q V) (p : Q) (b : V) :
    ∃ f : I → CoherentWindowStep A ν,
      ∀ i, windowGood C p b i (fun j _ => f j) (f i) := by
  classical
  let step (i : I) (past : ∀ j, j < i → CoherentWindowStep A ν) : CoherentWindowStep A ν :=
    if h : ∃ g, windowGood C p b i past g then h.choose else ⟨p.val.1,b,b⟩
  let f := (wellFounded_lt (α := I)).fix step
  refine ⟨f,?_⟩
  intro i
  refine (wellFounded_lt (α := I)).induction
    (C := fun i => windowGood C p b i (fun j _ => f j) (f i)) i ?_
  intro i ih
  have he : ∃ g, windowGood C p b i (fun j _ => f j) g := by
    apply next_coherentWindowStep hν hpow C p b i (fun j => f j.val)
      (fun j => (ih j.val (mem_Iio.1 j.property)).choose)
    intro j k hjk
    rcases hjk.lt_or_eq with h | h
    · exact ((ih k.val (mem_Iio.1 k.property)).choose_spec.2.2.2 j.val h).1
    · exact h ▸ le_rfl
  have hfix : f i = he.choose := by
    show (wellFounded_lt (α := I)).fix step i = _
    rw [(wellFounded_lt (α := I)).fix_eq]
    exact dite_eq_left he
  rw [hfix]
  exact he.choose_spec

/-- A genuine top fusion gives a limit of club windows, with a
single fixed finite-ordinal upper bound for each earlier lower
bound. All such windows remain valid below the same fused top. -/
theorem coherent_window_limit (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (C : NamedClub Q V) (p : Q) (b : V) :
    ∃ (z : V) (t : Top) (ht : t ≤ p.val.1), b < z ∧ Order.cof (Iio z) = ν ∧
      z ∉ payload t ∧
      ∀ y < z, ∃ c < z, ∀ r ≤ putTop p t ht, ∃ s ≤ r, ∃ x, y < x ∧ x ≤ c ∧ C.pos x s := by
  classical
  let τ := succ ν
  have hR : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : Nonempty I := ⟨Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2
    (aleph0_pos.trans_le hν.aleph0_le)⟩⟩
  let : NoMaxOrder I := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [DeltaCount.stage_cof hν]; exact one_lt_aleph0.trans_le hν.aleph0_le))
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hR
  have hI : #I < τ := (Cardinal.mk_ord_toType ν).trans_lt (lt_succ ν)
  have hV : Order.cof V = τ := DeltaCount.stage_cof hR
  obtain ⟨f,hf⟩ := coherent_named_club_windows hν hpow C p b
  let g (i : I) := (f i).lo
  have hg : StrictMono g := by
    intro i j hij
    exact (hf i).choose_spec.2.1.trans (((hf j).choose_spec.2.2.2 i hij).2.1)
  let R (i : I) := (f i).cond
  have hanti : Antitone R := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact ((hf j).choose_spec.2.2.2 i h).1
    · exact h ▸ le_rfl
  have hDir : DirectedBelow R := fun i j =>
    ⟨max i j,hanti (le_max_left _ _),hanti (le_max_right _ _)⟩
  let t := rowUnion hR hI R
  have hti i : t ≤ R i := rowUnion_stronger hR hI hDir i
  let i₀ : I := Classical.choice inferInstance
  have htp : t ≤ p.val.1 := (hti i₀).trans (hf i₀).choose
  have hbound : BddAbove (range g) := BddAbove.of_not_isCofinal (fun h =>
    ((Cardinal.mk_range_le.trans_lt hI).trans_eq hV.symm).not_ge (cof_le h))
  obtain ⟨z,hz,hmin⟩ := (wellFounded_lt (α := V)).has_min _ hbound
  have hzL : IsLUB (range g) z := ⟨hz,fun v hv => le_of_not_gt (hmin v hv)⟩
  have hhi (i : I) : (f i).hi < z := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (((hf j).choose_spec.2.2.2 i hj).2.1).trans_le (hz (mem_range_self j))
  have hlo (i : I) : g i < z := (hf i).choose_spec.2.1.trans (hhi i)
  have hzB : b < z := (hf i₀).choose_spec.1.trans (hlo i₀)
  let liftg (i : I) : Iio z := ⟨g i,hlo i⟩
  have hLift : StrictMono liftg := fun i j h => hg h
  have hLiftC : IsCofinal (range liftg) := by
    intro x
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_isLUB_iff hzL).1 x.property
    exact ⟨liftg i,mem_range_self _,hi.le⟩
  have hzCo : Order.cof (Iio z) = ν :=
    (Order.cof_congr_of_strictMono hLift hLiftC).symm.trans (DeltaCount.stage_cof hν)
  have hNew : z ∉ payload t := by
    intro h
    obtain ⟨r,hr⟩ := mem_iUnion.1 h
    obtain ⟨i,hi⟩ := mem_iUnion.1 hr
    obtain ⟨j,hj⟩ := exists_gt i
    exact ((((hf j).choose_spec.2.2.2 i hj).2.2 (mem_iUnion.2 ⟨r,hi⟩)) : z < g j).not_ge
      (hz (mem_range_self j))
  refine ⟨z,t,htp,hzB,hzCo,hNew,?_⟩
  intro y hy
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_isLUB_iff hzL).1 hy
  refine ⟨(f i).hi,hhi i,?_⟩
  intro r hr
  obtain ⟨s,hs,x,hx,hX,hxC⟩ := (hf i).choose_spec.2.2.1 r
    (hr.trans (putTop_mono p htp (hf i).choose (hti i)))
  exact ⟨s,hs,x,hi.trans hx,hX,hxC⟩

/-- The actual thin lower row is stationary at cofinality ν even
against arbitrary NAMED clubs in the two-tier preparation. Only the
top is fused for ν steps. The very last step adds the same fresh δ
to both tiers with literal lower locks. -/
theorem coherent_named_thin_stationarity (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (C : NamedClub Q V) (a : A) (b : V) :
    SparseNames.DenseBelow (fun q : Q => ∃ z > b,
      Order.cof (Iio z) = ν ∧ z ∈ q.val.2.value a ∧ C.pos z q) := by
  classical
  intro p
  obtain ⟨z,t,htp,hzB,hzCo,hNew,hWindows⟩ := coherent_window_limit hν hpow C p b
  have hR := isRegular_succ hν.aleph0_le
  have hOld : z ∉ payload p.val.2 := by
    intro h
    obtain ⟨r,hr⟩ := mem_iUnion.1 h
    exact hNew (mem_iUnion.2 ⟨r,value_mono htp r (p.property r hr)⟩)
  let t' := plantFresh hR.aleph0_le t a z
  let l' := plantFresh hν.aleph0_le p.val.2 a z
  have ht' : t' ≤ t := plantFresh_le _ _ hNew
  have hl' : l' ≤ p.val.2 := plantFresh_le _ _ hOld
  have hCov : CoversLower t' l' := by
    intro v
    by_cases hv : v = a
    · subst v
      change (plantFresh hν.aleph0_le p.val.2 a z).value a ⊆ (plantFresh hR.aleph0_le t a z).value a
      rw [plantFresh_here,plantFresh_here]
      exact insert_subset_insert ((p.property a).trans (value_mono htp a))
    · change (plantFresh hν.aleph0_le p.val.2 a z).value v ⊆ (plantFresh hR.aleph0_le t a z).value v
      rw [plantFresh_there _ _ _ _ hv,plantFresh_there _ _ _ _ hv]
      exact (p.property v).trans (value_mono htp v)
  let q : Q := ⟨(t',l'),hCov⟩
  have hC : C.pos z q := by
    apply C.limit q z (DeltaCount.limit_of_large_cof_Iio
      (by rw [hzCo]; exact one_lt_aleph0.trans_le hν.aleph0_le))
    intro y hy r hr
    obtain ⟨c,hc,hRead⟩ := hWindows y hy
    have hq₀ : q ≤ putTop p t htp := ⟨ht',hl'⟩
    obtain ⟨s,hs,x,hx,hX,hxC⟩ := hRead r (hr.trans hq₀)
    exact ⟨s,hs,x,hx,hX.trans_lt hc,hxC⟩
  refine ⟨q,⟨ht'.trans htp,hl'⟩,z,hzB,hzCo,?_ ,hC⟩
  change z ∈ (plantFresh hν.aleph0_le p.val.2 a z).value a
  rw [plantFresh_here]
  exact mem_insert _ _

end LockedRows
namespace LockedRows
open Set Cardinal Order Ordinal EastonGround
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
noncomputable def pairWord (a : A) (b : V) : PosetRO Q :=
  Heyting.Regular.toRegular
    ⟨{p : Q | b ∈ p.val.2.value a},fun _ _ h hb => value_mono h.2 a hb⟩

theorem pairWord_pos (a : A) (b : V) (p : Q) (h : b ∈ p.val.2.value a) :
    p ∈ roSet (pairWord a b) := (lower_mem_double _ _).2
  (fun r hr => ⟨r,le_rfl,value_mono hr.2 a h⟩)

theorem pairWord_neg (a : A) (b : V) (p : Q)
    (h : ∀ r ≤ p, b ∉ r.val.2.value a) : p ∉ roSet (pairWord a b) := by
  intro hp
  obtain ⟨r,hr,hb⟩ := (lower_mem_double _ _).1 hp p le_rfl
  exact h r hr hb

end LockedRows
/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/


/-!
# Pre-sets

A pre-set is inductively defined by its indexing type and its members, which are themselves
pre-sets.

After defining pre-sets we define extensional equality over them, also inductively. We construct a
`Setoid` instance from it, and in `Mathlib/SetTheory/ZFC/Basic.lean` we define ZFC sets as the
quotient of pre-sets by extensional equality.

## Main definitions

* `PSet`: Pre-set.
* `PSet.Type`: Underlying type of a pre-set.
* `PSet.Func`: Underlying family of pre-sets of a pre-set.
* `PSet.Equiv`: Extensional equivalence of pre-sets. Defined inductively.
* `PSet.omega`: The von Neumann ordinal `ω` as a `PSet`.
-/




/-- The type of pre-sets in universe `u`. A pre-set
  is a family of pre-sets indexed by a type in `Type u`.
  The ZFC universe is defined as a quotient of this
  to ensure extensionality. -/
@[pp_with_univ, use_set_notation_for_order]
structure PSet : Type (u + 1) where
  /-- The underlying type of a pre-set -/
  «Type» : Type u
  /-- The underlying pre-set family of a pre-set -/
  Func : «Type» → PSet

namespace PSet

@[deprecated "This now holds by reducible defeq for structure projection." (since := "2026-09-20")]
theorem mk_type (α A) : «Type» ⟨α, A⟩ = α :=
  rfl

@[deprecated "This now holds by reducible defeq for structure projection." (since := "2026-09-20")]
theorem mk_func (α A) : Func ⟨α, A⟩ = A :=
  rfl

theorem eta : ∀ x : PSet, mk x.Type x.Func = x
  | ⟨_, _⟩ => rfl

/-- Two pre-sets are extensionally equivalent if every element of the first family is extensionally
equivalent to some element of the second family and vice-versa. -/
def Equiv : PSet → PSet → Prop
  | ⟨_, A⟩, ⟨_, B⟩ => (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))

theorem equiv_iff :
    ∀ {x y : PSet},
      Equiv x y ↔ (∀ i, ∃ j, Equiv (x.Func i) (y.Func j)) ∧ ∀ j, ∃ i, Equiv (x.Func i) (y.Func j)
  | ⟨_, _⟩, ⟨_, _⟩ => Iff.rfl

theorem Equiv.exists_left {x y : PSet} (h : Equiv x y) : ∀ i, ∃ j, Equiv (x.Func i) (y.Func j) :=
  (equiv_iff.1 h).1

theorem Equiv.exists_right {x y : PSet} (h : Equiv x y) : ∀ j, ∃ i, Equiv (x.Func i) (y.Func j) :=
  (equiv_iff.1 h).2

@[refl]
protected theorem Equiv.refl : ∀ x, Equiv x x
  | ⟨_, _⟩ => ⟨fun a => ⟨a, Equiv.refl _⟩, fun a => ⟨a, Equiv.refl _⟩⟩

protected theorem Equiv.rfl {x} : Equiv x x :=
  Equiv.refl x

protected theorem Equiv.euc : ∀ {x y z}, Equiv x y → Equiv z y → Equiv x z
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨αβ, βα⟩, ⟨γβ, βγ⟩ =>
    ⟨ fun a =>
        let ⟨b, ab⟩ := αβ a
        let ⟨c, bc⟩ := βγ b
        ⟨c, Equiv.euc ab bc⟩,
      fun c =>
        let ⟨b, cb⟩ := γβ c
        let ⟨a, ba⟩ := βα b
        ⟨a, Equiv.euc ba cb⟩ ⟩

@[symm]
protected theorem Equiv.symm {x y} : Equiv x y → Equiv y x :=
  (Equiv.refl y).euc

protected theorem Equiv.comm {x y} : Equiv x y ↔ Equiv y x :=
  ⟨Equiv.symm, Equiv.symm⟩

@[trans]
protected theorem Equiv.trans {x y z} (h1 : Equiv x y) (h2 : Equiv y z) : Equiv x z :=
  h1.euc h2.symm

protected theorem equiv_of_isEmpty (x y : PSet) [IsEmpty x.Type] [IsEmpty y.Type] : Equiv x y :=
  equiv_iff.2 <| by simp

instance setoid : Setoid PSet :=
  ⟨PSet.Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- A pre-set is a subset of another pre-set if every element of the first family is extensionally
equivalent to some element of the second family. -/
protected def Subset (x y : PSet) : Prop :=
  ∀ a, ∃ b, Equiv (x.Func a) (y.Func b)

instance : LE PSet :=
  ⟨PSet.Subset⟩

instance : Preorder PSet where
  le_refl _ a := ⟨a, Equiv.refl _⟩
  le_trans x y z hxy hyz a := by
    obtain ⟨b, hb⟩ := hxy a
    obtain ⟨c, hc⟩ := hyz b
    exact ⟨c, hb.trans hc⟩

theorem Equiv.ext : ∀ x y : PSet, Equiv x y ↔ x ⊆ y ∧ y ⊆ x
  | ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun ⟨αβ, βα⟩ =>
      ⟨αβ, fun b =>
        let ⟨a, h⟩ := βα b
        ⟨a, Equiv.symm h⟩⟩,
      fun ⟨αβ, βα⟩ =>
      ⟨αβ, fun b =>
        let ⟨a, h⟩ := βα b
        ⟨a, Equiv.symm h⟩⟩⟩

theorem Subset.congr_left : ∀ {x y z : PSet}, Equiv x y → (x ⊆ z ↔ y ⊆ z)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨αβ, βα⟩ =>
    ⟨fun αγ b =>
      let ⟨a, ba⟩ := βα b
      let ⟨c, ac⟩ := αγ a
      ⟨c, (Equiv.symm ba).trans ac⟩,
      fun βγ a =>
      let ⟨b, ab⟩ := αβ a
      let ⟨c, bc⟩ := βγ b
      ⟨c, Equiv.trans ab bc⟩⟩

theorem Subset.congr_right : ∀ {x y z : PSet}, Equiv x y → (z ⊆ x ↔ z ⊆ y)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨αβ, βα⟩ =>
    ⟨fun γα c =>
      let ⟨a, ca⟩ := γα c
      let ⟨b, ab⟩ := αβ a
      ⟨b, ca.trans ab⟩,
      fun γβ c =>
      let ⟨b, cb⟩ := γβ c
      let ⟨a, ab⟩ := βα b
      ⟨a, cb.trans (Equiv.symm ab)⟩⟩

/-- `x ∈ y` as pre-sets if `x` is extensionally equivalent to a member of the family `y`. -/
protected def Mem (y x : PSet.{u}) : Prop :=
  ∃ b, Equiv x (y.Func b)

instance : Membership PSet PSet :=
  ⟨PSet.Mem⟩

theorem mem_def {x y : PSet} : x ∈ y ↔ ∃ b, Equiv x (y.Func b) :=
  Iff.rfl

theorem Mem.mk {α : Type u} (A : α → PSet) (a : α) : A a ∈ mk α A :=
  ⟨a, Equiv.refl (A a)⟩

theorem func_mem (x : PSet) (i : x.Type) : x.Func i ∈ x := Mem.mk _ _

theorem Mem.ext : ∀ {x y : PSet.{u}}, (∀ w : PSet.{u}, w ∈ x ↔ w ∈ y) → Equiv x y
  | ⟨_, A⟩, ⟨_, B⟩, h =>
    ⟨fun a => (h (A a)).1 (Mem.mk A a), fun b =>
      let ⟨a, ha⟩ := (h (B b)).2 (Mem.mk B b)
      ⟨a, ha.symm⟩⟩

theorem Mem.congr_right : ∀ {x y : PSet.{u}}, Equiv x y → ∀ {w : PSet.{u}}, w ∈ x ↔ w ∈ y
  | ⟨_, _⟩, ⟨_, _⟩, ⟨αβ, βα⟩, _ =>
    ⟨fun ⟨a, ha⟩ =>
      let ⟨b, hb⟩ := αβ a
      ⟨b, ha.trans hb⟩,
      fun ⟨b, hb⟩ =>
      let ⟨a, ha⟩ := βα b
      ⟨a, hb.euc ha⟩⟩

theorem equiv_iff_mem {x y : PSet.{u}} : Equiv x y ↔ ∀ {w : PSet.{u}}, w ∈ x ↔ w ∈ y :=
  ⟨Mem.congr_right,
    match x, y with
    | ⟨_, A⟩, ⟨_, B⟩ => fun h =>
      ⟨fun a => h.1 (Mem.mk A a), fun b =>
        let ⟨a, h⟩ := h.2 (Mem.mk B b)
        ⟨a, h.symm⟩⟩⟩

theorem Mem.congr_left : ∀ {x y : PSet.{u}}, Equiv x y → ∀ {w : PSet.{u}}, x ∈ w ↔ y ∈ w
  | _, _, h, ⟨_, _⟩ => ⟨fun ⟨a, ha⟩ => ⟨a, h.symm.trans ha⟩, fun ⟨a, ha⟩ => ⟨a, h.trans ha⟩⟩

theorem mem_of_subset {x y z : PSet} : x ⊆ y → z ∈ x → z ∈ y
  | h₁, ⟨a, h₂⟩ => (h₁ a).elim fun b h₃ => ⟨b, h₂.trans h₃⟩

theorem subset_iff {x y : PSet} : x ⊆ y ↔ ∀ ⦃z⦄, z ∈ x → z ∈ y :=
  ⟨fun h _ => mem_of_subset h, fun h a => h (Mem.mk _ a)⟩

private theorem mem_wf_aux : ∀ {x y : PSet.{u}}, Equiv x y → Acc (· ∈ ·) y
  | ⟨α, A⟩, ⟨β, B⟩, H =>
    ⟨_, by
      rintro ⟨γ, C⟩ ⟨b, hc⟩
      obtain ⟨a, ha⟩ := H.exists_right b
      have H := ha.trans hc.symm
      simp only at H
      exact mem_wf_aux H⟩

instance mem_wf : @WellFounded PSet (· ∈ ·) :=
  ⟨fun x => mem_wf_aux <| Equiv.refl x⟩

instance : WellFoundedRelation PSet :=
  ⟨_, mem_wf⟩

theorem mem_asymm {x y : PSet} : x ∈ y → y ∉ x :=
  asymm_of (· ∈ ·)

theorem mem_irrefl (x : PSet) : x ∉ x :=
  irrefl_of (· ∈ ·) x

theorem not_subset_of_mem {x y : PSet} (h : x ∈ y) : ¬ y ⊆ x :=
  fun h' ↦ mem_irrefl _ <| mem_of_subset h' h

theorem notMem_of_subset {x y : PSet} (h : x ⊆ y) : y ∉ x :=
  imp_not_comm.2 not_subset_of_mem h

/-- Convert a pre-set to a `Set` of pre-sets. -/
def toSet (u : PSet.{u}) : Set PSet.{u} :=
  { x | x ∈ u }

@[simp]
theorem mem_toSet (a u : PSet.{u}) : a ∈ u.toSet ↔ a ∈ u :=
  Iff.rfl

/-- A nonempty set is one that contains some element. -/
protected def Nonempty (u : PSet) : Prop :=
  u.toSet.Nonempty

theorem nonempty_def (u : PSet) : u.Nonempty ↔ ∃ x, x ∈ u :=
  Iff.rfl

theorem nonempty_of_mem {x u : PSet} (h : x ∈ u) : u.Nonempty :=
  ⟨x, h⟩

@[simp]
theorem nonempty_toSet_iff {u : PSet} : u.toSet.Nonempty ↔ u.Nonempty :=
  Iff.rfl

theorem nonempty_type_iff_nonempty {x : PSet} : Nonempty x.Type ↔ PSet.Nonempty x :=
  ⟨fun ⟨i⟩ => ⟨_, func_mem _ i⟩, fun ⟨_, j, _⟩ => ⟨j⟩⟩

theorem nonempty_of_nonempty_type (x : PSet) [h : Nonempty x.Type] : PSet.Nonempty x :=
  nonempty_type_iff_nonempty.1 h

/-- Two pre-sets are equivalent iff they have the same members. -/
theorem Equiv.eq {x y : PSet} : Equiv x y ↔ toSet x = toSet y :=
  equiv_iff_mem.trans <| .symm Set.ext_iff

instance : Coe PSet (Set PSet) :=
  ⟨toSet⟩

/-- The empty pre-set -/
protected def empty : PSet :=
  ⟨_, PEmpty.elim⟩

instance : EmptyCollection PSet :=
  ⟨PSet.empty⟩

instance : Inhabited PSet :=
  ⟨∅⟩

instance : IsEmpty («Type» ∅) :=
  ⟨PEmpty.elim⟩

theorem empty_def : (∅ : PSet) = ⟨_, PEmpty.elim⟩ := by
  simp [EmptyCollection.emptyCollection, PSet.empty]

@[simp]
theorem notMem_empty (x : PSet.{u}) : x ∉ (∅ : PSet.{u}) :=
  IsEmpty.exists_iff.1

@[simp]
theorem toSet_empty : toSet ∅ = ∅ := by simp [toSet]

@[simp]
theorem empty_subset (x : PSet.{u}) : (∅ : PSet) ⊆ x := fun x => x.elim

@[simp]
theorem not_nonempty_empty : ¬PSet.Nonempty ∅ := by simp [PSet.Nonempty]

protected theorem equiv_empty (x : PSet) [IsEmpty x.Type] : Equiv x ∅ :=
  PSet.equiv_of_isEmpty x _

/-- Insert an element into a pre-set -/
protected def insert (x y : PSet) : PSet :=
  ⟨Option y.Type, fun o => Option.casesOn o x y.Func⟩

instance : Insert PSet PSet :=
  ⟨PSet.insert⟩

instance : Singleton PSet PSet :=
  ⟨fun s => insert s ∅⟩

instance : LawfulSingleton PSet PSet :=
  ⟨fun _ => rfl⟩

instance (x y : PSet) : Inhabited (insert x y).Type :=
  inferInstanceAs (Inhabited <| Option y.Type)

@[simp]
theorem mem_insert_iff : ∀ {x y z : PSet.{u}}, x ∈ insert y z ↔ Equiv x y ∨ x ∈ z
  | x, y, ⟨α, A⟩ =>
    show (x ∈ PSet.mk (Option α) fun o => Option.rec y A o) ↔ Equiv x y ∨ x ∈ PSet.mk α A from
      ⟨fun m =>
        match m with
        | ⟨some a, ha⟩ => Or.inr ⟨a, ha⟩
        | ⟨none, h⟩ => Or.inl h,
        fun m =>
        match m with
        | Or.inr ⟨a, ha⟩ => ⟨some a, ha⟩
        | Or.inl h => ⟨none, h⟩⟩

theorem mem_insert (x y : PSet) : x ∈ insert x y :=
  mem_insert_iff.2 <| Or.inl Equiv.rfl

theorem mem_insert_of_mem {y z : PSet} (x) (h : z ∈ y) : z ∈ insert x y :=
  mem_insert_iff.2 <| Or.inr h

@[simp]
theorem mem_singleton {x y : PSet} : x ∈ ({y} : PSet) ↔ Equiv x y :=
  mem_insert_iff.trans
    ⟨fun o => Or.rec id (fun n => absurd n (notMem_empty _)) o, Or.inl⟩

theorem mem_pair {x y z : PSet} : x ∈ ({y, z} : PSet) ↔ Equiv x y ∨ Equiv x z := by
  simp

/-- The n-th von Neumann ordinal -/
def ofNat : ℕ → PSet
  | 0 => ∅
  | n + 1 => insert (ofNat n) (ofNat n)

/-- The von Neumann ordinal ω -/
def omega : PSet :=
  ⟨ULift ℕ, fun n => ofNat n.down⟩

/-- The pre-set separation operation `{x ∈ a | p x}` -/
protected def sep (p : PSet → Prop) (x : PSet) : PSet :=
  ⟨{ a // p (x.Func a) }, fun y => x.Func y.1⟩

instance : Sep PSet PSet :=
  ⟨PSet.sep⟩

theorem mem_sep {p : PSet → Prop} (H : ∀ x y, Equiv x y → p x → p y) :
    ∀ {x y : PSet}, y ∈ PSet.sep p x ↔ y ∈ x ∧ p y
  | ⟨_, _⟩, _ =>
    ⟨fun ⟨⟨a, pa⟩, h⟩ => ⟨⟨a, h⟩, H _ _ h.symm pa⟩, fun ⟨⟨a, h⟩, pa⟩ =>
      ⟨⟨a, H _ _ h pa⟩, h⟩⟩

/-- The pre-set powerset operator -/
def powerset (x : PSet) : PSet :=
  ⟨Set x.Type, fun p => ⟨p, fun y => x.Func y.1⟩⟩

@[simp]
theorem mem_powerset : ∀ {x y : PSet}, y ∈ powerset x ↔ y ⊆ x
  | ⟨_, A⟩, ⟨_, B⟩ =>
    ⟨fun ⟨_, e⟩ => (Subset.congr_left e).2 fun ⟨a, _⟩ => ⟨a, Equiv.refl (A a)⟩, fun βα =>
      ⟨{ a | ∃ b, Equiv (B b) (A a) }, fun b =>
        let ⟨a, ba⟩ := βα b
        ⟨⟨a, b, ba⟩, ba⟩,
        fun ⟨_, b, ba⟩ => ⟨b, ba⟩⟩⟩

/-- The pre-set union operator -/
def sUnion (a : PSet) : PSet :=
  ⟨Σ x, (a.Func x).Type, fun ⟨x, y⟩ => (a.Func x).Func y⟩

@[inherit_doc]
prefix:110 "⋃₀ " => sUnion

@[simp]
theorem mem_sUnion : ∀ {x y : PSet.{u}}, y ∈ ⋃₀ x ↔ ∃ z ∈ x, y ∈ z
  | ⟨α, A⟩, y =>
    ⟨fun ⟨⟨a, c⟩, (e : Equiv y ((A a).Func c))⟩ =>
      have : Func (A a) c ∈ mk (A a).Type (A a).Func := Mem.mk (A a).Func c
      ⟨_, Mem.mk _ _, (Mem.congr_left e).2 this⟩,
      fun ⟨⟨β, B⟩, ⟨a, (e : Equiv (mk β B) (A a))⟩, ⟨b, yb⟩⟩ => by
      rw [equiv_iff] at e
      exact
        let ⟨βt, _⟩ := e
        let ⟨c, bc⟩ := βt b
        ⟨⟨a, c⟩, yb.trans bc⟩⟩

@[simp]
theorem toSet_sUnion (x : PSet.{u}) : (⋃₀ x).toSet = ⋃₀ (toSet '' x.toSet) := by
  ext
  simp

/-- The image of a function from pre-sets to pre-sets. -/
def image (f : PSet.{u} → PSet.{u}) (x : PSet.{u}) : PSet :=
  ⟨x.Type, f ∘ x.Func⟩

theorem mem_image {f : PSet.{u} → PSet.{u}} (H : ∀ x y, Equiv x y → Equiv (f x) (f y)) :
    ∀ {x y : PSet.{u}}, y ∈ image f x ↔ ∃ z ∈ x, Equiv y (f z)
  | ⟨_, A⟩, _ =>
    ⟨fun ⟨a, ya⟩ => ⟨A a, Mem.mk A a, ya⟩, fun ⟨_, ⟨a, za⟩, yz⟩ => ⟨a, yz.trans <| H _ _ za⟩⟩

/-- Universe lift operation -/
protected def Lift : PSet.{u} → PSet.{max u v}
  | ⟨α, A⟩ => ⟨ULift.{v, u} α, fun ⟨x⟩ => PSet.Lift (A x)⟩

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
/-- Embedding of one universe in another -/
def embed : PSet.{max (u + 1) v} :=
  ⟨ULift.{v, u + 1} PSet, fun ⟨x⟩ => PSet.Lift.{u, max (u + 1) v} x⟩

theorem lift_mem_embed : ∀ x : PSet.{u}, PSet.Lift.{u, max (u + 1) v} x ∈ embed.{u, v} := fun x =>
  ⟨⟨x⟩, Equiv.rfl⟩

end PSet


set_option warningAsError true

namespace EastonBV
open Set Order

/-- Standard Boolean-valued presets (the same W-type presentation as
Kunen and Flypitch). This small kernel uses Mathlib complete Boolean
algebras; no ambient generic point is part of the definition. -/
inductive Name (B : Type u) [CompleteBooleanAlgebra B] : Type (u+1)
  | sup (I : Type u) (item : I → Name B) (weight : I → B) : Name B

namespace Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def idx : Name B → Type u
  | .sup I _ _ => I

def item : (N : Name B) → N.idx → Name B
  | .sup _ f _ => f

def weight : (N : Name B) → N.idx → B
  | .sup _ _ a => a

def beq : Name B → Name B → B
  | .sup I f a, .sup J g b =>
    (⨅ i : I, a i ⇨ ⨆ j : J, b j ⊓ beq (f i) (g j)) ⊓
    (⨅ j : J, b j ⇨ ⨆ i : I, a i ⊓ beq (f i) (g j))

def mem (x y : Name B) : B := ⨆ j, y.weight j ⊓ beq x (y.item j)

def sub (x y : Name B) : B := ⨅ i, x.weight i ⇨ mem (x.item i) y

theorem beq_symm (x y : Name B) : beq x y = beq y x := by
  induction x generalizing y with
  | sup I f a ih =>
    cases y with
    | sup J g b =>
      change (⨅ i : I, a i ⇨ ⨆ j : J, b j ⊓ beq (f i) (g j)) ⊓
        (⨅ j : J, b j ⇨ ⨆ i : I, a i ⊓ beq (f i) (g j)) = _
      rw [beq,inf_comm]
      simp only [ih]

theorem beq_refl (x : Name B) : beq x x = ⊤ := by
  induction x with
  | sup I f a ih =>
    apply top_unique
    rw [beq]
    apply le_inf <;> apply le_iInf <;> intro i <;>
      apply le_himp_iff.2 <;> rw [top_inf_eq] <;>
      exact le_iSup_of_le i (by rw [ih i, inf_top_eq])

theorem beq_iff (x y : Name B) : beq x y = sub x y ⊓ sub y x := by
  cases x with
  | sup I f a =>
    cases y with
    | sup J g b =>
      simp only [beq,sub,idx,weight,item,mem]
      apply congrArg (fun v => _ ⊓ v)
      simp only [show ∀ i j, beq (g j) (f i) = beq (f i) (g j) from
        fun i j => beq_symm _ _]

theorem sub_apply {Γ : B} {x y : Name B} (h : Γ ≤ sub x y) (i : x.idx) :
    Γ ⊓ x.weight i ≤ mem (x.item i) y :=
  le_himp_iff.1 (h.trans (iInf_le _ i))

/-- Composition of one Boolean weighted membership step. -/
theorem join_matching {I J : Type u} (D : B)
    (a e : I → B) (b d : J → B) (m : I → J → B)
    (ha : ∀ i, D ⊓ a i ≤ ⨆ j, b j ⊓ m i j)
    (he : ∀ i j, e i ⊓ m i j ≤ d j) :
    D ⊓ (⨆ i, a i ⊓ e i) ≤ ⨆ j, b j ⊓ d j := by
  rw [inf_iSup_eq]
  apply iSup_le
  intro i
  calc
    D ⊓ (a i ⊓ e i) = (D ⊓ a i) ⊓ e i := (inf_assoc _ _ _).symm
    _ ≤ (⨆ j, b j ⊓ m i j) ⊓ e i := inf_le_inf_right _ (ha i)
    _ = ⨆ j, (b j ⊓ m i j) ⊓ e i := iSup_inf_eq _ _
    _ ≤ ⨆ j, b j ⊓ d j := iSup_mono (fun j => le_inf
      (inf_le_left.trans inf_le_left)
      ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (he i j)))

theorem beq_trans (x y z : Name B) : beq x y ⊓ beq y z ≤ beq x z := by
  induction x generalizing y z with
  | sup I f a ih =>
    let x : Name B := .sup I f a
    let D := beq x y ⊓ beq y z
    change D ≤ beq x z
    have hxy : D ≤ sub x y := inf_le_left.trans
      (show beq x y ≤ sub x y by rw [beq_iff]; exact inf_le_left)
    have hyz : D ≤ sub y z := inf_le_right.trans
      (show beq y z ≤ sub y z by rw [beq_iff]; exact inf_le_left)
    have hzy : D ≤ sub z y := inf_le_right.trans
      (show beq y z ≤ sub z y by rw [beq_iff]; exact inf_le_right)
    have hyx : D ≤ sub y x := inf_le_left.trans
      (show beq x y ≤ sub y x by rw [beq_iff]; exact inf_le_right)
    rw [beq_iff]
    apply le_inf
    · apply le_iInf
      intro i
      apply le_himp_iff.2
      have h := sub_apply hxy i
      have hm := join_matching D y.weight (fun j => beq (f i) (y.item j)) z.weight
        (fun k => beq (f i) (z.item k)) (fun j k => beq (y.item j) (z.item k))
        (fun j => sub_apply hyz j) (fun j k => ih i (y.item j) (z.item k))
      exact (le_inf inf_le_left h).trans hm
    · apply le_iInf
      intro k
      apply le_himp_iff.2
      have h := sub_apply hzy k
      have hm := join_matching D y.weight (fun j => beq (z.item k) (y.item j)) x.weight
        (fun i => beq (z.item k) (f i)) (fun j i => beq (y.item j) (f i))
        (fun j => sub_apply hyx j) (fun j i => by
          rw [beq_symm (z.item k) (y.item j),beq_symm (y.item j) (f i),
            inf_comm,beq_symm (z.item k) (f i)]
          exact ih i (y.item j) (z.item k))
      exact (le_inf inf_le_left h).trans hm

theorem mem_congr_item (x y z : Name B) : beq x y ⊓ mem x z ≤ mem y z := by
  unfold mem
  rw [inf_iSup_eq]
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  apply le_inf
  · exact inf_le_right.trans inf_le_left
  · have he : beq y x ⊓ beq x (z.item i) ≤ beq y (z.item i) := beq_trans _ _ _
    rw [beq_symm y x] at he
    exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans he

theorem mem_congr_set {Γ : B} {x y z : Name B} (h : Γ ≤ sub x y) :
    Γ ⊓ mem z x ≤ mem z y := by
  exact join_matching Γ x.weight (fun i => beq z (x.item i)) y.weight
    (fun j => beq z (y.item j)) (fun i j => beq (x.item i) (y.item j))
    (sub_apply h) (fun _ _ => beq_trans _ _ _)

theorem entry_mem (x : Name B) (i : x.idx) : x.weight i ≤ mem (x.item i) x :=
  le_iSup_of_le i (by rw [beq_refl,inf_top_eq])

theorem ext_le {Γ : B} {x y : Name B}
    (hxy : ∀ w, Γ ⊓ mem w x ≤ mem w y) (hyx : ∀ w, Γ ⊓ mem w y ≤ mem w x) :
    Γ ≤ beq x y := by
  rw [beq_iff]
  apply le_inf <;> apply le_iInf <;> intro i <;> apply le_himp_iff.2
  · exact (inf_le_inf_left _ (entry_mem x i)).trans (hxy _)
  · exact (inf_le_inf_left _ (entry_mem y i)).trans (hyx _)

def indicator (u : Name B) (f : u.idx → B) : Name B :=
  .sup u.idx u.item f

/-- Every internal Boolean subset of an arbitrary fixed name is equal,
on its checking context, to one name carried by the original exact
index set. The actual coefficients are the original weight met with
the membership truth of that entry, not a pre-postulated code. -/
theorem normalize_subset {Γ : B} {x u : Name B} (h : Γ ≤ sub x u) :
    Γ ≤ beq x (indicator u (fun i => u.weight i ⊓ mem (u.item i) x)) := by
  let f (i : u.idx) := u.weight i ⊓ mem (u.item i) x
  apply ext_le
  · intro w
    let D := Γ ⊓ mem w x
    have hD : D ≤ mem w u := mem_congr_set h
    calc
      D ≤ D ⊓ mem w u := le_inf le_rfl hD
      _ = ⨆ i, D ⊓ (u.weight i ⊓ beq w (u.item i)) := inf_iSup_eq _ _
      _ ≤ mem w (indicator u f) := by
        apply iSup_le
        intro i
        apply le_iSup_of_le i
        refine le_inf (le_inf (inf_le_right.trans inf_le_left) ?_)
          (inf_le_right.trans inf_le_right)
        have hm := mem_congr_item w (u.item i) x
        exact (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans hm
  · intro w
    change Γ ⊓ (⨆ i : u.idx, f i ⊓ beq w (u.item i)) ≤ _
    rw [inf_iSup_eq]
    apply iSup_le
    intro i
    have hm := mem_congr_item (u.item i) w x
    rw [beq_symm (u.item i) w] at hm
    exact (le_inf (inf_le_right.trans inf_le_right)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans hm

def check : PSet.{u} → Name B
  | .mk I f => .sup I (fun i => check (f i)) (fun _ => ⊤)

theorem normalize_check_subset {Γ : B} {x : Name B} (u : PSet.{u})
    (h : Γ ≤ sub x (check u)) :
    Γ ≤ beq x (indicator (check u) (fun i => mem ((check u).item i) x)) := by
  cases u with
  | mk I f =>
    simpa only [show ∀ i : (check (PSet.mk I f) : Name B).idx,
      (check (PSet.mk I f) : Name B).weight i = ⊤ from fun _ => rfl, top_inf_eq] using normalize_subset h


theorem check_beq (x y : PSet.{u}) :
    beq (check x : Name B) (check y) = (by classical exact if PSet.Equiv x y then ⊤ else ⊥) := by
  classical
  induction x generalizing y with
  | mk I f ih =>
    cases y with
    | mk J g =>
      by_cases h : PSet.Equiv (.mk I f) (.mk J g)
      · rw [ite_eq_left h,check,check,beq]
        apply top_unique
        apply le_inf
        · apply le_iInf
          intro i
          obtain ⟨j,hj⟩ := h.1 i
          apply le_himp_iff.2
          rw [top_inf_eq]
          exact le_iSup_of_le j (by rw [ih i,ite_eq_left hj,top_inf_eq])
        · apply le_iInf
          intro j
          obtain ⟨i,hi⟩ := h.2 j
          apply le_himp_iff.2
          rw [top_inf_eq]
          exact le_iSup_of_le i (by rw [ih i,ite_eq_left hi,top_inf_eq])
      · rw [ite_eq_right h,check,check,beq]
        apply bot_unique
        have hn : (∃ i, ∀ j, ¬ PSet.Equiv (f i) (g j)) ∨
            (∃ j, ∀ i, ¬ PSet.Equiv (f i) (g j)) := by
          change ¬((∀ i, ∃ j, PSet.Equiv (f i) (g j)) ∧
            (∀ j, ∃ i, PSet.Equiv (f i) (g j))) at h
          by_cases hf : ∀ i, ∃ j, PSet.Equiv (f i) (g j)
          · have hg : ¬∀ j, ∃ i, PSet.Equiv (f i) (g j) := fun hg => h ⟨hf,hg⟩
            push Not at hg
            exact Or.inr hg
          · push Not at hf
            exact Or.inl hf
        rcases hn with ⟨i,hi⟩ | ⟨j,hj⟩
        · refine (inf_le_left.trans (iInf_le _ i)).trans ?_
          rw [top_himp]
          apply iSup_le
          intro j
          rw [ih i,ite_eq_right (hi j),top_inf_eq]
        · refine (inf_le_right.trans (iInf_le _ j)).trans ?_
          rw [top_himp]
          apply iSup_le
          intro i
          rw [ih i,ite_eq_right (hj i),top_inf_eq]

/-- For a ground roster with distinct extensional labels, an
indicator name returns precisely its original coefficient at every
ground member. This is the raw-atom readback for named graph matrices. -/
theorem ground_indicator_read {I : Type u} (a : I → PSet.{u})
    (hi : ∀ i j, PSet.Equiv (a i) (a j) → i = j) (f : I → B) (i : I) :
    mem (check (a i)) (.sup I (fun j => check (a j)) f) = f i := by
  classical
  change (⨆ j : I, f j ⊓ beq (check (a i)) (check (a j))) = f i
  apply le_antisymm
  · apply iSup_le
    intro j
    rw [check_beq]
    by_cases h : PSet.Equiv (a i) (a j)
    · rw [ite_eq_left h,inf_top_eq,hi i j h]
    · rw [ite_eq_right h,inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le i (by rw [beq_refl,inf_top_eq])

end Name
end EastonBV



set_option warningAsError true

namespace EastonBV
open Set Order

/-- The original ground Kuratowski pair, using Mathlib's extensional
presets rather than a new abstract pairing label. -/
def groundPair (x y : PSet.{u}) : PSet.{u} :=
  {{x}, {x,y}}

theorem groundPair_inj {x y x' y' : PSet.{u}}
    (h : PSet.Equiv (groundPair x y) (groundPair x' y')) :
    PSet.Equiv x x' ∧ PSet.Equiv y y' := by
  classical
  have hb : ({x'} : PSet.{u}) ∈ groundPair x y := PSet.equiv_iff_mem.1 h |>.2
    (PSet.mem_pair.2 (Or.inl (PSet.Equiv.refl _)))
  have hb' : x ∈ ({x'} : PSet.{u}) := by
    rcases PSet.mem_pair.1 hb with hs | hs
    · exact PSet.equiv_iff_mem.1 hs |>.2 (PSet.mem_singleton.2 (PSet.Equiv.refl _))
    · exact PSet.equiv_iff_mem.1 hs |>.2 (PSet.mem_pair.2 (Or.inl (PSet.Equiv.refl _)))
  have ha := PSet.mem_singleton.1 hb'
  refine ⟨ha,?_⟩
  by_cases hy : PSet.Equiv y x
  · have hh : ({x',y'} : PSet.{u}) ∈ groundPair x y := PSet.equiv_iff_mem.1 h |>.2
      (PSet.mem_pair.2 (Or.inr (PSet.Equiv.refl _)))
    have hyy : y' ∈ ({x',y'} : PSet.{u}) := PSet.mem_pair.2 (Or.inr (PSet.Equiv.refl _))
    have he : PSet.Equiv y' x := by
      rcases PSet.mem_pair.1 hh with hs | hs
      · exact PSet.mem_singleton.1 (PSet.equiv_iff_mem.1 hs |>.1 hyy)
      · rcases PSet.mem_pair.1 (PSet.equiv_iff_mem.1 hs |>.1 hyy) with hs | hs
        · exact hs
        · exact hs.trans hy
    exact hy.trans he.symm
  · have hh : ({x,y} : PSet.{u}) ∈ groundPair x' y' := PSet.equiv_iff_mem.1 h |>.1
      (PSet.mem_pair.2 (Or.inr (PSet.Equiv.refl _)))
    have hyy : y ∈ ({x,y} : PSet.{u}) := PSet.mem_pair.2 (Or.inr (PSet.Equiv.refl _))
    rcases PSet.mem_pair.1 hh with hs | hs
    · exact (hy ((PSet.mem_singleton.1 (PSet.equiv_iff_mem.1 hs |>.1 hyy)).trans ha.symm)).elim
    · rcases PSet.mem_pair.1 (PSet.equiv_iff_mem.1 hs |>.1 hyy) with hbad | hgood
      · exact (hy (hbad.trans ha.symm)).elim
      · exact hgood

namespace Name
variable {B : Type u} [CompleteBooleanAlgebra B] {X : Type u}

def insertTop (x y : Name B) : Name B :=
  .sup (Option y.idx) (fun i => i.elim x y.item) (fun i => i.elim ⊤ y.weight)

def empty : Name B := .sup PEmpty PEmpty.elim PEmpty.elim

def pair (x y : Name B) : Name B :=
  insertTop (insertTop x empty) (insertTop (insertTop x (insertTop y empty)) empty)

theorem check_empty : (check (∅ : PSet.{u}) : Name B) = empty := by
  simp only [PSet.empty_def,check,empty]
  congr 1 <;> funext i <;> cases i

theorem check_insert (x y : PSet.{u}) :
    (check (insert x y) : Name B) = insertTop (check x) (check y) := by
  cases y with
  | mk I f =>
    change (check (PSet.insert x (PSet.mk I f)) : Name B) = _
    unfold PSet.insert insertTop
    simp only [check,idx,item,weight]
    congr 1 <;> funext i <;> cases i <;> rfl

theorem check_groundPair (x y : PSet.{u}) :
    (check (groundPair x y) : Name B) = pair (check x) (check y) := by
  change (check (insert (insert x ∅) (insert (insert x (insert y ∅)) ∅)) : Name B) = _
  simp only [check_insert,check_empty,pair]

def groundPairs (a : X → PSet.{u}) : PSet.{u} :=
  .mk (X × X) (fun ij => groundPair (a ij.1) (a ij.2))

def graphMatrix (a : X → PSet.{u}) (G : X → X → B) : Name B :=
  .sup (X × X) (fun ij => pair (check (a ij.1)) (check (a ij.2))) (fun ij => G ij.1 ij.2)

theorem ground_graphMatrix_read (a : X → PSet.{u})
    (ha : ∀ x y, PSet.Equiv (a x) (a y) → x = y) (G : X → X → B) (x y : X) :
    mem (pair (check (a x)) (check (a y))) (graphMatrix a G) = G x y := by
  simp only [← check_groundPair,graphMatrix]
  exact ground_indicator_read (fun ij : X × X => groundPair (a ij.1) (a ij.2))
    (fun u v h => Prod.ext (ha _ _ (groundPair_inj h).1) (ha _ _ (groundPair_inj h).2))
    (fun ij => G ij.1 ij.2) (x,y)

theorem normalize_graph {Γ : B} {E : Name B} (a : X → PSet.{u})
    (h : Γ ≤ sub E (check (groundPairs a))) :
    Γ ≤ beq E (graphMatrix a (fun x y => mem (pair (check (a x)) (check (a y))) E)) := by
  have k := normalize_check_subset (groundPairs a) h
  change Γ ≤ beq E (.sup (X × X)
    (fun ij => check (groundPair (a ij.1) (a ij.2)))
    (fun ij => mem (check (groundPair (a ij.1) (a ij.2))) E)) at k
  simpa only [graphMatrix,check_groundPair] using k

theorem complete_matrix_context (Γ : B) (G : X → X → B)
    (hr : ∀ x, Γ ≤ G x x)
    (hs : ∀ x y, Γ ⊓ G x y = Γ ⊓ G y x) :
    ∃ H : X → X → B, (∀ x, H x x = ⊤) ∧
      (∀ x y, H x y = H y x) ∧
      (∀ x y, Γ ⊓ H x y = Γ ⊓ G x y) := by
  refine ⟨fun x y => (Γ ⊓ G x y) ⊔ Γᶜ,?_,?_,?_⟩
  · intro x
    change (Γ ⊓ G x x) ⊔ Γᶜ = ⊤
    rw [inf_eq_left.2 (hr x),sup_compl_eq_top]
  · intro x y
    change (Γ ⊓ G x y) ⊔ Γᶜ = (Γ ⊓ G y x) ⊔ Γᶜ
    rw [hs x y]
  · intro x y
    rw [inf_sup_left,inf_left_idem,inf_compl_eq_bot,sup_bot_eq]

end Name
end EastonBV



set_option warningAsError true

namespace EastonBV
open Set Cardinal Order Ordinal
namespace Name
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem mem_insertTop (w x y : Name B) :
    mem w (insertTop x y) = beq w x ⊔ mem w y := by
  change (⨆ i : Option y.idx, i.elim ⊤ y.weight ⊓ beq w (i.elim x y.item)) = _
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i with
    | none => change (⊤ : B) ⊓ beq w x ≤ _; rw [top_inf_eq]; exact le_sup_left
    | some i => exact (le_iSup (fun j => y.weight j ⊓ beq w (y.item j)) i).trans le_sup_right
  · apply sup_le
    · exact (top_inf_eq (beq w x)).symm.le.trans
        (le_iSup (fun i : Option y.idx => i.elim ⊤ y.weight ⊓ beq w (i.elim x y.item)) none)
    · exact iSup_le (fun i => le_iSup (fun j : Option y.idx => j.elim ⊤ y.weight ⊓
        beq w (j.elim x y.item)) (some i))

theorem insertTop_congr {Γ : B} {x x' y y' : Name B}
    (hx : Γ ≤ beq x x') (hy : Γ ≤ beq y y') :
    Γ ≤ beq (insertTop x y) (insertTop x' y') := by
  have one {a a' c c' : Name B} (ha : Γ ≤ beq a a') (hc : Γ ≤ beq c c') (w : Name B) :
      Γ ⊓ mem w (insertTop a c) ≤ mem w (insertTop a' c') := by
    rw [mem_insertTop,mem_insertTop,inf_sup_left]
    apply sup_le
    · exact ((le_inf inf_le_right (inf_le_left.trans ha)).trans (beq_trans w a a')).trans le_sup_left
    · rw [beq_iff] at hc
      exact (mem_congr_set (hc.trans inf_le_left)).trans le_sup_right
  refine ext_le (one hx hy) (one ?_ ?_)
  · rwa [beq_symm]
  · rwa [beq_symm]

theorem pair_congr {Γ : B} {x x' y y' : Name B}
    (hx : Γ ≤ beq x x') (hy : Γ ≤ beq y y') :
    Γ ≤ beq (pair x y) (pair x' y') := by
  have h₀ : Γ ≤ beq (empty : Name B) empty := by rw [beq_refl]; exact le_top
  exact insertTop_congr (insertTop_congr hx h₀)
    (insertTop_congr (insertTop_congr hx (insertTop_congr hy h₀)) h₀)

def ExistsIn (x : Name B) (P : Name B → B) : B := ⨆ i, x.weight i ⊓ P (x.item i)

def ForallIn (x : Name B) (P : Name B → B) : B := ⨅ i, x.weight i ⇨ P (x.item i)

theorem existsIn_transport {Γ : B} {x y : Name B} {P : Name B → B}
    (h : Γ ≤ sub x y)
    (hP : ∀ a b, beq a b ⊓ P a ≤ P b) :
    Γ ⊓ ExistsIn x P ≤ ExistsIn y P := by
  exact join_matching Γ x.weight (fun i => P (x.item i)) y.weight
    (fun j => P (y.item j)) (fun i j => beq (x.item i) (y.item j)) (sub_apply h)
    (fun i j => by rw [inf_comm]; exact hP _ _)

theorem existsIn_change {Γ : B} {x y : Name B} {P : Name B → B}
    (h : Γ ≤ beq x y)
    (hP : ∀ a b, beq a b ⊓ P a ≤ P b) :
    Γ ⊓ ExistsIn x P = Γ ⊓ ExistsIn y P := by
  rw [beq_iff] at h
  exact le_antisymm (le_inf inf_le_left (existsIn_transport (h.trans inf_le_left) hP))
    (le_inf inf_le_left (existsIn_transport (h.trans inf_le_right) hP))

theorem forallIn_transport {Γ : B} {x y : Name B} {P : Name B → B}
    (h : Γ ≤ sub y x) (hQ : Γ ≤ ForallIn x P)
    (hP : ∀ a b, beq a b ⊓ P a ≤ P b) :
    Γ ≤ ForallIn y P := by
  apply le_iInf
  intro i
  apply le_himp_iff.2
  have hi : Γ ⊓ y.weight i ≤ ⨆ j, x.weight j ⊓ beq (y.item i) (x.item j) := sub_apply h i
  calc
    Γ ⊓ y.weight i ≤ Γ ⊓ (⨆ j, x.weight j ⊓ beq (y.item i) (x.item j)) :=
      le_inf inf_le_left hi
    _ = ⨆ j, Γ ⊓ (x.weight j ⊓ beq (y.item i) (x.item j)) := inf_iSup_eq _ _
    _ ≤ P (y.item i) := by
      apply iSup_le
      intro j
      have hp : Γ ⊓ x.weight j ≤ P (x.item j) :=
        le_himp_iff.1 (hQ.trans (iInf_le _ j))
      have he := hP (x.item j) (y.item i)
      rw [beq_symm (x.item j)] at he
      exact (le_inf (inf_le_right.trans inf_le_right)
        ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hp)).trans he

theorem predicate_inf {P Q : Name B → B}
    (hP : ∀ a b, beq a b ⊓ P a ≤ P b) (hQ : ∀ a b, beq a b ⊓ Q a ≤ Q b) :
    ∀ a b, beq a b ⊓ (P a ⊓ Q a) ≤ P b ⊓ Q b :=
  fun a b => le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hP a b))
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hQ a b))

theorem predicate_iInf {I : Type u} {P : I → Name B → B}
    (hP : ∀ j a b, beq a b ⊓ P j a ≤ P j b) :
    ∀ a b, beq a b ⊓ (⨅ j, P j a) ≤ ⨅ j, P j b := by
  intro a b
  exact le_iInf (fun j => (inf_le_inf_left _ (iInf_le _ j)).trans (hP j a b))

theorem predicate_iSup {I : Type u} {P : I → Name B → B}
    (hP : ∀ j a b, beq a b ⊓ P j a ≤ P j b) :
    ∀ a b, beq a b ⊓ (⨆ j, P j a) ≤ ⨆ j, P j b := by
  intro a b
  rw [inf_iSup_eq]
  exact iSup_mono (fun j => hP j a b)

theorem predicate_compl {P : Name B → B}
    (hP : ∀ a b, beq a b ⊓ P a ≤ P b) :
    ∀ a b, beq a b ⊓ (P a)ᶜ ≤ (P b)ᶜ := by
  intro a b
  apply le_compl_iff_disjoint_right.2
  apply disjoint_iff_inf_le.2
  apply le_trans ?_ (show P a ⊓ (P a)ᶜ ≤ ⊥ by rw [inf_compl_eq_bot])
  apply le_inf
  · have h := hP b a
    rw [beq_symm b a] at h
    exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h
  · exact inf_le_left.trans inf_le_right

theorem predicate_graph (G z : Name B) :
    ∀ a b, beq a b ⊓ mem (pair a z) G ≤ mem (pair b z) G := by
  intro a b
  exact (inf_le_inf_right _ (pair_congr (Γ := beq a b) le_rfl
    (by rw [beq_refl]; exact le_top))).trans (mem_congr_item _ _ _)

end Name

open Name in
/-- The standard von Neumann preset, read directly at original
ordinals; this does not assume an injective symbolic atom bank. -/
noncomputable def ordPreset (a : Ordinal.{u}) : PSet.{u} :=
  ⟨a.ToType,fun i => ordPreset i.toOrd.val⟩
termination_by a
decreasing_by exact i.toOrd.property

theorem ordPreset_mem_of_lt {a b : Ordinal.{u}} (h : a < b) :
    ordPreset a ∈ ordPreset b := by
  have hb : ordPreset b = .mk b.ToType (fun i => ordPreset i.toOrd.val) := by rw [ordPreset]
  rw [hb,PSet.mem_def]
  refine ⟨Ordinal.ToType.mk ⟨a,h⟩,?_⟩
  change PSet.Equiv (ordPreset a)
    (ordPreset ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a,h⟩)).val))
  rw [OrderIso.symm_apply_apply]

theorem ordPreset_inj {a b : Ordinal.{u}} (h : PSet.Equiv (ordPreset a) (ordPreset b)) : a = b := by
  rcases lt_trichotomy a b with hab | he | hba
  · exact (PSet.mem_irrefl _ ((PSet.equiv_iff_mem.1 h).2 (ordPreset_mem_of_lt hab))).elim
  · exact he
  · exact (PSet.mem_irrefl _ ((PSet.equiv_iff_mem.1 h).1 (ordPreset_mem_of_lt hba))).elim

noncomputable def ordLabel (a : Ordinal.{u}) (i : a.ToType) : PSet.{u} := ordPreset i.toOrd.val

theorem ordLabel_inj (a : Ordinal.{u}) (i j : a.ToType)
    (h : PSet.Equiv (ordLabel a i) (ordLabel a j)) : i = j :=
  Ordinal.ToType.mk.symm.injective (Subtype.ext (ordPreset_inj h))

namespace Name
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem check_ordPreset (a : Ordinal.{u}) :
    (check (ordPreset a) : Name B) = .sup a.ToType (fun i => check (ordLabel a i)) (fun _ => ⊤) := by
  rw [ordPreset]; rfl

theorem forallIn_check_ordPreset (a : Ordinal.{u}) (P : Name B → B) :
    ForallIn (check (ordPreset a)) P = ⨅ i : a.ToType, P (check (ordLabel a i)) := by
  rw [check_ordPreset]; simp only [ForallIn,idx,weight,item,top_himp]

theorem existsIn_check_ordPreset (a : Ordinal.{u}) (P : Name B → B) :
    ExistsIn (check (ordPreset a)) P = ⨆ i : a.ToType, P (check (ordLabel a i)) := by
  rw [check_ordPreset]; simp only [ExistsIn,idx,weight,item,top_inf_eq]

end Name
end EastonBV


set_option warningAsError true

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {P L : Type u} [Preorder P] [LinearOrder L]

/-- Fixed ordinal-roster Boolean reading of closed unbounded.
Closure uses exactly the nonzero limit points, testing every
earlier bound before the target ordinal. -/
def clubValue (F : L → PosetRO P) : PosetRO P :=
  (⨅ a : L, ⨆ z : Ioi a, F z.val) ⊓
  (⨅ z : {z : L // IsSuccLimit z},
    ((⨅ a : Iio z.val, ⨆ x : {x : L // a.val < x ∧ x < z.val}, F x.val) ⇨ F z.val))

def pasteClub (Γ : PosetRO P) (F : L → PosetRO P) (x : L) : PosetRO P :=
  (Γ ⊓ F x) ⊔ Γᶜ

omit [LinearOrder L] in
theorem pasteClub_context (Γ : PosetRO P) (F : L → PosetRO P) (x : L) :
    Γ ⊓ pasteClub Γ F x = Γ ⊓ F x := by
  unfold pasteClub
  rw [inf_sup_left,inf_left_idem,inf_compl_eq_bot,sup_bot_eq]

/-- Below the Boolean value of being a club the original name
is unchanged; outside, the full ordinal roster is a valid club.
This turns *any locally named club* into a globally valid one. -/
theorem pasteClub_isClub [NoMaxOrder L] (F : L → PosetRO P) :
    clubValue (pasteClub (clubValue F) F) = ⊤ := by
  let Γ := clubValue F
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro a
    obtain ⟨z,hz⟩ := exists_gt a
    have hA : Γ ≤ ⨆ x : Ioi a, F x.val := inf_le_left.trans (iInf_le _ a)
    have hC : Γ ≤ ⨆ x : Ioi a, pasteClub Γ F x.val := by
      calc
        Γ = Γ ⊓ (⨆ x : Ioi a, F x.val) := (inf_eq_left.2 hA).symm
        _ = ⨆ x : Ioi a, Γ ⊓ F x.val := inf_iSup_eq _ _
        _ ≤ ⨆ x : Ioi a, pasteClub Γ F x.val := iSup_mono (fun _ => le_sup_left)
    have hD : Γᶜ ≤ ⨆ x : Ioi a, pasteClub Γ F x.val :=
      le_iSup_of_le ⟨z,hz⟩ le_sup_right
    exact sup_compl_eq_top.symm.trans_le (sup_le hC hD)
  · apply le_iInf
    intro z
    rw [top_le_iff, himp_eq_top_iff]
    let U := ⨅ a : Iio z.val, ⨆ x : {x : L // a.val < x ∧ x < z.val}, pasteClub Γ F x.val
    show U ≤ pasteClub Γ F z.val
    have hΓ : Γ ⊓ U ≤ (⨅ a : Iio z.val, ⨆ x : {x : L // a.val < x ∧ x < z.val}, F x.val) := by
      apply le_iInf
      intro a
      refine (inf_le_inf_left Γ (iInf_le _ a)).trans ?_
      rw [inf_iSup_eq]
      exact iSup_mono (fun x => (pasteClub_context _ _ x.val).trans_le inf_le_right)
    have hz : Γ ≤ ((⨅ a : Iio z.val, ⨆ x : {x : L // a.val < x ∧ x < z.val}, F x.val) ⇨ F z.val) :=
      inf_le_right.trans (iInf_le _ z)
    have hF : Γ ⊓ U ≤ F z.val := (le_inf (inf_le_left.trans hz) hΓ).trans himp_inf_le
    calc
      U = U ⊓ (Γ ⊔ Γᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
      _ = (Γ ⊓ U) ⊔ (Γᶜ ⊓ U) := by rw [inf_sup_left,inf_comm U Γ,inf_comm U Γᶜ]
      _ ≤ (Γ ⊓ F z.val) ⊔ Γᶜ := sup_le_sup (le_inf inf_le_left hF) inf_le_left

private theorem positive_club_unbounded (F : L → PosetRO P) (hf : clubValue F = ⊤)
    (a : L) (p : P) :
    ∃ q ≤ p, ∃ z > a, q ∈ roSet (F z) := by
  have h₀ : condition p ≤ clubValue F := by rw [hf]; exact le_top
  have h₁ : condition p ≤ ⨅ a : L, ⨆ x : Ioi a,F x.val := h₀.trans inf_le_left
  have h : condition p ≤ ⨆ x : Ioi a,F x.val := h₁.trans (iInf_le _ a)
  obtain ⟨q,hq,x,hx⟩ := condition_choose h
  exact ⟨q,hq,x.val,x.property,(condition_le_iff q (F x.val)).1 hx⟩

private theorem positive_club_limit (F : L → PosetRO P) (hf : clubValue F = ⊤)
    (p : P) (z : L) (hz : IsSuccLimit z)
    (h : ∀ a < z, regularize (fun q => ∃ b, a < b ∧ b < z ∧ q ∈ roSet (F b)) p) :
    p ∈ roSet (F z) := by
  let X (a : Iio z) := {x : L // a.val < x ∧ x < z}
  let W (a : Iio z) := ⨆ x : X a, F x.val
  have hW (a : Iio z) : p ∈ roSet (W a) := by
    apply (roSet_iSup (fun x : X a => F x.val) p).2
    intro r hr
    obtain ⟨q,hq,x,hax,hxz,hqF⟩ := h a.val a.property r hr
    exact ⟨q,hq,⟨x,hax,hxz⟩,hqF⟩
  have h₁ : condition p ≤ ⨅ a, W a := le_iInf
    (fun a => (condition_le_iff p (W a)).2 (hW a))
  let C (z : {z : L // IsSuccLimit z}) :=
    ((⨅ a : Iio z.val, ⨆ x : {x : L // a.val < x ∧ x < z.val}, F x.val) ⇨ F z.val)
  have h₀ : condition p ≤ clubValue F := by rw [hf]; exact le_top
  have h₂ : condition p ≤ ⨅ i, C i := h₀.trans inf_le_right
  have h₃ : condition p ≤ ((⨅ a, W a) ⇨ F z) := h₂.trans (iInf_le C ⟨z,hz⟩)
  exact (condition_le_iff p (F z)).1 ((le_inf h₃ h₁).trans himp_inf_le)

noncomputable def namedClub_from_value (F : L → PosetRO P)
    (hf : clubValue F = ⊤) : NamedClub P L where
  pos x p := p ∈ roSet (F x)
  regular z p := regularize_roSet (F z) p
  unbounded := positive_club_unbounded F hf
  limit := positive_club_limit F hf

end LockedRows

set_option warningAsError true

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "B" => PosetRO Q
local notation "N" => EastonBV.Name B

/-- Direct Boolean stationarity assertion against arbitrary local
club truth, for the original thin-row name. No global assumption
that the club name is well formed is needed. -/
theorem coherent_row_stationary_value (hν : ν.IsRegular)
    (hpow : ν ^< ν ≤ ν) (F : V → B) (a : A) (b : V) :
    clubValue F ≤ ⨆ z : {z : V // b < z ∧ Order.cof (Iio z) = ν},
      pairWord a z.val ⊓ F z.val := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  let : Nonempty V := ⟨b⟩
  have hcof : Order.cof V = τ := DeltaCount.stage_cof hτ
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hcof]; exact one_lt_aleph0.trans_le hτ.aleph0_le))
  let C := namedClub_from_value (pasteClub (clubValue F) F) (pasteClub_isClub F)
  intro p hp
  apply (roSet_iSup _ _).2
  intro r hr
  obtain ⟨q,hq,z,hzb,hcf,hmem,hC⟩ :=
    coherent_named_thin_stationarity hν hpow C a b r
  have hqΓ := (clubValue F : LowerSet Q).lower (hq.trans hr) hp
  have hqF : q ∈ roSet (F z) := by
    have h := (roSet_inf _ _ q).2 ⟨hqΓ,show q ∈ roSet (pasteClub (clubValue F) F z) from hC⟩
    rw [pasteClub_context] at h
    exact ((roSet_inf _ _ q).1 h).2
  exact ⟨q,hq,⟨z,hzb,hcf⟩,(roSet_inf _ _ q).2 ⟨pairWord_pos a z q hmem,hqF⟩⟩

/-- Actual W-name: the thin row restricted to ground points of
cofinality ν. The restriction is part of the name, not a side
assumption in the stationary conclusion. -/
noncomputable def stationaryRowName (a : A) : N :=
  .sup V (fun x => check (ordLabel (succ ν).ord x)) (fun x =>
    if Order.cof (Iio x) = ν then pairWord a x else ⊥)

theorem stationaryRowName_at (a : A) (z : V) :
    mem (check (ordLabel (succ ν).ord z)) (stationaryRowName a) =
      if Order.cof (Iio z) = ν then pairWord a z else ⊥ :=
  ground_indicator_read _ (ordLabel_inj _) _ _

/-- For every genuine W-name C, the Boolean value of its being a
club on the checked successor roster implies a hit in this actual
stationary-row name beyond any prescribed bound. All quantifier
values are over the literal checked ordinal labels. -/
theorem coherent_stationary_row_name_truth (hν : ν.IsRegular) (hpow : ν ^< ν ≤ ν)
    (a : A) (b : V) (C : N) :
    clubValue (fun z : V => mem (check (ordLabel (succ ν).ord z)) C) ≤
      ⨆ z : Ioi b, mem (check (ordLabel (succ ν).ord z.val)) (stationaryRowName a) ⊓
        mem (check (ordLabel (succ ν).ord z.val)) C := by
  refine (coherent_row_stationary_value hν hpow
    (fun z => mem (check (ordLabel (succ ν).ord z)) C) a b).trans ?_
  apply iSup_le
  intro z
  apply le_iSup_of_le ⟨z.val,z.property.1⟩
  rw [stationaryRowName_at,ite_eq_left z.property.2]

end LockedRows
section
namespace EastonGround
open Set Order Cardinal EastonBV EastonBV.Name
variable {P V : Type u} [Preorder P] [LinearOrder V]
local notation "B" => PosetRO P
local notation "N" => Name B

def ordinalTrace (label : V → PSet.{u}) (M : N) (v : V) : B :=
  mem (check (label v)) M

def traceBoundValue (label : V → PSet.{u}) (M : N) (b : V) : B :=
  ⨅ v : Ioi b, (ordinalTrace label M v.val)ᶜ

/-- A genuinely small arbitrary W-name has bounded old ordinal trace
in the actual protected interval. Every potential raw member is
distributed across all checked labels, and the equality bits of
distinct check ordinals are disjoint. No ground-value hypothesis on
the name or assumed bound on the potential labels is used. -/
theorem protected_named_trace_bounded {κ : Cardinal.{u}} (h : Protects P V κ)
    (v₀ : V) (label : V → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (label x) (label y) → x = y)
    (M : N) (hM : #(M.idx) ≤ κ) :
    (⨆ b, traceBoundValue label M b) = ⊤ := by
  classical
  let F (i : M.idx) (x : V) : B := M.weight i ⊓ beq (check (label x)) (M.item i)
  have hD (j : M.idx) (x y : V) (hxy : x ≠ y) : Disjoint (F j x) (F j y) := by
    apply disjoint_iff_inf_le.2
    have hh : F j x ⊓ F j y ≤ beq (check (label x)) (check (label y)) := by
      apply (le_inf (inf_le_left.trans inf_le_right) ?_).trans (beq_trans _ _ _)
      exact (inf_le_right.trans inf_le_right).trans (beq_symm _ _).le
    exact hh.trans (by rw [check_beq,ite_eq_right (fun e => hxy (hinj x y e))])
  choose G hGt hGd hFG using fun j : M.idx => totalize_partial v₀ (F j) (hD j)
  have h0 : CofEvent F = ⊥ := by
    apply bot_unique
    apply le_trans _ (h M.idx hM G hGt hGd).le
    exact iInf_mono (fun _ => iSup_mono (fun j => iSup_mono (fun v => hFG j v.val)))
  have hre (b : V) : (⨆ j : M.idx, ⨆ v : Ioi b, F j v.val) =
      ⨆ v : Ioi b, ordinalTrace label M v.val := iSup_comm
  simpa only [CofEvent,hre,compl_iInf,compl_iSup,compl_bot,traceBoundValue] using
    congrArg (fun u : B => uᶜ) h0

/-- Exact first missing ordinal label of a downward closed trace.
Boundedness is recorded by Boolean join, not by a single globally
old, fixed bound. -/
def traceHeight (t : V → B) (b : V) : B :=
  (⨅ a : Iio b, t a.val) ⊓ (t b)ᶜ

theorem traceHeight_disjoint (t : V → B) (x y : V) (hn : x ≠ y) :
    Disjoint (traceHeight t x) (traceHeight t y) := by
  apply disjoint_iff_inf_le.2
  rcases lt_or_gt_of_ne hn with h | h
  · have h₁ : traceHeight t x ≤ (t x)ᶜ := inf_le_right
    have h₂ : traceHeight t y ≤ t x := inf_le_left.trans (iInf_le (fun a : Iio y => t a.val) ⟨x,h⟩)
    simpa only [compl_inf_eq_bot] using inf_le_inf h₁ h₂
  · have h₁ : traceHeight t x ≤ t y := inf_le_left.trans (iInf_le (fun a : Iio x => t a.val) ⟨y,h⟩)
    have h₂ : traceHeight t y ≤ (t y)ᶜ := inf_le_right
    simpa only [inf_compl_eq_bot] using inf_le_inf h₁ h₂

theorem traceHeight_total [WellFoundedLT V] (t : V → B)
    (hmiss : (⨆ b, (t b)ᶜ) = ⊤) :
    (⨆ b, traceHeight t b) = ⊤ := by
  let E : B := ⨆ b, traceHeight t b
  have H (x : V) : (t x)ᶜ ≤ E := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      have hY : (⨆ a : Iio x, (t a.val)ᶜ) ≤ E := iSup_le (fun a => ih a.val a.property)
      have hK : (t x)ᶜ ≤ (⨆ a : Iio x, (t a.val)ᶜ) ⊔ traceHeight t x := by
        unfold traceHeight
        rw [← compl_iInf,sup_inf_left,compl_sup_eq_top,top_inf_eq]
        exact le_sup_right
      exact hK.trans (sup_le hY (le_iSup (traceHeight t) x))
  exact top_unique (hmiss ▸ iSup_le H)

theorem traceHeight_reconstruct (t : V → B) (anti : Antitone t)
    (ht : (⨆ b, traceHeight t b) = ⊤) (x : V) :
    t x = ⨆ b : Ioi x, traceHeight t b.val := by
  apply le_antisymm
  · have hh : t x = t x ⊓ ⨆ b : V, traceHeight t b := by rw [ht,inf_top_eq]
    rw [hh,inf_iSup_eq]
    apply iSup_le
    intro b
    by_cases hxb : x < b
    · exact inf_le_right.trans (le_iSup (fun b : Ioi x => traceHeight t b.val) ⟨b,hxb⟩)
    · have hb : b ≤ x := le_of_not_gt hxb
      have hbx : traceHeight t b ≤ (t x)ᶜ := inf_le_right.trans (compl_le_compl (anti hb))
      exact (inf_le_inf_left _ hbx).trans (by rw [inf_compl_eq_bot]; exact bot_le)
  · exact iSup_le (fun b => inf_le_left.trans (iInf_le (fun a : Iio b.val => t a.val) ⟨x,b.property⟩))

end EastonGround
namespace LockedRows
open Set Order Cardinal EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "N" => Name (PosetRO Q)

/-- Literal prepared block: no small actual W-name can meet its old
τ-roster unboundedly, irrespective of the interpretation of its entries. -/
theorem coherent_small_named_trace_bounded (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (v₀ : V) (M : N) (hM : #(M.idx) ≤ ν) :
    (⨆ b, traceBoundValue (ordLabel (succ ν).ord) M b) = ⊤ :=
  protected_named_trace_bounded
    (coherent_preparation_middle_protection_gch hν hGCH) v₀
    (ordLabel (succ ν).ord) (ordLabel_inj (succ ν).ord) M hM

end LockedRows


end
section
namespace EastonBV.Name
open Set Order

variable {B I : Type u} [CompleteBooleanAlgebra B]

/-- Mix weighted well-founded names along a small family of Boolean
values, with the individual branch name recovered on its piece. -/
def mix (a : I → B) (x : I → Name B) : Name B :=
  .sup ((i : I) × (x i).idx) (fun z => (x z.1).item z.2)
    (fun z => a z.1 ⊓ (x z.1).weight z.2)

theorem mem_mix (a : I → B) (x : I → Name B) (w : Name B) :
    mem w (mix a x) = ⨆ i, a i ⊓ mem w (x i) := by
  change (⨆ z : (i : I) × (x i).idx,
    (a z.1 ⊓ (x z.1).weight z.2) ⊓ beq w ((x z.1).item z.2)) = _
  rw [iSup_sigma]
  apply iSup_congr
  intro i
  unfold mem
  rw [inf_iSup_eq]
  apply iSup_congr
  intro j
  rw [inf_assoc]

theorem mix_at (a : I → B) (x : I → Name B)
    (h : ∀ i j, i ≠ j → Disjoint (a i) (a j)) (i : I) :
    a i ≤ beq (mix a x) (x i) := by
  apply ext_le
  · intro w
    rw [mem_mix,inf_iSup_eq]
    apply iSup_le
    intro j
    by_cases he : i = j
    · subst j
      exact inf_le_right.trans inf_le_right
    · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
        ((disjoint_iff_inf_le.1 (h i j he)).trans bot_le)
  · intro w
    rw [mem_mix]
    exact le_iSup (fun j => a j ⊓ mem w (x j)) i

end EastonBV.Name

end
section
namespace EastonGround
open Set Order EastonBV EastonBV.Name
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => EastonBV.Name B

theorem condition_disjoint_of_incompatible {p q : P}
    (h : ¬ SparseNames.Compatible p q) : Disjoint (condition p) (condition q) := by
  apply disjoint_iff_inf_le.2
  intro r hr
  obtain ⟨hp,hq⟩ := (roSet_inf _ _ r).1 hr
  obtain ⟨t,ht,htp⟩ := (lower_mem_double _ _).1 hp r le_rfl
  obtain ⟨s,hs,hsq⟩ := (lower_mem_double _ _).1 hq t ht
  exact (h ⟨s,hs.trans htp,hsq⟩).elim

/-- Actual maximum principle for an unbounded existential over all
well-founded W-names in the RO of the original poset. The mixing
family is nevertheless small: use one witness per actual raw
incompatible deciding condition. The predicate is required only
to respect W-name Boolean equality. No semantic forcing or choice
principle has been posited as a new axiom. -/
theorem maximum_name (Φ : N → B)
    (hSub : ∀ x y, beq x y ⊓ Φ x ≤ Φ y) :
    ∃ y : N, Φ y = ⨆ x : N, Φ x := by
  classical
  let U : B := ⨆ x : N, Φ x
  let Decide (p : P) : Prop := p ∈ roSet Uᶜ ∨ ∃ x : N, p ∈ roSet (Φ x)
  have hd : SparseNames.DenseBelow Decide := by
    intro p
    by_cases h : ∃ q ≤ p, ∃ x : N, q ∈ roSet (Φ x)
    · obtain ⟨q,hq,x,hx⟩ := h
      exact ⟨q,hq,Or.inr ⟨x,hx⟩⟩
    · refine ⟨p,le_rfl,Or.inl ((lower_mem_hnot _ _).2 ?_)⟩
      intro q hq hu
      obtain ⟨r,hr,x,hx⟩ := (roSet_iSup_any _ _).1 hu q le_rfl
      exact h ⟨r,hr.trans hq,x,hx⟩
  obtain ⟨C,hC,hAnti,hCover⟩ := SparseNames.exists_deciding_antichain Decide hd
  let a (d : C) := condition d.val
  let empty' : N := .sup PEmpty PEmpty.elim PEmpty.elim
  let w (d : C) : N := if h : ∃ x : N, d.val ∈ roSet (Φ x) then h.choose else empty'
  have hw (d : C) (h : ∃ x : N, d.val ∈ roSet (Φ x)) :
      d.val ∈ roSet (Φ (w d)) := by
    change d.val ∈ roSet (Φ (if h : ∃ x : N, d.val ∈ roSet (Φ x) then h.choose else empty'))
    rw [dite_eq_left h]
    exact h.choose_spec
  have hA (i j : C) (h : i ≠ j) : Disjoint (a i) (a j) :=
    condition_disjoint_of_incompatible (hAnti i.property j.property (fun e => h (Subtype.ext e)))
  let y := Name.mix a w
  refine ⟨y,le_antisymm (le_iSup Φ y) ?_⟩
  intro p hp
  apply (regularize_roSet _ _).1
  intro q hq
  obtain ⟨d,hd,r,hrq,hrd⟩ := hCover q
  have hrU := (U : LowerSet P).lower (hrq.trans hq) hp
  rcases hC d hd with hneg | hpos
  · exact (((lower_mem_hnot _ _).1 hneg) r hrd hrU).elim
  · let i : C := ⟨d,hd⟩
    have hv : a i ≤ beq (w i) y := by
      rw [beq_symm]
      exact Name.mix_at a w hA i
    have hPhi : a i ≤ Φ (w i) := (condition_le_iff _ _).2 (hw i hpos)
    exact ⟨r,hrq,(condition_le_iff _ _).1
      (((condition_mono hrd).trans (le_inf hv hPhi)).trans (hSub _ _))⟩

end EastonGround

end
section
set_option warningAsError true

namespace EastonBV
open Set Order Name
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- First-order membership syntax; bound variables are added in the
zero slot. Quantifiers range over ALL W-names, not a previously
certified bank of syntax codes. -/
inductive SetFormula : ℕ → Type
  | equal {n : ℕ} : Fin n → Fin n → SetFormula n
  | member {n : ℕ} : Fin n → Fin n → SetFormula n
  | bottom {n : ℕ} : SetFormula n
  | impl {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n+1) → SetFormula n

namespace SetFormula
def eval : {n : ℕ} → SetFormula n → (Fin n → Name B) → B
  | _, .equal i j, x => beq (x i) (x j)
  | _, .member i j, x => mem (x i) (x j)
  | _, .bottom, _ => ⊥
  | _, .impl f g, x => eval f x ⇨ eval g x
  | _, .all f, x => ⨅ y : Name B, eval f (Fin.cons y x)

def neg {n : ℕ} (f : SetFormula n) : SetFormula n := .impl f .bottom

def some {n : ℕ} (f : SetFormula (n+1)) : SetFormula n := neg (.all (neg f))

theorem eval_neg {n : ℕ} (f : SetFormula n) (x : Fin n → Name B) :
    eval (neg f) x = (eval f x)ᶜ := by
  change eval f x ⇨ ⊥ = _
  exact himp_bot (eval f x)

theorem eval_some {n : ℕ} (f : SetFormula (n+1)) (x : Fin n → Name B) :
    eval (some f) x = ⨆ y : Name B, eval f (Fin.cons y x) := by
  unfold some
  rw [eval_neg]
  simp only [eval,eval_neg,compl_iInf,compl_compl]

private theorem equal_atom (Γ : B) {a b a' b' : Name B}
    (ha : Γ ≤ beq a a') (hb : Γ ≤ beq b b') :
    Γ ⊓ beq a b ≤ beq a' b' := by
  have h₁ : Γ ⊓ beq a b ≤ beq a' b :=
    (le_inf (inf_le_left.trans (by simpa only [beq_symm a' a] using ha)) inf_le_right).trans
      (beq_trans _ _ _)
  exact (le_inf h₁ (inf_le_left.trans hb)).trans (beq_trans _ _ _)

private theorem mem_atom (Γ : B) {a b a' b' : Name B}
    (ha : Γ ≤ beq a a') (hb : Γ ≤ beq b b') :
    Γ ⊓ mem a b ≤ mem a' b' := by
  have h₁ := (le_inf (inf_le_left.trans ha) inf_le_right).trans (mem_congr_item a a' b)
  have hb' := hb.trans (show beq b b' ≤ sub b b' by rw [beq_iff]; exact inf_le_left)
  exact (le_inf inf_le_left h₁).trans (mem_congr_set hb')

private theorem contextual_eq {Γ a b : B} (h₁ : Γ ⊓ a ≤ b) (h₂ : Γ ⊓ b ≤ a) :
    Γ ⊓ a = Γ ⊓ b :=
  (le_inf inf_le_left h₁).antisymm (le_inf inf_le_left h₂)

private theorem implication_context {Γ a b a' b' : B}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ (a ⇨ b) = Γ ⊓ (a' ⇨ b') := by
  have H (u v u' v' : B) (h₁ : Γ ⊓ u = Γ ⊓ u') (h₂ : Γ ⊓ v = Γ ⊓ v') :
      Γ ⊓ (u ⇨ v) ≤ u' ⇨ v' := by
    apply le_himp_iff.2
    let W := Γ ⊓ (u ⇨ v) ⊓ u'
    have hΓ : W ≤ Γ := inf_le_left.trans inf_le_left
    have hu : W ≤ u := (le_inf hΓ inf_le_right).trans (h₁.symm ▸ inf_le_right)
    have hv : W ≤ v := (le_inf (inf_le_left.trans inf_le_right) hu).trans himp_inf_le
    exact (le_inf hΓ hv).trans (h₂ ▸ inf_le_right)
  exact contextual_eq (H a b a' b' ha hb) (H a' b' a b ha.symm hb.symm)

private theorem iInf_context {I : Type v} {Γ : B} {a b : I → B}
    (h : ∀ i, Γ ⊓ a i = Γ ⊓ b i) :
    Γ ⊓ (⨅ i, a i) = Γ ⊓ (⨅ i, b i) := by
  apply contextual_eq <;> apply le_iInf <;> intro i
  · exact (inf_le_inf_left _ (iInf_le _ i)).trans ((h i).symm ▸ inf_le_right)
  · exact (inf_le_inf_left _ (iInf_le _ i)).trans ((h i) ▸ inf_le_right)

/-- Substitution at the exact Boolean context for arbitrary first
order formulas, including unbounded quantification over the W-name
universe. This is compositional equality, not ZFC soundness. -/
theorem eval_context {n : ℕ} (f : SetFormula n) (Γ : B) (x y : Fin n → Name B)
    (h : ∀ i, Γ ≤ beq (x i) (y i)) : Γ ⊓ eval f x = Γ ⊓ eval f y := by
  induction f with
  | equal i j =>
    apply contextual_eq
    · exact equal_atom Γ (h i) (h j)
    · exact equal_atom Γ (by simpa only [beq_symm (y i) (x i)] using h i)
        (by simpa only [beq_symm (y j) (x j)] using h j)
  | member i j =>
    apply contextual_eq
    · exact mem_atom Γ (h i) (h j)
    · exact mem_atom Γ (by simpa only [beq_symm (y i) (x i)] using h i)
        (by simpa only [beq_symm (y j) (x j)] using h j)
  | bottom => rfl
  | impl f g hf hg =>
    exact implication_context (hf x y h) (hg x y h)
  | all f hf =>
    apply iInf_context
    intro z
    apply hf
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero,beq_refl] using (show Γ ≤ ⊤ from le_top)
    · simpa only [Fin.cons_succ] using h i

end SetFormula
end EastonBV

namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]

/-- The maximum principle applied to genuine unbounded formulas in
the original forcing algebra, with actual well-founded-name witnesses
and no syntactic choice of a bank. -/
theorem formula_exists_name {n : ℕ} (f : SetFormula (n+1)) (x : Fin n → Name (PosetRO P)) :
    ∃ y : Name (PosetRO P), eval f (Fin.cons y x) = eval (SetFormula.some f) x := by
  rw [eval_some]
  apply maximum_name
  intro a b
  have he := eval_context f (beq a b) (Fin.cons a x) (Fin.cons b x) (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero,Fin.cons_zero]
    · rw [Fin.cons_succ,Fin.cons_succ,beq_refl]
      exact le_top)
  exact he.symm ▸ inf_le_right

end EastonGround


end

section
namespace EastonBV.SetFormula
open Set Order Name
variable {C : Type u} [CompleteBooleanAlgebra C]

/-- Relativization to a named set, with the ambient set appended
in the last free slot. A bound variable is still inserted at zero. -/
def limitTo : {n : ℕ} → SetFormula n → SetFormula (n+1)
  | _, .equal i j => .equal i.castSucc j.castSucc
  | _, .member i j => .member i.castSucc j.castSucc
  | _, .bottom => .bottom
  | _, .impl f g => .impl (limitTo f) (limitTo g)
  | n, .all f => .all (.impl (.member 0 (Fin.last (n+1))) (limitTo f))

def evalIn (A : Name C) {n : ℕ} (f : SetFormula n) (x : Fin n → Name C) : C :=
  eval (limitTo f) (Fin.snoc x A)

theorem evalIn_eq (A : Name C) {n : ℕ} (i j : Fin n) (x : Fin n → Name C) :
    evalIn A (.equal i j) x = beq (x i) (x j) := by
  simp only [evalIn,limitTo,eval,Fin.snoc_castSucc]

theorem evalIn_mem (A : Name C) {n : ℕ} (i j : Fin n) (x : Fin n → Name C) :
    evalIn A (.member i j) x = mem (x i) (x j) := by
  simp only [evalIn,limitTo,eval,Fin.snoc_castSucc]

theorem evalIn_all (A : Name C) {n : ℕ} (f : SetFormula (n+1)) (x : Fin n → Name C) :
    evalIn A (.all f) x = ⨅ w : Name C, mem w A ⇨ evalIn A f (Fin.cons w x) := by
  unfold evalIn
  simp only [limitTo,eval,Fin.cons_snoc_eq_snoc_cons,Fin.snoc_last]
  congr 1

theorem evalIn_context (A : Name C) {n : ℕ} (f : SetFormula n) (D : C)
    (x y : Fin n → Name C) (h : ∀ i, D ≤ beq (x i) (y i)) :
    D ⊓ evalIn A f x = D ⊓ evalIn A f y := by
  apply eval_context
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last,Fin.snoc_last,beq_refl]
    exact le_top
  · simpa only [Fin.snoc_castSucc] using h i

end EastonBV.SetFormula

end

section
set_option warningAsError true
namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula
open Set Order
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Both comparisons use all genuine W-names. In the first, witnesses
are restricted to the ambient structure; in the second, to its
substructure. The requirement is scoped to all finite parameter
tuples, not merely canonical tuples of a previously listed roster. -/
def BVTV (A M : N) : Prop :=
  sub M A = ⊤ ∧ ∀ (n : ℕ) (f : SetFormula (n+1)) (x : Fin n → N),
    (⨅ i, mem (x i) M) ⊓ (⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x)) ≤
    ⨆ w : N, mem w M ⊓ evalIn A f (Fin.cons w x)

theorem choose_ambient_formula (A : N) {n : ℕ} (f : SetFormula (n+1))
    (x : Fin n → N) :
    ∃ y : N, mem y A ⊓ evalIn A f (Fin.cons y x) =
      ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x) := by
  apply maximum_name
  intro a b
  let D : B := beq a b
  have he := evalIn_context A f D (Fin.cons a x) (Fin.cons b x) (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero,Fin.cons_zero]
    · rw [Fin.cons_succ,Fin.cons_succ,beq_refl]
      exact le_top)
  apply le_inf
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (mem_congr_item a b A)
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (he.symm ▸ inf_le_right)

structure WBank (P : Type u) [Preorder P] where
  I : Type u
  value : I → Name (PosetRO P)
  coefficient : I → PosetRO P

namespace WBank
variable (A : Name (PosetRO P))
abbrev Query (L : WBank P) : Type u := Σ n : ℕ, SetFormula (n+1) × (Fin n → L.I)
noncomputable def witness (L : WBank P) (q : Query L) : N :=
  Classical.choose (choose_ambient_formula A q.2.1 (L.value ∘ q.2.2))
noncomputable def request (L : WBank P) (q : Query L) : B :=
  (⨅ i, L.coefficient (q.2.2 i)) ⊓
    (mem (witness A L q) A ⊓ evalIn A q.2.1 (Fin.cons (witness A L q) (L.value ∘ q.2.2)))

noncomputable def step (L : WBank P) : WBank P where
  I := L.I ⊕ Query L
  value := Sum.elim L.value (witness A L)
  coefficient := Sum.elim L.coefficient (request A L)

noncomputable def levels (L : WBank P) : ℕ → WBank P
  | 0 => L
  | n+1 => step A (levels L n)

noncomputable def hull (L : WBank P) : N :=
  .sup (Σ m : ℕ, (levels A L m).I)
    (fun i => (levels A L i.1).value i.2)
    (fun i => (levels A L i.1).coefficient i.2)

theorem levels_closed (L : WBank P)
    (hL : ∀ i, L.coefficient i ≤ mem (L.value i) A) (m : ℕ) :
    ∀ i, (levels A L m).coefficient i ≤ mem ((levels A L m).value i) A := by
  induction m with
  | zero => exact hL
  | succ m ih =>
    intro i
    change ((levels A L m).I ⊕ Query (levels A L m)) at i
    cases i with
    | inl i => exact ih i
    | inr q => exact inf_le_right.trans inf_le_left

theorem hull_sub (L : WBank P) (hL : ∀ i, L.coefficient i ≤ mem (L.value i) A) :
    sub (hull A L) A = ⊤ := by
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  rw [top_inf_eq]
  exact levels_closed A L hL i.1 i.2

theorem seed_in_hull (L : WBank P) (i : L.I) :
    L.coefficient i ≤ mem (L.value i) (hull A L) :=
  entry_mem (hull A L) ⟨0, i⟩

noncomputable def stageUp (L : WBank P) (i : ℕ) (d : ℕ) :
    (levels A L i).I → (levels A L (i+d)).I :=
  match d with
  | 0 => id
  | d+1 => fun x => Sum.inl (stageUp L i d x)

theorem stageUp_value (L : WBank P) (i d : ℕ) (j : (levels A L i).I) :
    (levels A L (i+d)).value (stageUp A L i d j) = (levels A L i).value j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact ih

theorem stageUp_coefficient (L : WBank P) (i d : ℕ) (j : (levels A L i).I) :
    (levels A L (i+d)).coefficient (stageUp A L i d j) =
      (levels A L i).coefficient j := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

private theorem split_fin {n : ℕ} (g : Fin (n+1) → B) :
    (⨅ i, g i) = g 0 ⊓ ⨅ i : Fin n, g i.succ := by
  apply le_antisymm
  · exact le_inf (iInf_le _ _) (le_iInf (fun i => iInf_le _ i.succ))
  · apply le_iInf
    intro i
    exact Fin.cases inf_le_left (fun j => inf_le_right.trans (iInf_le _ j)) i

/-- Finite simultaneous localizations of membership. -/
theorem finite_localize {J : Type u} (a : J → B) (e : N → J → B)
    {n : ℕ} (x : Fin n → N) (V : B) :
    (⨅ i, (⨆ j, a j ⊓ e (x i) j)) ⊓ V =
      ⨆ q : Fin n → J, (⨅ i, a (q i) ⊓ e (x i) (q i)) ⊓ V := by
  induction n generalizing V with
  | zero =>
    simp only [iInf_of_empty,top_inf_eq]
    refine le_antisymm ?_ (iSup_le (fun _ => le_rfl))
    exact le_iSup_of_le (fun i => Fin.elim0 i) le_rfl
  | succ n ih =>
    rw [split_fin, inf_assoc, iSup_inf_eq]
    have H (j : J) :
        (a j ⊓ e (x 0) j) ⊓ ((⨅ i : Fin n, ⨆ k, a k ⊓ e (x i.succ) k) ⊓ V) =
        ⨆ q : Fin n → J,
          (a j ⊓ e (x 0) j) ⊓ ((⨅ i : Fin n, a (q i) ⊓ e (x i.succ) (q i)) ⊓ V) := by
      rw [ih (fun i => x i.succ) V, inf_iSup_eq]
    simp_rw [H]
    rw [iSup_sigma']
    apply le_antisymm
    · apply iSup_le
      intro q
      apply le_iSup_of_le (Fin.cons q.1 q.2)
      rw [split_fin]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ac_nf
    · apply iSup_le
      intro q
      apply le_iSup_of_le (⟨q 0, Fin.tail q⟩ : Σ _ : J, Fin n → J)
      rw [split_fin (fun i => a (q i) ⊓ e (x i) (q i))]
      simp only [Fin.tail]
      ac_nf

/-- One safely checked Tarski–Vaught step for arbitrary W-name input,
not an application of a ground model Skolem hull to new names. -/
theorem hull_tv (L : WBank P) (hL : ∀ i, L.coefficient i ≤ mem (L.value i) A) :
    BVTV (P := P) A (hull A L) := by
  refine ⟨hull_sub A L hL, ?_⟩
  intro n f x
  let M := hull A L
  let V : B := ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x)
  change (⨅ i, ⨆ j : M.idx, M.weight j ⊓ beq (x i) (M.item j)) ⊓ V ≤ _
  rw [finite_localize M.weight (fun w j => beq w (M.item j)) x V]
  apply iSup_le
  intro q
  let m : ℕ := Finset.univ.sup (fun i : Fin n => (q i).1)
  have hm : ∀ i, (q i).1 ≤ m := fun i => Finset.le_sup (f := fun j : Fin n => (q j).1) (Finset.mem_univ i)
  let r (i : Fin n) : (levels A L m).I :=
    cast (congrArg (fun d => (levels A L d).I) (Nat.add_sub_of_le (hm i)))
      (stageUp A L (q i).1 (m - (q i).1) (q i).2)
  have hr (i : Fin n) :
      (levels A L m).value (r i) = M.item (q i) ∧
      (levels A L m).coefficient (r i) = M.weight (q i) := by
    let d := m - (q i).1
    have hd : (q i).1+d = m := Nat.add_sub_of_le (hm i)
    have hcast (k : ℕ) (he : (q i).1+d = k) :
        (levels A L k).value (cast (congrArg (fun j => (levels A L j).I) he)
          (stageUp A L (q i).1 d (q i).2)) = M.item (q i) ∧
        (levels A L k).coefficient (cast (congrArg (fun j => (levels A L j).I) he)
          (stageUp A L (q i).1 d (q i).2)) = M.weight (q i) := by
      subst k
      exact ⟨stageUp_value A L _ _ _, stageUp_coefficient A L _ _ _⟩
    exact hcast m hd
  let R := levels A L m
  let Q : Query R := ⟨n, f, r⟩
  let y := witness A R Q
  let x' : Fin n → N := R.value ∘ r
  let D : B := (⨅ i, M.weight (q i) ⊓ beq (x i) (M.item (q i))) ⊓ V
  have hD (i : Fin n) : D ≤ M.weight (q i) ⊓ beq (x i) (M.item (q i)) :=
    inf_le_left.trans (iInf_le _ i)
  have hx (i : Fin n) : D ≤ beq (x i) (x' i) := by
    change D ≤ beq (x i) (R.value (r i))
    rw [(hr i).1]
    exact (hD i).trans inf_le_right
  have hrel (w : N) :
      D ⊓ evalIn A f (Fin.cons w x) = D ⊓ evalIn A f (Fin.cons w x') := by
    apply evalIn_context
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero,beq_refl,le_top]
    · exact hx i
  have hV : D ≤ ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x') := by
    calc
      D ≤ D ⊓ V := le_inf le_rfl inf_le_right
      _ ≤ _ := by
        rw [show V = ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x) from rfl, inf_iSup_eq]
        apply iSup_le
        intro w
        apply le_iSup_of_le w
        apply le_inf
        · exact inf_le_right.trans inf_le_left
        · rw [← inf_assoc, inf_comm D (mem w A),inf_assoc,hrel w]
          exact inf_le_right.trans inf_le_right
  have hy : mem y A ⊓ evalIn A f (Fin.cons y x') =
      ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x') :=
    Classical.choose_spec (choose_ambient_formula A Q.2.1 (R.value ∘ Q.2.2))
  rw [← hy] at hV
  have hreq : D ≤ request A R Q := by
    apply le_inf
    · apply le_iInf
      intro i
      change D ≤ R.coefficient (r i)
      rw [(hr i).2]
      exact (hD i).trans inf_le_left
    · exact hV
  have hin : D ≤ mem y M :=
    hreq.trans (entry_mem M ⟨m+1, Sum.inr Q⟩)
  have he : D ≤ evalIn A f (Fin.cons y x) := by
    exact (le_inf le_rfl (hV.trans inf_le_right)).trans ((hrel y).symm ▸ inf_le_right)
  exact le_iSup_of_le y (le_inf hin he)

end WBank
end EastonGround

end

section
namespace EastonBV.SetFormula

def rawCode : {n : ℕ} → SetFormula n → ℕ
  | _, .equal i j => Nat.pair 0 (Nat.pair i.val j.val)
  | _, .member i j => Nat.pair 1 (Nat.pair i.val j.val)
  | _, .bottom => Nat.pair 2 0
  | _, .impl f g => Nat.pair 3 (Nat.pair (rawCode f) (rawCode g))
  | _, .all f => Nat.pair 4 (rawCode f)

theorem rawCode_injective {n : ℕ} : Function.Injective (@rawCode n) := by
  intro f
  induction f with
  | equal i j =>
    intro g h
    cases g <;> simp [rawCode,Nat.pair_eq_pair] at h
    rename_i a b
    rw [show i = a from Fin.ext h.1, show j = b from Fin.ext h.2]
  | member i j =>
    intro g h
    cases g <;> simp [rawCode,Nat.pair_eq_pair] at h
    rename_i a b
    rw [show i = a from Fin.ext h.1, show j = b from Fin.ext h.2]
  | bottom =>
    intro g h
    cases g <;> simp_all [rawCode,Nat.pair_eq_pair]
  | impl f g hf hg =>
    intro q h
    cases q <;> simp [rawCode,Nat.pair_eq_pair] at h
    rw [hf h.1, hg h.2]
  | all f hf =>
    intro g h
    cases g <;> simp [rawCode,Nat.pair_eq_pair] at h
    rw [hf h]

instance (n : ℕ) : Countable (SetFormula n) :=
  rawCode_injective.countable

end EastonBV.SetFormula

namespace EastonGround.WBank
open Cardinal
variable {P : Type u} [Preorder P]

private theorem stage_sum_bound {I : ℕ → Type u}
    {κ : Cardinal.{u}} (hc : ℵ₀ ≤ κ) (hf : ∀ j, #(I j) ≤ κ) :
    #(Σ j : ℕ, I j) ≤ κ := by
  let e := Equiv.sigmaCongrLeft (β := I) (Equiv.ulift : ULift.{u} ℕ ≃ ℕ)
  rw [← Cardinal.mk_congr e,Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' (by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using hc)
      (ciSup_le' (fun j : ULift.{u} ℕ => hf j.down))).trans
      (le_of_eq (Cardinal.mul_eq_max hc hc |>.trans (max_self κ))))

theorem query_cardinal (L : WBank P) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hL : #(L.I) ≤ κ) : #(Query L) ≤ κ := by
  apply stage_sum_bound (I := fun n => EastonBV.SetFormula (n+1) × (Fin n → L.I)) hκ
  intro n
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,
      Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast] 
  apply (mul_le_mul' ?_ ?_).trans
      (le_of_eq (Cardinal.mul_eq_max hκ hκ |>.trans (max_self κ)))
  · have h := Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable (EastonBV.SetFormula (n+1)))
    exact (Cardinal.lift_le.mpr h).trans (by simpa only [Cardinal.lift_aleph0] using hκ)
  · exact (Cardinal.power_le_power_right hL).trans (by rw [Cardinal.power_natCast]; exact Cardinal.power_nat_le hκ)

theorem levels_cardinal (A : EastonBV.Name (PosetRO P)) (L : WBank P)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hL : #(L.I) ≤ κ) (m : ℕ) :
    #((levels A L m).I) ≤ κ := by
  induction m with
  | zero => exact hL
  | succ m ih =>
    change #((levels A L m).I ⊕ Query (levels A L m)) ≤ κ
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add ih (query_cardinal (levels A L m) hκ ih)).trans
      (le_of_eq (Cardinal.add_eq_max hκ |>.trans (max_self κ)))

theorem hull_cardinal (A : EastonBV.Name (PosetRO P)) (L : WBank P)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hL : #(L.I) ≤ κ) :
    #((hull A L).idx) ≤ κ := by
  change #(Σ m : ℕ, (levels A L m).I) ≤ κ
  exact stage_sum_bound hκ (levels_cardinal A L hκ hL)

end EastonGround.WBank

end

section
namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula Set Order
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

private theorem restr_compl {D a b : B} (h : D ⊓ a = D ⊓ b) :
    D ⊓ aᶜ = D ⊓ bᶜ := by
  have he := congrArg (fun v : B => D ⊓ vᶜ) h
  simpa only [compl_inf,inf_sup_left,inf_compl_self,bot_sup_eq] using he

private theorem evalIn_neg (A : N) {n : ℕ} (f : SetFormula n) (x : Fin n → N) :
    evalIn A (SetFormula.neg f) x = (evalIn A f x)ᶜ := by
  change (evalIn A f x ⇨ ⊥) = _
  exact himp_bot _

/-- Actual Boolean elementarity in the language of membership: all
formulas are internally relativized to the ambient name and the hull
name respectively, and free parameters are arbitrary W-names on the
exact checking context. -/
theorem bvtv_elementary {A M : N} (h : BVTV (P := P) A M)
    {n : ℕ} (f : SetFormula n) (x : Fin n → N) (D : B)
    (hx : ∀ i, D ≤ mem (x i) M) :
    D ⊓ evalIn A f x = D ⊓ evalIn M f x := by
  induction f generalizing D with
  | equal i j => rw [evalIn_eq,evalIn_eq]
  | member i j => rw [evalIn_mem,evalIn_mem]
  | bottom => rfl
  | impl f g hf hg =>
    change D ⊓ (evalIn A f x ⇨ evalIn A g x) =
        D ⊓ (evalIn M f x ⇨ evalIn M g x)
    simp only [himp_eq,inf_sup_left,hg x D hx,restr_compl (hf x D hx)]
  | @all n f hf =>
    let U (X Y : N) : B := ⨆ w : N, mem w X ⊓ (evalIn Y f (Fin.cons w x))ᶜ
    have H₁ : D ⊓ U A A = D ⊓ U M A := by
      apply le_antisymm
      · apply le_inf inf_le_left
        apply (le_inf (inf_le_left.trans (le_iInf hx)) inf_le_right).trans
        simpa only [evalIn_neg] using h.2 n (SetFormula.neg f) x
      · apply inf_le_inf_left
        apply iSup_mono
        intro w
        exact inf_le_inf_right _ (by simpa only [top_inf_eq,h.1] using
          (mem_congr_set (z := w) (le_refl (sub M A))))
    have H₂ : D ⊓ U M A = D ⊓ U M M := by
      unfold U
      rw [inf_iSup_eq,inf_iSup_eq]
      congr 1
      funext w
      rw [← inf_assoc,← inf_assoc]
      apply restr_compl
      apply hf (Fin.cons w x) (D ⊓ mem w M)
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Fin.cons_zero] using (inf_le_right : D ⊓ mem w M ≤ mem w M)
      · simpa only [Fin.cons_succ] using inf_le_left.trans (hx i)
    have he (X : N) : evalIn X (.all f) x = (U X X)ᶜ := by
      apply compl_injective
      rw [compl_compl,evalIn_all,compl_iInf]
      unfold U
      simp only [compl_himp,_root_.sdiff_eq]
    rw [he A,he M,restr_compl (H₁.trans H₂)]

end EastonGround

end

section
namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula Set Order Cardinal
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

def WBank.fromNames (A : N) {I : Type u} (x : I → N) : WBank P :=
  ⟨I, x, fun i => mem (x i) A⟩

/-- Packed earlier iteration, actual named graph, stationary family,
and any other named bookkeeping parameters can be used together. A
parameter need not have a fixed ground interpretation; the assertion
retains precisely the context on which that name is in the ambient
membership structure. -/
theorem actual_small_elementary_named_hull (A : N)
    {I : Type u} (x : I → N) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) :
    ∃ M : N, #(M.idx) ≤ κ ∧ sub M A = ⊤ ∧
      (∀ i, mem (x i) A ≤ mem (x i) M) ∧
      ∀ (n : ℕ) (f : SetFormula n) (v : Fin n → N) (D : B),
        (∀ i, D ≤ mem (v i) M) → D ⊓ evalIn A f v = D ⊓ evalIn M f v := by
  let L := WBank.fromNames A x
  let M := WBank.hull A L
  have ht := WBank.hull_tv A L (fun _ => le_rfl)
  exact ⟨M, WBank.hull_cardinal A L hκ hI, ht.1, WBank.seed_in_hull A L,
    fun _ f v D h => bvtv_elementary ht f v D h⟩

def WBank.join (L K : WBank P) : WBank P :=
  ⟨L.I ⊕ K.I, Sum.elim L.value K.value, Sum.elim L.coefficient K.coefficient⟩

def WBank.fromSet (A : N) (x : N) : WBank P :=
  ⟨x.idx, x.item, fun i => x.weight i ⊓ mem (x.item i) A⟩

theorem WBank.fromSet_safe (A x : N) (i : (WBank.fromSet A x).I) :
    (WBank.fromSet A x).coefficient i ≤ mem ((WBank.fromSet A x).value i) A :=
  inf_le_right

/-- At an actual successor, the entire preceding elementary set is
retained, as elements, not as a finite selection of its original generators.
The new proper-prefix history is also inserted as one actual named set. -/
theorem actual_elementary_named_successor (A M history : N)
    {I : Type u} (x : I → N) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hM : #(M.idx) ≤ κ)
    (hsub : sub M A = ⊤) :
    ∃ M' : N, #(M'.idx) ≤ κ ∧ sub M M' = ⊤ ∧
      mem history A ≤ mem history M' ∧
      (∀ i, mem (x i) A ≤ mem (x i) M') ∧ BVTV (P := P) A M' := by
  let K := WBank.fromSet A M
  let L := WBank.fromNames A (fun i : Option I => i.elim history x)
  let R := WBank.join K L
  let H := WBank.hull A R
  have hR : ∀ i, R.coefficient i ≤ mem (R.value i) A := by
    intro i
    rcases i with i | i
    · exact WBank.fromSet_safe A M i
    · exact le_rfl
  have hsize : #(R.I) ≤ κ := by
    change #(M.idx ⊕ Option I) ≤ κ
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    have hOpt : #(Option I) ≤ κ := by
      rw [Cardinal.mk_option]
      exact (add_le_add hI (le_rfl : (1 : Cardinal.{u}) ≤ 1)).trans (le_of_eq (Cardinal.add_one_eq hκ))
    exact (add_le_add hM hOpt).trans
      (le_of_eq ((Cardinal.add_eq_max hκ).trans (max_self κ)))
  have hRetain : sub M H = ⊤ := by
    apply top_unique
    apply le_iInf
    intro i
    apply le_himp_iff.2
    rw [top_inf_eq]
    have hs : M.weight i ≤ mem (M.item i) A := by
      have := sub_apply (le_of_eq hsub.symm) i
      simpa only [top_inf_eq] using this
    exact (le_inf le_rfl hs).trans (WBank.seed_in_hull A R (Sum.inl i))
  exact ⟨H, WBank.hull_cardinal A R hκ hsize, hRetain,
    WBank.seed_in_hull A R (Sum.inr none),
    fun i => WBank.seed_in_hull A R (Sum.inr (some i)), WBank.hull_tv A R hR⟩

end EastonGround

end

section
namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula Set Order Cardinal
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

def namedUnion {I : Type u} (M : I → N) : N :=
  .sup (Σ i : I, (M i).idx) (fun i => (M i.1).item i.2) (fun i => (M i.1).weight i.2)

theorem namedUnion_mem {I : Type u} (M : I → N) (w : N) :
    mem w (namedUnion M) = ⨆ i : I, mem w (M i) := by
  unfold namedUnion mem
  exact iSup_sigma

theorem namedUnion_includes {I : Type u} (M : I → N) (i : I) :
    sub (M i) (namedUnion M) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro j
  apply le_himp_iff.2
  rw [top_inf_eq,namedUnion_mem]
  exact le_iSup_of_le i (entry_mem (M i) j)

theorem namedUnion_le {I : Type u} (M : I → N) (A : N)
    (h : ∀ i, sub (M i) A = ⊤) :
    sub (namedUnion M) A = ⊤ := by
  apply top_unique
  apply le_iInf
  intro j
  apply le_himp_iff.2
  rw [top_inf_eq]
  have hs := sub_apply (i := j.2) (y := A) (x := M j.1) (le_of_eq (h j.1).symm)
  rw [top_inf_eq] at hs
  exact hs

/-- Actual unions of increasing names preserve internal elementarity;
each finite tuple may change its supplying indices across the Boolean
context. Used at limit stations, not assumed from ground hulls. -/
theorem namedUnion_bvtv {I : Type u} (M : I → N) (A : N)
    (h : ∀ i, BVTV (P := P) A (M i))
    (dir : ∀ {n : ℕ} (q : Fin n → I), ∃ j, ∀ i, sub (M (q i)) (M j) = ⊤) :
    BVTV (P := P) A (namedUnion M) := by
  refine ⟨namedUnion_le M A (fun i => (h i).1), ?_⟩
  intro n f x
  let V : B := ⨆ w : N, mem w A ⊓ evalIn A f (Fin.cons w x)
  simp only [namedUnion_mem]
  change (⨅ i, ⨆ j, mem (x i) (M j)) ⊓ V ≤ _
  have he := WBank.finite_localize (P := P) (fun _ : I => ⊤) (fun w j => mem w (M j)) x V
  simp only [top_inf_eq] at he
  rw [he]
  apply iSup_le
  intro q
  obtain ⟨j,hj⟩ := dir q
  have hu (i : Fin n) : mem (x i) (M (q i)) ≤ mem (x i) (M j) := by
    have hh := mem_congr_set (z := x i) (le_refl (sub (M (q i)) (M j)))
    rwa [hj i,top_inf_eq] at hh
  refine (inf_le_inf_right V (iInf_mono hu)).trans ((h j).2 n f x |>.trans ?_)
  apply iSup_mono
  intro w
  exact inf_le_inf_right _ (le_iSup (fun i => mem w (M i)) j)

theorem namedUnion_cardinal {I : Type u} (M : I → N) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hM : ∀ i, #((M i).idx) ≤ κ) :
    #((namedUnion M).idx) ≤ κ := by
  change #(Σ i : I, (M i).idx) ≤ κ
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' hi (ciSup_le' hM)).trans
      (le_of_eq ((Cardinal.mul_eq_max hκ hκ).trans (max_self κ))))

end EastonGround

end

section
namespace EastonGround.WBank
open EastonBV EastonBV.Name EastonBV.SetFormula Set Order
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Reindexing of genuine weighted seeds. No injectivity is needed.
A later bank has additional seeds but preserves the original witnesses
literally when the underlying tuple of W-names agrees. -/
structure ExactMap (L K : WBank P) where
  index : L.I → K.I
  value (i) : K.value (index i) = L.value i
  coefficient (i) : K.coefficient (index i) = L.coefficient i

namespace ExactMap

def sendQuery {L K : WBank P} (f : ExactMap L K) (q : Query L) : Query K :=
  ⟨q.1,q.2.1,f.index ∘ q.2.2⟩

theorem witness_match (A : N) {L K : WBank P} (f : ExactMap L K) (q : Query L) :
    witness A K (sendQuery f q) = witness A L q := by
  have hx : K.value ∘ f.index ∘ q.2.2 = L.value ∘ q.2.2 :=
    funext (fun i => f.value (q.2.2 i))
  change Classical.choose (choose_ambient_formula A q.2.1 (K.value ∘ f.index ∘ q.2.2)) = _
  rw [hx]
  rfl

theorem request_match (A : N) {L K : WBank P} (f : ExactMap L K) (q : Query L) :
    request A K (sendQuery f q) = request A L q := by
  have hx : K.value ∘ f.index ∘ q.2.2 = L.value ∘ q.2.2 :=
    funext (fun i => f.value (q.2.2 i))
  have hc : (⨅ i, K.coefficient (f.index (q.2.2 i))) = (⨅ i, L.coefficient (q.2.2 i)) :=
    iInf_congr (fun i => f.coefficient (q.2.2 i))
  change (⨅ i, K.coefficient (f.index (q.2.2 i))) ⊓
    (mem (witness A K (sendQuery f q)) A ⊓
      evalIn A q.2.1 (Fin.cons (witness A K (sendQuery f q)) (K.value ∘ f.index ∘ q.2.2))) = _
  rw [hc,witness_match A f q,hx]
  rfl

noncomputable def stepMap (A : N) {L K : WBank P} (f : ExactMap L K) :
    ExactMap (step A L) (step A K) where
  index := Sum.map f.index (sendQuery f)
  value i := by
    rcases i with i | q
    · exact f.value i
    · exact witness_match A f q
  coefficient i := by
    rcases i with i | q
    · exact f.coefficient i
    · exact request_match A f q

noncomputable def levelMap (A : N) {L K : WBank P} (f : ExactMap L K) (n : ℕ) :
    ExactMap (levels A L n) (levels A K n) :=
  match n with
  | 0 => f
  | d+1 => stepMap A (levelMap A f d)

theorem hull_sub (A : N) {L K : WBank P} (f : ExactMap L K) :
    sub (hull A L) (hull A K) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro j
  apply le_himp_iff.2
  rw [top_inf_eq]
  let q : (hull A K).idx := ⟨j.1,(levelMap A f j.1).index j.2⟩
  have h := entry_mem (hull A K) q
  change (levels A K j.1).coefficient ((levelMap A f j.1).index j.2) ≤
    mem ((levels A K j.1).value ((levelMap A f j.1).index j.2)) (hull A K) at h
  rw [(levelMap A f j.1).coefficient j.2,(levelMap A f j.1).value j.2] at h
  exact h

end ExactMap

/-- Actual finite availability for canonical named hulls. Every
weighted W-name entry arises from one earlier bank once each finite
family of earlier entries can be moved to a common earlier bank.
The independently chosen lookup values do not depend on raw slot indices. -/
theorem levels_captured (A : N) {J : Type u} [LinearOrder J]
    (base : J → WBank P) (target : WBank P)
    (forward : ∀ ⦃i j⦄, i ≤ j → ExactMap (base i) (base j))
    (seed : ∀ x : target.I, ∃ (j : J) (y : (base j).I),
      (base j).value y = target.value x ∧ (base j).coefficient y = target.coefficient x)
    (j₀ : J) (n : ℕ) :
    ∀ x : (levels A target n).I, ∃ (j : J) (y : (levels A (base j) n).I),
      (levels A (base j) n).value y = (levels A target n).value x ∧
      (levels A (base j) n).coefficient y = (levels A target n).coefficient x := by
  classical
  induction n with
  | zero => exact seed
  | succ n ih =>
    intro x
    change (levels A target n).I ⊕ Query (levels A target n) at x
    rcases x with x | q
    · obtain ⟨j,y,hv,hc⟩ := ih x
      exact ⟨j,Sum.inl y,hv,hc⟩
    · let T := levels A target n
      let E (i : Fin q.1) := ih (q.2.2 i)
      choose j y hyv hyc using E
      have ext (k : ℕ) (g : Fin k → J) : ∃ v : J, ∀ i, g i ≤ v := by
        induction k with
        | zero => exact ⟨j₀, fun i => i.elim0⟩
        | succ k ih =>
          obtain ⟨v,hv⟩ := ih (fun i => g i.succ)
          exact ⟨max (g 0) v, fun i => Fin.cases (le_max_left _ _)
            (fun k => (hv k).trans (le_max_right _ _)) i⟩
      obtain ⟨v,hv⟩ := ext q.1 j
      let f (i : Fin q.1) := ExactMap.levelMap A (forward (hv i)) n
      let u (i : Fin q.1) : (levels A (base v) n).I := (f i).index (y i)
      have hU (i) : (levels A (base v) n).value (u i) = T.value (q.2.2 i) :=
        ((f i).value (y i)).trans (hyv i)
      have hC (i) : (levels A (base v) n).coefficient (u i) = T.coefficient (q.2.2 i) :=
        ((f i).coefficient (y i)).trans (hyc i)
      let z : Query (levels A (base v) n) := ⟨q.1,q.2.1,u⟩
      have hFun : (levels A (base v) n).value ∘ u = T.value ∘ q.2.2 := funext hU
      have hW : witness A (levels A (base v) n) z = witness A T q := by
        change Classical.choose (choose_ambient_formula A q.2.1
          ((levels A (base v) n).value ∘ u)) = _
        rw [hFun]
        rfl
      refine ⟨v,Sum.inr z,hW,?_⟩
      change request A (levels A (base v) n) z = request A T q
      change (⨅ i, (levels A (base v) n).coefficient (u i)) ⊓
        (mem (witness A (levels A (base v) n) z) A ⊓
          evalIn A q.2.1 (Fin.cons (witness A (levels A (base v) n) z)
            ((levels A (base v) n).value ∘ u))) = _
      rw [iInf_congr hC,hW,hFun]
      rfl

theorem hull_captured (A : N) {J : Type u} [LinearOrder J]
    (base : J → WBank P) (target : WBank P)
    (forward : ∀ ⦃i j⦄, i ≤ j → ExactMap (base i) (base j))
    (seed : ∀ x : target.I, ∃ (j : J) (y : (base j).I),
      (base j).value y = target.value x ∧ (base j).coefficient y = target.coefficient x)
    (j₀ : J) :
    sub (hull A target) (namedUnion (fun j => hull A (base j))) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro q
  apply le_himp_iff.2
  rw [top_inf_eq,namedUnion_mem]
  obtain ⟨j,y,hy,hc⟩ := levels_captured A base target forward seed j₀ q.1 q.2
  apply le_iSup_of_le j
  have h := entry_mem (hull A (base j)) (⟨q.1,y⟩ : (hull A (base j)).idx)
  change (levels A (base j) q.1).coefficient y ≤
      mem ((levels A (base j) q.1).value y) (hull A (base j)) at h
  rw [hy,hc] at h
  exact h

end EastonGround.WBank

end

section
namespace EastonGround
open EastonBV EastonBV.Name EastonBV.SetFormula Set Order Cardinal
variable {P V : Type u} [Preorder P] [LinearOrder V]
local notation "B" => PosetRO P
local notation "N" => Name B

def cutNames (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u}) (b : V) : WBank P :=
  WBank.fromNames A (Sum.elim x (fun v : Iio b => check (label v.val)))

noncomputable def cutHull (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u}) (b : V) : N :=
  WBank.hull A (cutNames A x label b)

def cutNames_mono (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    {a b : V} (h : a ≤ b) : WBank.ExactMap (cutNames A x label a) (cutNames A x label b) where
  index := Sum.map id (fun v => ⟨v.val,v.property.trans_le h⟩)
  value i := by cases i <;> rfl
  coefficient i := by cases i <;> rfl

theorem cutHull_sub (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    {a b : V} (h : a ≤ b) : sub (cutHull A x label a) (cutHull A x label b) = ⊤ :=
  WBank.ExactMap.hull_sub A (cutNames_mono A x label h)

theorem cutHull_cardinal (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    (b : V) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hb : #(Iio b) ≤ κ) :
    #((cutHull A x label b).idx) ≤ κ := by
  apply WBank.hull_cardinal _ _ hκ
  change #(I ⊕ Iio b) ≤ κ
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hI hb).trans (le_of_eq (Cardinal.add_eq_max hκ |>.trans (max_self κ)))

theorem cutHull_tv (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u}) (b : V) :
    BVTV (P := P) A (cutHull A x label b) :=
  WBank.hull_tv A _ (fun _ => le_rfl)

theorem cutHull_seeds (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    (b : V) (i : I) :
    mem (x i) A ≤ mem (x i) (cutHull A x label b) :=
  WBank.seed_in_hull A (cutNames A x label b) (Sum.inl i)

theorem cutHull_all_earlier (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    {a b : V} (h : a < b) :
    mem (check (label a)) A ≤ mem (check (label a)) (cutHull A x label b) :=
  WBank.seed_in_hull A (cutNames A x label b) (Sum.inr (⟨a,h⟩ : Iio b))

/-- The initial-segment hull is genuinely continuous at limit
cuts. This proof follows finite support of concrete Skolem terms,
not closure under a fresh ground-model Skolem choice. -/
theorem cutHull_cont (A : N) {I : Type u} (x : I → N) (label : V → PSet.{u})
    (b : V) (hb : IsSuccLimit b) :
    beq (cutHull A x label b) (namedUnion (fun a : Iio b => cutHull A x label a.val)) = ⊤ := by
  have hp := WBank.hull_captured A (fun a : Iio b => cutNames A x label a.val)
    (cutNames A x label b) (fun {i j} h => cutNames_mono A x label (a := i.val) (b := j.val) (show i.val ≤ j.val from h))
  obtain ⟨s,hs⟩ := not_isMin_iff.1 hb.not_isMin
  have hB : ∀ t : (cutNames A x label b).I, ∃ a : Iio b,
      ∃ y : (cutNames A x label a.val).I,
        (cutNames A x label a.val).value y = (cutNames A x label b).value t ∧
        (cutNames A x label a.val).coefficient y = (cutNames A x label b).coefficient t := by
    intro t
    change I ⊕ Iio b at t
    rcases t with t | t
    · exact ⟨⟨s,hs⟩,Sum.inl t,rfl,rfl⟩
    · have huv : ∃ c, t.val < c ∧ c < b := by
        by_contra! h
        exact hb.isSuccPrelimit t.val ⟨t.property,fun c htc hcb => (not_lt_of_ge (h c htc)) hcb⟩
      obtain ⟨c,h₁,h₂⟩ := huv
      exact ⟨⟨c,h₂⟩,Sum.inr (⟨t.val,h₁⟩ : Iio c),rfl,rfl⟩
  have h₁ : sub (cutHull A x label b) (namedUnion (fun a : Iio b => cutHull A x label a.val)) = ⊤ :=
    hp hB (⟨s,hs⟩ : Iio b)
  rw [beq_iff,h₁,namedUnion_le _ _ (fun a : Iio b => cutHull_sub A x label a.property.le),top_inf_eq]

end EastonGround

end

section
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "I" => DeltaCount.Stage ν
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν
local notation "B" => PosetRO Q
local notation "N" => Name B

def boundedTraceWindowGood (F : V → V → PosetRO Q) (p : Q) (b : V) (i : I)
    (past : ∀ j, j < i → CoherentWindowStep A ν) (g : CoherentWindowStep A ν) : Prop :=
  ∃ hp : g.cond ≤ p.val.1,
    b < g.lo ∧ g.lo < g.hi ∧
    condition (putTop p g.cond hp) ≤ F g.lo g.hi ∧
    ∀ j (hj : j < i), g.cond ≤ (past j hj).cond ∧ (past j hj).hi < g.lo ∧
      payload (past j hj).cond ⊆ Iio g.lo

theorem next_boundedTraceWindowStep (hν : ν.IsRegular) 
    (F : V → V → PosetRO Q) (hF : ∀ a p, ∃ (t : Top) (ht : t ≤ p.val.1) (b : V), a < b ∧
      condition (putTop p t ht) ≤ F a b) (p : Q) (b : V) (i : I) (f : Iio i → CoherentWindowStep A ν)
    (hp : ∀ j, (f j).cond ≤ p.val.1) (hm : Antitone (fun j => (f j).cond)) :
    ∃ g, boundedTraceWindowGood F p b i (fun j hj => f ⟨j,hj⟩) g := by
  classical
  let τ := succ ν
  have hR : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hR
  have hCof : Order.cof V = τ := DeltaCount.stage_cof hR
  let : Nonempty V := ⟨b⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hCof]; exact one_lt_aleph0.trans_le hR.aleph0_le))
  have hJ : #(Iio i) < τ := (DeltaCount.stage_initial_small i).trans (lt_succ ν)
  obtain ⟨r,hr,hf⟩ := lowerBound_below_wellOrder (row_closedBelow hR) hJ (fun j => (f j).cond) hm hp
  let P := payload r ∪ range (fun j => (f j).hi)
  have hP : #P < τ := (mk_union_le _ _).trans_lt (add_lt_of_lt hR.aleph0_le
    (payload_card_lt hR r) (Cardinal.mk_range_le.trans_lt hJ))
  obtain ⟨u,hu⟩ : BddAbove P := BddAbove.of_not_isCofinal
    (fun h => (hP.trans_eq hCof.symm).not_ge (cof_le h))
  obtain ⟨a,ha⟩ := exists_gt (max u b)
  obtain ⟨t,ht,c,hac,hWindow⟩ := hF a (putTop p r hr)
  refine ⟨⟨t,a,c⟩,ht.trans hr,(le_max_right _ _).trans_lt ha,hac,hWindow,?_⟩
  intro j hj
  refine ⟨ht.trans (hf ⟨j,hj⟩),?_,?_⟩
  · exact (hu (Or.inr (mem_range_self ⟨j,hj⟩))).trans_lt ((le_max_left _ _).trans_lt ha)
  · intro x hx
    exact (hu (Or.inl (payload_mono (hf ⟨j,hj⟩) hx))).trans_lt ((le_max_left _ _).trans_lt ha)

theorem coherent_bounded_trace_windows (hν : ν.IsRegular) 
    (F : V → V → PosetRO Q) (hF : ∀ a p, ∃ (t : Top) (ht : t ≤ p.val.1) (b : V), a < b ∧
      condition (putTop p t ht) ≤ F a b) (p : Q) (b : V) :
    ∃ f : I → CoherentWindowStep A ν,
      ∀ i, boundedTraceWindowGood F p b i (fun j _ => f j) (f i) := by
  classical
  let step (i : I) (past : ∀ j, j < i → CoherentWindowStep A ν) : CoherentWindowStep A ν :=
    if h : ∃ g, boundedTraceWindowGood F p b i past g then h.choose else ⟨p.val.1,b,b⟩
  let f := (wellFounded_lt (α := I)).fix step
  refine ⟨f,?_⟩
  intro i
  refine (wellFounded_lt (α := I)).induction
    (C := fun i => boundedTraceWindowGood F p b i (fun j _ => f j) (f i)) i ?_
  intro i ih
  have he : ∃ g, boundedTraceWindowGood F p b i (fun j _ => f j) g := by
    apply next_boundedTraceWindowStep hν F hF p b i (fun j => f j.val)
      (fun j => (ih j.val (mem_Iio.1 j.property)).choose)
    intro j k hjk
    rcases hjk.lt_or_eq with h | h
    · exact ((ih k.val (mem_Iio.1 k.property)).choose_spec.2.2.2 j.val h).1
    · exact h ▸ le_rfl
  have hfix : f i = he.choose := by
    show (wellFounded_lt (α := I)).fix step i = _
    rw [(wellFounded_lt (α := I)).fix_eq]
    exact dite_eq_left he
  rw [hfix]
  exact he.choose_spec

/-- A genuine top fusion gives a limit of club windows, with a
single fixed finite-ordinal upper bound for each earlier lower
bound. All such windows remain valid below the same fused top. -/
theorem coherent_bounded_trace_limit (hν : ν.IsRegular) 
    (F : V → V → PosetRO Q) (hF : ∀ a p, ∃ (t : Top) (ht : t ≤ p.val.1) (b : V), a < b ∧
      condition (putTop p t ht) ≤ F a b) (p : Q) (b : V) :
    ∃ (z : V) (t : Top) (ht : t ≤ p.val.1), b < z ∧ Order.cof (Iio z) = ν ∧
      z ∉ payload t ∧
      ∀ y < z, ∃ a < z, ∃ c < z, y < a ∧ condition (putTop p t ht) ≤ F a c := by
  classical
  let τ := succ ν
  have hR : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : Nonempty I := ⟨Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2
    (aleph0_pos.trans_le hν.aleph0_le)⟩⟩
  let : NoMaxOrder I := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [DeltaCount.stage_cof hν]; exact one_lt_aleph0.trans_le hν.aleph0_le))
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hR
  have hI : #I < τ := (Cardinal.mk_ord_toType ν).trans_lt (lt_succ ν)
  have hV : Order.cof V = τ := DeltaCount.stage_cof hR
  obtain ⟨f,hf⟩ := coherent_bounded_trace_windows hν F hF p b
  let g (i : I) := (f i).lo
  have hg : StrictMono g := by
    intro i j hij
    exact (hf i).choose_spec.2.1.trans (((hf j).choose_spec.2.2.2 i hij).2.1)
  let R (i : I) := (f i).cond
  have hanti : Antitone R := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact ((hf j).choose_spec.2.2.2 i h).1
    · exact h ▸ le_rfl
  have hDir : DirectedBelow R := fun i j =>
    ⟨max i j,hanti (le_max_left _ _),hanti (le_max_right _ _)⟩
  let t := rowUnion hR hI R
  have hti i : t ≤ R i := rowUnion_stronger hR hI hDir i
  let i₀ : I := Classical.choice inferInstance
  have htp : t ≤ p.val.1 := (hti i₀).trans (hf i₀).choose
  have hbound : BddAbove (range g) := BddAbove.of_not_isCofinal (fun h =>
    ((Cardinal.mk_range_le.trans_lt hI).trans_eq hV.symm).not_ge (cof_le h))
  obtain ⟨z,hz,hmin⟩ := (wellFounded_lt (α := V)).has_min _ hbound
  have hzL : IsLUB (range g) z := ⟨hz,fun v hv => le_of_not_gt (hmin v hv)⟩
  have hhi (i : I) : (f i).hi < z := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (((hf j).choose_spec.2.2.2 i hj).2.1).trans_le (hz (mem_range_self j))
  have hlo (i : I) : g i < z := (hf i).choose_spec.2.1.trans (hhi i)
  have hzB : b < z := (hf i₀).choose_spec.1.trans (hlo i₀)
  let liftg (i : I) : Iio z := ⟨g i,hlo i⟩
  have hLift : StrictMono liftg := fun i j h => hg h
  have hLiftC : IsCofinal (range liftg) := by
    intro x
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_isLUB_iff hzL).1 x.property
    exact ⟨liftg i,mem_range_self _,hi.le⟩
  have hzCo : Order.cof (Iio z) = ν :=
    (Order.cof_congr_of_strictMono hLift hLiftC).symm.trans (DeltaCount.stage_cof hν)
  have hNew : z ∉ payload t := by
    intro h
    obtain ⟨r,hr⟩ := mem_iUnion.1 h
    obtain ⟨i,hi⟩ := mem_iUnion.1 hr
    obtain ⟨j,hj⟩ := exists_gt i
    exact ((((hf j).choose_spec.2.2.2 i hj).2.2 (mem_iUnion.2 ⟨r,hi⟩)) : z < g j).not_ge
      (hz (mem_range_self j))
  refine ⟨z,t,htp,hzB,hzCo,hNew,?_⟩
  intro y hy
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_isLUB_iff hzL).1 hy
  refine ⟨g i,hlo i,(f i).hi,hhi i,hi,?_⟩
  exact (condition_mono (putTop_mono p htp (hf i).choose (hti i))).trans
    (hf i).choose_spec.2.2.1

end LockedRows

end

section
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows A ν
local notation "Top" => TopRows A ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- The lower coordinate is genuinely unchanged while the top decides
a uniform bound for the entire arbitrary small W-name. -/
theorem coherent_trace_pure_bound (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (M : N) (hM : #(M.idx) ≤ ν) (p : Q) (a : V) :
    ∃ (t : Top) (ht : t ≤ p.val.1) (b : V), a < b ∧
      condition (putTop p t ht) ≤ traceBoundValue L M b := by
  classical
  let τ := succ ν
  have hτ : τ.IsRegular := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hcof : Order.cof V = τ := DeltaCount.stage_cof hτ
  let : Nonempty V := ⟨a⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [hcof]; exact one_lt_aleph0.trans_le hτ.aleph0_le))
  let F := traceBoundValue (P := Q) L M
  have hF : (⨆ b, F b) = ⊤ := coherent_small_named_trace_bounded hν hGCH a M hM
  obtain ⟨t,ht,S,hS,hRead⟩ := coherent_small_decision_bank hν
    (DeltaCount.regular_small_power_of_local_gch hν hGCH).le p F (hF.symm ▸ le_top)
  obtain ⟨c,hc⟩ : BddAbove S := BddAbove.of_not_isCofinal
    (fun h => (hS.trans_eq hcof.symm).not_ge (cof_le h))
  obtain ⟨b,hb⟩ := exists_gt (max a c)
  refine ⟨t,ht,b,(le_max_left _ _).trans_lt hb, ?_⟩
  apply (condition_le_iff _ _).2
  apply (regularize_roSet _ _).1
  intro r hr
  obtain ⟨s,hs,v,hv,hsv⟩ := hRead r hr
  have hvb : v ≤ b := (hc hv).trans ((le_max_right _ _).trans hb.le)
  refine ⟨s,hs,(condition_le_iff _ _).1 (hsv.trans ?_)⟩
  apply le_iInf
  intro w
  exact iInf_le (fun w : Ioi v => (ordinalTrace L M w.val)ᶜ)
    (⟨w.val,hvb.trans_lt w.property⟩ : Ioi v)

/-- One stationary station in the original coherent forcing. The
small name family may be constructed afresh from actual arbitrary
graph/prefix parameters. Trace continuity and seed guards are relative
to this family, not properties postulated of the entire forcing. -/
theorem coherent_stationary_exact_trace (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (M : V → N) (hM : ∀ i, #((M i).idx) ≤ ν)
    (seed : ∀ {x z : V}, x < z → ordinalTrace L (M z) x = ⊤)
    (mono : ∀ x, Monotone (fun i => ordinalTrace L (M i) x))
    (cont : ∀ z : V, IsSuccLimit z → ∀ x : V, ordinalTrace L (M z) x =
      ⨆ i : Iio z, ordinalTrace L (M i.val) x)
    (a : A) (b : V) (p : Q) :
    ∃ (q : Q) (z : V), q ≤ p ∧ b < z ∧ Order.cof (Iio z) = ν ∧
      condition q ≤ mem (check (L z)) (stationaryRowName a) ∧
      ∀ v : V, condition q ⊓ ordinalTrace L (M z) v =
        (by classical exact if v < z then condition q else ⊥) := by
  classical
  let F (i j : V) := traceBoundValue (P := Q) L (M i) j
  obtain ⟨z,t,htp,hzB,hzCo,hNew,hWindows⟩ :=
    coherent_bounded_trace_limit hν F
      (fun i p => coherent_trace_pure_bound hν hGCH (M i) (hM i) p i) p b
  have hR := isRegular_succ hν.aleph0_le
  have hOld : z ∉ payload p.val.2 := by
    intro h
    obtain ⟨r,hr⟩ := mem_iUnion.1 h
    exact hNew (mem_iUnion.2 ⟨r,value_mono htp r (p.property r hr)⟩)
  let t' := plantFresh hR.aleph0_le t a z
  let l' := plantFresh hν.aleph0_le p.val.2 a z
  have ht' : t' ≤ t := plantFresh_le _ _ hNew
  have hl' : l' ≤ p.val.2 := plantFresh_le _ _ hOld
  have hCov : CoversLower t' l' := by
    intro v
    by_cases hv : v = a
    · subst v
      change (plantFresh hν.aleph0_le p.val.2 a z).value a ⊆
        (plantFresh hR.aleph0_le t a z).value a
      rw [plantFresh_here,plantFresh_here]
      exact insert_subset_insert ((p.property a).trans (value_mono htp a))
    · change (plantFresh hν.aleph0_le p.val.2 a z).value v ⊆
        (plantFresh hR.aleph0_le t a z).value v
      rw [plantFresh_there _ _ _ _ hv,plantFresh_there _ _ _ _ hv]
      exact (p.property v).trans (value_mono htp v)
  let q : Q := ⟨(t',l'),hCov⟩
  have hq₀ : q ≤ putTop p t htp := ⟨ht',hl'⟩
  have hzr : z ∈ q.val.2.value a := by
    change z ∈ (plantFresh hν.aleph0_le p.val.2 a z).value a
    rw [plantFresh_here]
    exact mem_insert _ _
  have hrow : condition q ≤ mem (check (L z)) (stationaryRowName a) := by
    rw [stationaryRowName_at,ite_eq_left hzCo]
    exact (condition_le_iff _ _).2 (pairWord_pos a z q hzr)
  refine ⟨q,z,hq₀.trans (putTop_le _ _ _),hzB,hzCo,hrow,?_⟩
  intro v
  by_cases hv : v < z
  · rw [ite_eq_left hv,seed hv,inf_top_eq]
  · rw [ite_eq_right hv,cont z
      (DeltaCount.limit_of_large_cof_Iio
        (by rw [hzCo]; exact one_lt_aleph0.trans_le hν.aleph0_le)),inf_iSup_eq]
    apply bot_unique
    apply iSup_le
    intro i
    obtain ⟨j,hj,c,hc,hij,hh⟩ := hWindows i.val i.property
    have hcv : c < v := hc.trans_le (le_of_not_gt hv)
    have hn : condition q ≤ (ordinalTrace L (M j) v)ᶜ :=
      ((condition_mono hq₀).trans hh).trans
        (iInf_le (fun w : Ioi c => (ordinalTrace L (M j) w.val)ᶜ) (⟨v,hcv⟩ : Ioi c))
    exact (inf_le_inf hn (mono v hij.le)).trans (compl_inf_eq_bot).le

end LockedRows

end

section
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Actual elementary station on the assigned prepared row. The
ambient membership structure contains all checked ordinal arguments,
and arbitrary proper-prefix/name parameters retain their exact
checking contexts. No assumption that the hull traces are initial,
continuous, or stationary is an input to this statement. -/
theorem coherent_actual_named_elementary_station (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (hH : ∀ v : V, mem (check (L v)) H = ⊤)
    {I : Type u} (parameter : I → N) (hI : #I ≤ ν) (a : Rows) (b : V) (p : Q) :
    ∃ (q : Q) (z : V) (M : N), q ≤ p ∧ b < z ∧ Order.cof (Iio z) = ν ∧
      condition q ≤ mem (check (L z)) (stationaryRowName a) ∧
      #(M.idx) ≤ ν ∧ BVTV (P := Q) H M ∧
      (∀ v : V, condition q ⊓ ordinalTrace L M v =
        (by classical exact if v < z then condition q else ⊥)) ∧
      ∀ i, mem (parameter i) H ≤ mem (parameter i) M := by
  let M := cutHull H parameter L
  have hs (z : V) : #((M z).idx) ≤ ν := cutHull_cardinal H parameter L z hν.aleph0_le hI
    (Order.lt_succ_iff.1 (DeltaCount.stage_initial_small z))
  have hseed {x z : V} (hxz : x < z) : ordinalTrace L (M z) x = ⊤ := by
    apply top_unique
    exact (hH x).symm ▸ cutHull_all_earlier H parameter L hxz
  have hm (x : V) : Monotone (fun i => ordinalTrace L (M i) x) := by
    intro i j hij
    have h := mem_congr_set (z := check (L x)) (le_refl (sub (M i) (M j)))
    rwa [cutHull_sub H parameter L hij,top_inf_eq] at h
  have hc (z : V) (hz : IsSuccLimit z) (x : V) : ordinalTrace L (M z) x =
      ⨆ i : Iio z, ordinalTrace L (M i.val) x := by
    let K := namedUnion (fun i : Iio z => M i.val)
    have hu := cutHull_cont H parameter L z hz
    have hu1 : sub (M z) K = ⊤ := top_unique (hu.symm.trans_le
      (by rw [beq_iff]; exact inf_le_left))
    have hu2 : sub K (M z) = ⊤ := top_unique (hu.symm.trans_le
      (by rw [beq_iff]; exact inf_le_right))
    have h1 := mem_congr_set (z := check (L x)) (le_refl (sub (M z) K))
    have h2 := mem_congr_set (z := check (L x)) (le_refl (sub K (M z)))
    rw [hu1,top_inf_eq] at h1
    rw [hu2,top_inf_eq] at h2
    exact (h1.antisymm h2).trans (namedUnion_mem (fun i : Iio z => M i.val) (check (L x)))
  obtain ⟨q,z,hq,hzb,hz,hr,ht⟩ :=
    coherent_stationary_exact_trace hν hGCH M hs hseed hm hc a b p
  exact ⟨q,z,M z,hq,hzb,hz,hr,hs z,cutHull_tv H parameter L z,ht,
    cutHull_seeds H parameter L z⟩

end LockedRows

end
section
namespace EastonBV.Name
open Set Order
variable {B J U : Type u} [CompleteBooleanAlgebra B]

def bankName (x : U → Name B) (w : U → B) : Name B := .sup U x w

/-- Rebank an arbitrary W-name on a single chosen roster. The result
preserves internal content on every context, not just externally
representable members. -/
noncomputable def rebank (M : Name B) (f : M.idx ↪ U) : Name B := by
  classical
  exact bankName (fun i => if h : ∃ k, f k = i then M.item h.choose else .sup PEmpty PEmpty.elim PEmpty.elim)
    (fun i => if h : ∃ k, f k = i then M.weight h.choose else ⊥)

theorem rebank_eq (M : Name B) (f : M.idx ↪ U) : beq (rebank M f) M = ⊤ := by
  classical
  apply top_unique
  apply ext_le
  · intro v
    change ⊤ ⊓ (⨆ (i : U), (_ : B) ⊓ beq v (_ : Name B)) ≤ _
    rw [top_inf_eq]
    apply iSup_le
    intro i
    unfold rebank bankName weight item
    by_cases h : ∃ k, f k = i
    · simp only [dite_eq_left h]
      exact le_iSup (fun j => M.weight j ⊓ beq v (M.item j)) h.choose
    · simp only [dite_eq_right h,bot_inf_eq,bot_le]
  · intro v
    rw [top_inf_eq]
    unfold mem
    apply iSup_le
    intro i
    apply le_iSup_of_le (f i : (rebank M f).idx)
    have h : ∃ k, f k = f i := ⟨i,rfl⟩
    have he : h.choose = i := f.injective h.choose_spec
    simp only [rebank,bankName,weight,item,dite_eq_left h,he,le_refl]

/-- Mix branches SLOTWISE. This retains the same small index roster
even if the deciding antichain is larger than that roster. -/
def slotMix (a : J → B) (x : J → U → Name B) (w : J → U → B) : Name B :=
  bankName (fun i => mix a (fun j => x j i)) (fun i => ⨆ j, a j ⊓ w j i)

theorem slotMix_at (a : J → B) (x : J → U → Name B) (w : J → U → B)
    (h : ∀ j k, j ≠ k → Disjoint (a j) (a k)) (j : J) :
    a j ≤ beq (slotMix a x w) (bankName (x j) (w j)) := by
  classical
  rw [beq_iff]
  apply le_inf
  · apply le_iInf
    intro i
    apply le_himp_iff.2
    change a j ⊓ (⨆ k, a k ⊓ w k i) ≤ mem (mix a (fun k => x k i)) (bankName (x j) (w j))
    rw [inf_iSup_eq]
    apply iSup_le
    intro k
    by_cases hk : j = k
    · subst k
      apply le_iSup_of_le i
      exact le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans (mix_at _ _ h j))
    · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
        (disjoint_iff_inf_le.1 (h j k hk))).trans bot_le
  · apply le_iInf
    intro i
    apply le_himp_iff.2
    change a j ⊓ w j i ≤ mem (x j i) (slotMix a x w)
    apply le_iSup_of_le i
    exact le_inf (le_iSup (fun k => a k ⊓ w k i) j)
      (inf_le_left.trans ((mix_at a (fun k => x k i) h j).trans
        (beq_symm (mix a (fun k => x k i)) (x j i)).le))

end EastonBV.Name

end



section
namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P J : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem name_mem_context {D : B} {M M' : N}
    (h : D ≤ beq M M') (x : N) :
    D ⊓ mem x M = D ⊓ mem x M' := by
  have hs : D ≤ sub M M' := h.trans (by rw [beq_iff]; exact inf_le_left)
  have ht : D ≤ sub M' M := h.trans (by rw [beq_iff]; exact inf_le_right)
  exact (le_inf inf_le_left (mem_congr_set hs)).antisymm
    (le_inf inf_le_left (mem_congr_set ht))

/-- Internal elementarity is stable under a genuinely covering
family of equality contexts. This argument does not interpret
partitions in an arbitrary Boolean ultrafilter. -/
theorem bvtv_glue (A M : N) (m : J → N) (w : J → B)
    (hw : (⨆ i, w i) = ⊤) (hv : ∀ i, w i ≤ beq M (m i))
    (ht : ∀ i, BVTV (P := P) A (m i)) :
    BVTV (P := P) A M := by
  have hsub : sub M A = ⊤ := by
    apply top_unique
    apply le_iInf
    intro i
    apply le_himp_iff.2
    rw [top_inf_eq,← top_inf_eq (M.weight i),← hw,iSup_inf_eq]
    apply iSup_le
    intro j
    have hlocal : w j ⊓ mem (M.item i) M ≤ mem (M.item i) A := by
      rw [name_mem_context (hv j)]
      have hM := mem_congr_set (z := M.item i) (le_refl (sub (m j) A))
      rw [(ht j).1,top_inf_eq] at hM
      exact inf_le_right.trans hM
    exact (inf_le_inf_left _ (entry_mem M i)).trans hlocal
  refine ⟨hsub, ?_⟩
  intro n f x
  let S (K : N) : B := ⨅ i, mem (x i) K
  let V : B := ⨆ u : N, mem u A ⊓ evalIn A f (Fin.cons u x)
  let E (K : N) : B := ⨆ u : N, mem u K ⊓ evalIn A f (Fin.cons u x)
  let D := S M ⊓ V
  change D ≤ E M
  calc
    D = (⨆ j, w j) ⊓ D := by rw [hw,top_inf_eq]
    _ = ⨆ j, w j ⊓ D := iSup_inf_eq _ _
    _ ≤ E M := by
      apply iSup_le
      intro j
      have hlocal : w j ⊓ D ≤ E (m j) := by
        apply le_trans _ ((ht j).2 n f x)
        apply le_inf _ (inf_le_right.trans inf_le_right)
        apply le_iInf
        intro i
        have hl : w j ⊓ D ≤ w j ⊓ mem (x i) M :=
          le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans (iInf_le
            (fun k => mem (x k) M) i)))
        rw [name_mem_context (hv j)] at hl
        exact hl.trans inf_le_right
      have he : w j ⊓ E (m j) = w j ⊓ E M := by
        unfold E
        simp_rw [inf_iSup_eq,← inf_assoc,name_mem_context (hv j)]
      exact (le_inf inf_le_left hlocal).trans (he.le.trans inf_le_right)

end EastonGround

namespace EastonGround
open Set Cardinal Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P V U : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Bounded maximum with an actual ordinal label and a small
elementary set output. An antichain may be larger than the hull
roster; slotwise mixing still produces a single small W-name. -/
theorem small_elementary_selected (A : N) (label : V → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (label x) (label y) → x = y)
    (F : V → N → B)
    (hF : ∀ z x y, beq x y ⊓ F z x ≤ F z y)
    (hDense : ∀ p : P, ∃ (q : P) (z : V) (M : N), q ≤ p ∧ #(M.idx) ≤ #U ∧
        BVTV (P := P) A M ∧ condition q ≤ F z M) :
    ∃ Z M : N, #(M.idx) = #U ∧ BVTV (P := P) A M ∧
      mem Z (check (.mk V label)) = ⊤ ∧
      ∀ z, beq Z (check (label z)) ≤ F z M := by
  classical
  let S (p : P) := ∃ (z : V) (M : N), #(M.idx) ≤ #U ∧
        BVTV (P := P) A M ∧ condition p ≤ F z M
  have hS : SparseNames.DenseBelow S := by
    intro p
    obtain ⟨q,z,M,hq,hcard,hTV,hF⟩ := hDense p
    exact ⟨q,hq,z,M,hcard,hTV,hF⟩
  obtain ⟨C,hC,hAnti,hPred⟩ := SparseNames.exists_deciding_antichain S hS
  choose z M hcard hTV hFm using fun c : C => hC c.val c.property
  let a (i : C) := condition i.val
  have ha (i j : C) (hij : i ≠ j) : Disjoint (a i) (a j) :=
    condition_disjoint_of_incompatible (hAnti i.property j.property
      (fun e => hij (Subtype.ext e)))
  have ht : (⨆ i, a i) = ⊤ := by
    apply top_unique
    intro p hp
    apply (roSet_iSup a p).2
    intro q hq
    obtain ⟨r,hr,s,hsq,hsr⟩ := hPred q
    exact ⟨s,hsq,⟨r,hr⟩,(condition_le_iff _ _).1 (condition_mono hsr)⟩
  let Z := mix a (fun i => check (label (z i)))
  let f (i : C) : (M i).idx ↪ U := Classical.choice ((Cardinal.le_def _ _).1 (hcard i))
  let m (i : C) := rebank (M i) (f i)
  let W := slotMix a (fun i j => (m i).item j) (fun i j => (m i).weight j)
  have hW (i : C) : a i ≤ beq W (M i) := by
    have h := slotMix_at a (fun i j => (m i).item j) (fun i j => (m i).weight j) ha i
    change a i ≤ beq W (m i) at h
    exact (le_inf h (le_top.trans_eq (rebank_eq (M i) (f i)).symm)).trans (beq_trans _ _ _)
  have hZ (i : C) : a i ≤ beq Z (check (label (z i))) :=
    mix_at a _ ha i
  refine ⟨Z,W,rfl,bvtv_glue A W M a ht hW hTV,?_,?_⟩
  · apply top_unique
    rw [← ht]
    apply iSup_le
    intro i
    exact le_iSup_of_le (z i) (by
      change a i ≤ (⊤ : B) ⊓ beq Z (check (label (z i)))
      rw [top_inf_eq]
      exact hZ i)
  · intro v
    rw [← top_inf_eq (beq Z (check (label v))),← ht,iSup_inf_eq]
    apply iSup_le
    intro i
    by_cases h : z i = v
    · have hq : a i ≤ F v (M i) := by rw [← h]; exact hFm i
      have hh : a i ≤ beq (M i) W := (hW i).trans (beq_symm _ _).le
      exact inf_le_left.trans ((le_inf hh hq).trans (hF _ _ _))
    · have hh : a i ⊓ beq Z (check (label v)) ≤ beq (check (label (z i))) (check (label v)) :=
        (le_inf (inf_le_left.trans ((hZ i).trans (beq_symm _ _).le)) inf_le_right).trans (beq_trans _ _ _)
      exact hh.trans (by rw [check_beq,ite_eq_right (fun e => h (hinj (z i) v e))]; exact bot_le)

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

noncomputable def stationFacts (H : N) {I : Type u} (para : I → N) (a : Rows)
    (b z : V) (M : N) : B := by
  classical
  exact if b < z then
    mem (check (L z)) (stationaryRowName a) ⊓
      (⨅ v : V, if v < z then ordinalTrace L M v else (ordinalTrace L M v)ᶜ) ⊓
      (⨅ i : I, mem (para i) H ⇨ mem (para i) M)
    else ⊥

theorem stationFacts_congr (H : N) {I : Type u} (para : I → N) (a : Rows)
    (b z : V) (M K : N) :
    beq M K ⊓ stationFacts H para a b z M ≤ stationFacts H para a b z K := by
  classical
  by_cases h : b < z
  · let Base (L₀ : N) := mem (check (L z)) (stationaryRowName a) ⊓
        (⨅ v : V, if v < z then ordinalTrace L L₀ v else (ordinalTrace L L₀ v)ᶜ) ⊓
        (⨅ i : I, mem (para i) H ⇨ mem (para i) L₀)
    let D := beq M K ⊓ Base M
    have hh : D ≤ Base M := inf_le_right
    have hx : D ≤ beq M K := inf_le_left
    simp only [stationFacts,ite_eq_left h]
    change D ≤ Base K
    apply le_inf
    · apply le_inf (hh.trans (inf_le_left.trans inf_le_left))
      apply le_iInf
      intro v
      have hv := (hh.trans (inf_le_left.trans inf_le_right)).trans
        (iInf_le (fun v : V => if v < z then ordinalTrace L M v else (ordinalTrace L M v)ᶜ) v)
      have hm := name_mem_context hx (check (L v))
      by_cases hvz : v < z
      · rw [ite_eq_left hvz] at hv ⊢
        change D ≤ mem (check (L v)) K
        exact ((le_inf le_rfl hv).trans hm.le).trans inf_le_right
      · rw [ite_eq_right hvz] at hv ⊢
        apply le_compl_iff_disjoint_right.2
        apply disjoint_iff_inf_le.2
        change D ⊓ mem (check (L v)) K ≤ ⊥
        rw [← hm]
        exact (inf_le_inf_right _ hv).trans (compl_inf_eq_bot).le
    · apply le_iInf
      intro i
      apply le_himp_iff.2
      have hM := (hh.trans inf_le_right).trans (iInf_le (fun i : I => mem (para i) H ⇨ mem (para i) M) i)
      have hD : D ⊓ mem (para i) H ≤ mem (para i) M := (inf_le_inf_right _ hM).trans himp_inf_le
      exact ((le_inf le_rfl hD).trans (name_mem_context (inf_le_left.trans hx) (para i)).le).trans inf_le_right
  · simp only [stationFacts,ite_eq_right h,inf_bot_eq,le_refl]

/-- A single actual global-name station, with genuinely small raw
hull roster. Formal names for all proper-prefix data remain parameters,
not data frozen by one ground condition. The ordinal checking name
can vary on a deciding antichain larger than ν. -/
theorem coherent_named_station_readout (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (hH : ∀ v : V, mem (check (L v)) H = ⊤)
    {I : Type u} (para : I → N) (hI : #I ≤ ν) (a : Rows) (b : V) :
    ∃ Z M : N,
      #(M.idx) = ν ∧ BVTV (P := Q) H M ∧
      mem Z (check (ordPreset (succ ν).ord)) = ⊤ ∧
      mem Z (stationaryRowName a) = ⊤ ∧
      ∀ z : V, beq Z (check (L z)) ≤ stationFacts H para a b z M := by
  classical
  let U := ν.ord.ToType
  have hU : #U = ν := Cardinal.mk_ord_toType ν
  let F (x : V) (M : N) := stationFacts H para a b x M
  have hD (p : Q) : ∃ (q : Q) (z : V) (M : N), q ≤ p ∧ #(M.idx) ≤ #U ∧
        BVTV (P := Q) H M ∧ condition q ≤ F z M := by
    obtain ⟨q,z,M,hq,hzb,_,ha,hsize,hTV,hTrace,hSeed⟩ :=
      coherent_actual_named_elementary_station hν hGCH H hH para hI a b p
    refine ⟨q,z,M,hq, hU.symm ▸ hsize,hTV,?_⟩
    change condition q ≤ stationFacts H para a b z M
    rw [stationFacts,ite_eq_left hzb]
    apply le_inf
    · apply le_inf ha
      apply le_iInf
      intro v
      by_cases hv : v < z
      · rw [ite_eq_left hv]
        have h := hTrace v
        rw [ite_eq_left hv] at h
        exact inf_eq_left.1 h
      · rw [ite_eq_right hv]
        apply le_compl_iff_disjoint_right.2
        apply disjoint_iff_inf_le.2
        exact (hTrace v).trans_le (by rw [ite_eq_right hv])
    · exact le_iInf (fun i => le_himp_iff.2 (inf_le_right.trans (hSeed i)))
  obtain ⟨Z,M,hm,hTV,hz,h⟩ :=
    small_elementary_selected (U := U) H L (ordLabel_inj _) F
      (stationFacts_congr H para a b) hD
  have hChart : check (ordPreset (succ ν).ord) = (check (.mk V L) : N) := by
    rw [check_ordPreset]
    rfl
  have low (z : V) : beq Z (check (L z)) ≤ mem (check (L z)) (stationaryRowName a) := by
    apply (h z).trans
    by_cases hz : b < z
    · simp only [F,stationFacts,ite_eq_left hz]
      exact inf_le_left.trans inf_le_left
    · simp only [F,stationFacts,ite_eq_right hz,bot_le]
  have hmem : mem Z (stationaryRowName a) = ⊤ := by
    apply top_unique
    rw [← hz]
    change (⨆ z : V, (⊤ : B) ⊓ beq Z (check (L z))) ≤ _
    simp only [top_inf_eq]
    apply iSup_le
    intro z
    have he := beq_symm Z (check (L z))
    exact (le_inf he.le (low z)).trans (mem_congr_item _ _ _)
  exact ⟨Z,M,hm.trans hU,hTV,hChart.symm ▸ hz,hmem,h⟩

end LockedRows

end

section
namespace EastonBV
open Set Order Ordinal Name
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem ordPreset_mem_exact {a b : Ordinal.{u}} :
    ordPreset a ∈ ordPreset b ↔ a < b := by
  constructor
  · intro h
    rw [show ordPreset b = .mk b.ToType
      (fun i => ordPreset i.toOrd.val) by rw [ordPreset],PSet.mem_def] at h
    obtain ⟨j,hj⟩ := h
    rw [ordPreset_inj hj]
    exact j.toOrd.property
  · exact ordPreset_mem_of_lt

theorem check_mem_exact (x y : PSet.{u}) :
    mem (check x : Name B) (check y) = (by classical exact if x ∈ y then ⊤ else ⊥) := by
  classical
  cases y with
  | mk I f =>
    change (⨆ i : I, (⊤ : B) ⊓ beq (check x) (check (f i))) = _
    rw [PSet.mem_def]
    simp only [top_inf_eq,check_beq]
    by_cases h : ∃ i : I, PSet.Equiv x (f i)
    · obtain ⟨i,hi⟩ := h
      rw [ite_eq_left ⟨i,hi⟩]
      exact top_unique (le_iSup_of_le i (by rw [ite_eq_left hi]))
    · rw [ite_eq_right h]
      apply bot_unique
      apply iSup_le
      intro i
      rw [ite_eq_right (fun hi => h ⟨i,hi⟩)]

theorem check_ordLabel_mem_exact {a : Ordinal.{u}} (i j : a.ToType) :
    mem (check (ordLabel a i) : Name B) (check (ordLabel a j)) =
      (by classical exact if i < j then ⊤ else ⊥) := by
  classical
  have hh : ordLabel a i ∈ ordLabel a j ↔ i < j := by
    unfold ordLabel
    rw [ordPreset_mem_exact]
    rfl
  rw [check_mem_exact,hh]
  by_cases h : i < j
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

end EastonBV

namespace EastonGround
open Set Order Ordinal EastonBV EastonBV.Name
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Recover the same literal initial trace from the W height name,
not just lookup equality at its separate canonical choices. -/
theorem named_ordinal_trace_of_readback (r : Ordinal.{u}) (Z M : N)
    (hZ : mem Z (check (ordPreset r)) = ⊤)
    (read : ∀ z v : r.ToType, beq Z (check (ordLabel r z)) ⊓
        mem (check (ordLabel r v)) M =
      (by classical exact if v < z then beq Z (check (ordLabel r z)) else ⊥))
    (v : r.ToType) :
    mem (check (ordLabel r v)) Z = mem (check (ordLabel r v)) M := by
  classical
  have hCover : (⨆ z : r.ToType, beq Z (check (ordLabel r z))) = ⊤ := by
    rw [check_ordPreset] at hZ
    change (⨆ z : r.ToType, (⊤ : B) ⊓ beq Z (check (ordLabel r z))) = ⊤ at hZ
    simpa only [top_inf_eq] using hZ
  have hE (z : r.ToType) :
      beq Z (check (ordLabel r z)) ⊓ mem (check (ordLabel r v)) Z =
        (if v < z then beq Z (check (ordLabel r z)) else ⊥) := by
    rw [name_mem_context (le_refl (beq Z (check (ordLabel r z)))),check_ordLabel_mem_exact]
    split <;> simp
  calc
    mem (check (ordLabel r v)) Z =
        (⨆ z : r.ToType, beq Z (check (ordLabel r z))) ⊓ mem (check (ordLabel r v)) Z := by
          rw [hCover,top_inf_eq]
    _ = (⨆ z : r.ToType, beq Z (check (ordLabel r z))) ⊓ mem (check (ordLabel r v)) M := by
        rw [iSup_inf_eq,iSup_inf_eq]
        exact iSup_congr (fun z => (hE z).trans (read z v).symm)
    _ = _ := by rw [hCover,top_inf_eq]

end EastonGround

namespace EastonGround
open Set Order Ordinal EastonBV EastonBV.Name
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem ordinal_name_cover (r : Ordinal.{u}) (Z : N)
    (hZ : mem Z (check (ordPreset r)) = ⊤) :
    (⨆ z : r.ToType, beq Z (check (ordLabel r z))) = ⊤ := by
  rw [check_ordPreset] at hZ
  change (⨆ z : r.ToType, (⊤ : B) ⊓ beq Z (check (ordLabel r z))) = ⊤ at hZ
  simpa only [top_inf_eq] using hZ

theorem ordinal_name_trace (r : Ordinal.{u}) (Z K : N)
    (hZ : mem Z (check (ordPreset r)) = ⊤) :
    mem Z K = ⨆ z : r.ToType, beq Z (check (ordLabel r z)) ⊓
      mem (check (ordLabel r z)) K := by
  calc
    mem Z K = (⨆ z : r.ToType, beq Z (check (ordLabel r z))) ⊓ mem Z K := by
      rw [ordinal_name_cover r Z hZ,top_inf_eq]
    _ = _ := by
      rw [iSup_inf_eq]
      exact iSup_congr (fun z => by
        let D := beq Z (check (ordLabel r z))
        have e : beq Z (check (ordLabel r z)) ⊓ mem Z K ≤
            beq Z (check (ordLabel r z)) ⊓ mem (check (ordLabel r z)) K :=
          le_inf inf_le_left (mem_congr_item _ _ _)
        have e' : beq Z (check (ordLabel r z)) ⊓ mem (check (ordLabel r z)) K ≤
            beq Z (check (ordLabel r z)) ⊓ mem Z K := by
          apply le_inf inf_le_left
          exact (le_inf (inf_le_left.trans (beq_symm Z (check (ordLabel r z))).le) inf_le_right).trans
            (mem_congr_item _ _ _)
        exact e.antisymm e')

theorem ordinal_name_antitone (r : Ordinal.{u}) (Z : N)
    (hZ : mem Z (check (ordPreset r)) = ⊤) :
    Antitone (fun v => mem (check (ordLabel r v)) Z) := by
  classical
  intro a b hab
  have read (v : r.ToType) : mem (check (ordLabel r v)) Z =
      ⨆ z : r.ToType, beq Z (check (ordLabel r z)) ⊓
        mem (check (ordLabel r v)) (check (ordLabel r z)) := by
    calc
      mem (check (ordLabel r v)) Z =
          (⨆ z : r.ToType, beq Z (check (ordLabel r z))) ⊓ mem (check (ordLabel r v)) Z := by
        rw [ordinal_name_cover r Z hZ,top_inf_eq]
      _ = _ := by
        rw [iSup_inf_eq]
        exact iSup_congr (fun z => name_mem_context le_rfl (check (ordLabel r v)))
  change mem (check (ordLabel r b)) Z ≤ mem (check (ordLabel r a)) Z
  rw [read a,read b]
  apply iSup_mono
  intro z
  apply inf_le_inf_left
  rw [check_ordLabel_mem_exact,check_ordLabel_mem_exact]
  by_cases h : b < z
  · rw [ite_eq_left h,ite_eq_left (hab.trans_lt h)]
  · rw [ite_eq_right h]
    exact bot_le

theorem ordinal_label_sub (r : Ordinal.{u}) (v : r.ToType) :
    sub (check (ordLabel r v) : N) (check (ordPreset r)) = ⊤ := by
  change sub (check (ordPreset v.toOrd.val) : N) (check (ordPreset r)) = ⊤
  rw [check_ordPreset v.toOrd.val, check_ordPreset r]
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  change (⊤ : B) ⊓ ⊤ ≤ ⨆ z : r.ToType, (⊤ : B) ⊓
    beq (check (ordLabel v.toOrd.val i)) (check (ordLabel r z))
  simp only [top_inf_eq]
  have hi : i.toOrd.val < v.toOrd.val := mem_Iio.1 i.toOrd.property
  have hv : v.toOrd.val < r := mem_Iio.1 v.toOrd.property
  let z : r.ToType := Ordinal.ToType.mk ⟨i.toOrd.val, mem_Iio.2 (hi.trans hv)⟩
  apply le_iSup_of_le z
  have e : ordLabel v.toOrd.val i = ordLabel r z := by
    unfold ordLabel z
    rw [show (Ordinal.ToType.mk ⟨i.toOrd.val, mem_Iio.2 (hi.trans hv)⟩ : r.ToType).toOrd.val =
       i.toOrd.val by exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)]
  rw [e,beq_refl]

theorem ordinal_name_sub_from_trace (r : Ordinal.{u}) (Z W : N)
    (hZ : mem Z (check (ordPreset r)) = ⊤)
    (hTrace : ∀ v : r.ToType, mem (check (ordLabel r v)) Z ≤ mem (check (ordLabel r v)) W) :
    sub Z W = ⊤ := by
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  rw [top_inf_eq]
  let x := Z.item i
  have hw : Z.weight i ≤ mem x (check (ordPreset r)) := by
    rw [← top_inf_eq (Z.weight i),← ordinal_name_cover r Z hZ,iSup_inf_eq]
    apply iSup_le
    intro z
    have h1 : beq Z (check (ordLabel r z)) ⊓ Z.weight i ≤
        mem x (check (ordLabel r z)) := by
      exact (le_inf inf_le_left (inf_le_right.trans (entry_mem Z i))).trans
        (mem_congr_set ((le_refl (beq Z (check (ordLabel r z)))).trans
          (by rw [beq_iff]; exact inf_le_left)))
    have hz := mem_congr_set (z := x) (le_refl (sub (check (ordLabel r z) : N) (check (ordPreset r))))
    rw [ordinal_label_sub,top_inf_eq] at hz
    exact h1.trans hz
  rw [check_ordPreset] at hw
  change Z.weight i ≤ ⨆ v : r.ToType, (⊤ : B) ⊓ beq x (check (ordLabel r v)) at hw
  simp only [top_inf_eq] at hw
  calc
    Z.weight i ≤ Z.weight i ⊓ (⨆ v : r.ToType, beq x (check (ordLabel r v))) := le_inf le_rfl hw
    _ ≤ mem x W := by
      rw [inf_iSup_eq]
      apply iSup_le
      intro v
      have hz : Z.weight i ⊓ beq x (check (ordLabel r v)) ≤ mem (check (ordLabel r v)) Z :=
        (le_inf inf_le_right (inf_le_left.trans (entry_mem Z i))).trans (mem_congr_item x _ Z)
      exact (le_inf (inf_le_right.trans (beq_symm x _).le) (hz.trans (hTrace v))).trans
        (mem_congr_item _ x W)

end EastonGround

namespace EastonGround
open Cardinal Set Order EastonBV EastonBV.Name
variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P
local notation "N" => Name B

def traceHeightName (label : V → PSet.{u}) (M : N) : N :=
  mix (traceHeight (ordinalTrace label M)) (fun b => check (label b))

theorem traceHeightName_exact (label : V → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (label x) (label y) → x = y)
    (M : N) (hmiss : (⨆ b, (ordinalTrace label M b)ᶜ) = ⊤) (b : V) :
    beq (traceHeightName label M) (check (label b)) =
      traceHeight (ordinalTrace label M) b := by
  classical
  let H := traceHeight (ordinalTrace label M)
  let T := traceHeightName label M
  have hfit (v : V) : H v ≤ beq T (check (label v)) :=
    mix_at H (fun b => check (label b)) (traceHeight_disjoint _) v
  apply le_antisymm _ (hfit b)
  have htotal : (⨆ v, H v) = ⊤ := traceHeight_total _ hmiss
  calc
    beq T (check (label b)) = beq T (check (label b)) ⊓ (⨆ v, H v) := by rw [htotal,inf_top_eq]
    _ ≤ H b := by
      rw [inf_iSup_eq]
      apply iSup_le
      intro v
      by_cases h : v = b
      · exact inf_le_right.trans (show H v ≤ H b by rw [h])
      · have hh : beq T (check (label b)) ⊓ H v ≤ beq (check (label v)) (check (label b)) :=
          (le_inf ((inf_le_right.trans (hfit v)).trans (beq_symm _ _).le) inf_le_left).trans
            (beq_trans _ _ _)
        exact hh.trans (by rw [check_beq,ite_eq_right (fun e => h (hinj v b e))]; exact bot_le)

theorem traceHeightName_range (label : V → PSet.{u}) (M : N)
    (hmiss : (⨆ b, (ordinalTrace label M b)ᶜ) = ⊤) :
    mem (traceHeightName label M) (check (.mk V label)) = ⊤ := by
  let H := traceHeight (ordinalTrace label M)
  apply top_unique
  rw [← traceHeight_total _ hmiss]
  apply iSup_le
  intro v
  change H v ≤ ⨆ i : V, (⊤ : B) ⊓ beq (traceHeightName label M) (check (label i))
  rw [iSup_congr (fun i => top_inf_eq _)]
  exact le_iSup_of_le v (mix_at H (fun b => check (label b)) (traceHeight_disjoint _) v)

theorem traceHeightName_trace (label : V → PSet.{u}) (M : N)
    (hmiss : (⨆ b, (ordinalTrace label M b)ᶜ) = ⊤)
    (ha : Antitone (ordinalTrace label M))
    (hOrd : ∀ v b, mem (check (label v) : N) (check (label b)) =
      (by classical exact if v < b then ⊤ else ⊥)) (v : V) :
    mem (check (label v)) (traceHeightName label M) = ordinalTrace label M v := by
  classical
  unfold traceHeightName
  rw [mem_mix,traceHeight_reconstruct _ ha (traceHeight_total _ hmiss) v]
  apply le_antisymm
  · apply iSup_le
    intro b
    rw [hOrd]
    by_cases he : v < b
    · rw [ite_eq_left he,inf_top_eq]
      exact le_iSup_of_le ⟨b,he⟩ le_rfl
    · rw [ite_eq_right he,inf_bot_eq]
      exact bot_le
  · apply iSup_le
    intro b
    apply le_iSup_of_le b.val
    rw [hOrd,ite_eq_left (show v < b.val from b.property),inf_top_eq]

omit [WellFoundedLT V] in
theorem protected_trace_some_missing [NoMaxOrder V] {κ : Cardinal.{u}}
    (h : Protects P V κ) (v₀ : V) (label : V → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (label x) (label y) → x = y)
    (M : N) (hM : #(M.idx) ≤ κ) :
    (⨆ b, (ordinalTrace label M b)ᶜ) = ⊤ := by
  apply top_unique
  rw [← protected_named_trace_bounded h v₀ label hinj M hM]
  apply iSup_le
  intro b
  obtain ⟨v,hv⟩ := exists_gt b
  exact (iInf_le (fun u : Ioi b => (ordinalTrace label M u.val)ᶜ) ⟨v,hv⟩).trans
    (le_iSup (fun q : V => (ordinalTrace label M q)ᶜ) v)

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

structure ActualStation (H : N) where
  hull : N
  top : N
  small : #(hull.idx) ≤ ν
  elementary : BVTV (P := Q) H hull
  ordinal : mem top (check (ordPreset (succ ν).ord)) = ⊤
  trace : ∀ v : V, mem (check (L v)) top = ordinalTrace L hull v

theorem stationReadout_bound (H : N) {I : Type u} (para : I → N) (a : Rows)
    (b : V) (Z M : N)
    (hz : mem Z (check (ordPreset (succ ν).ord)) = ⊤)
    (hm : ∀ z : V, beq Z (check (L z)) ≤ stationFacts H para a b z M) :
    (∀ i, mem (para i) H ≤ mem (para i) M) ∧
    (∀ v ≤ b, mem (check (L v)) Z = ⊤) ∧
    (∀ v : V, mem (check (L v)) Z = ordinalTrace L M v) := by
  classical
  let D (z : V) := beq Z (check (L z))
  have hCover : (⨆ z, D z) = ⊤ := ordinal_name_cover (succ ν).ord Z hz
  have hl {z : V} (h : b < z) : D z ≤
    mem (check (L z)) (stationaryRowName a) ⊓
      (⨅ v : V, if v < z then ordinalTrace L M v else (ordinalTrace L M v)ᶜ) ⊓
      (⨅ i : I, mem (para i) H ⇨ mem (para i) M) := by
    have hv := hm z
    rwa [stationFacts,ite_eq_left h] at hv
  have hbad {z : V} (h : ¬ b < z) : D z = ⊥ := bot_unique (by
    have hv := hm z
    rwa [stationFacts,ite_eq_right h] at hv)
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [← top_inf_eq (mem (para i) H),← hCover,iSup_inf_eq]
    apply iSup_le
    intro z
    by_cases h : b < z
    · exact (le_inf (inf_le_left.trans ((hl h).trans
        (inf_le_right.trans (iInf_le (fun j : I => mem (para j) H ⇨ mem (para j) M) i)))) inf_le_right).trans
        himp_inf_le
    · rw [hbad h,bot_inf_eq]
      exact bot_le
  · intro v hv
    apply top_unique
    rw [← hCover]
    apply iSup_le
    intro z
    by_cases h : b < z
    · have eq := name_mem_context (le_refl (D z)) (check (L v))
      rw [check_ordLabel_mem_exact,ite_eq_left (hv.trans_lt h),inf_top_eq] at eq
      exact eq.ge.trans inf_le_right
    · rw [hbad h]
      exact bot_le
  · apply named_ordinal_trace_of_readback (succ ν).ord Z M hz
    intro z v
    by_cases h : b < z
    · have hv := ((hl h).trans (inf_le_left.trans inf_le_right)).trans
        (iInf_le (fun v : V => if v < z then ordinalTrace L M v else (ordinalTrace L M v)ᶜ) v)
      by_cases hvz : v < z
      · rw [ite_eq_left hvz] at hv ⊢
        exact inf_eq_left.2 hv
      · rw [ite_eq_right hvz] at hv ⊢
        exact bot_unique ((inf_le_inf_right _ hv).trans (compl_inf_eq_bot).le)
    · rw [show beq Z (check (L z)) = ⊥ from hbad h,bot_inf_eq]
      split <;> rfl

theorem actualStation_successor (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (hH : ∀ v : V, mem (check (L v)) H = ⊤)
    {I : Type u} (para : I → N) (hI : #I ≤ ν) (a : Rows) (b : V) :
    ∃ M : ActualStation H, mem M.top (stationaryRowName a) = ⊤ ∧
      (∀ i, mem (para i) H ≤ mem (para i) M.hull) ∧
      ∀ v ≤ b, mem (check (L v)) M.top = ⊤ := by
  obtain ⟨Z,M,hcard,hTV,hord,hstat,h⟩ := coherent_named_station_readout hν hGCH H hH para hI a b
  obtain ⟨hp,hbound,htrace⟩ := stationReadout_bound H para a b Z M hord h
  exact ⟨⟨M,Z,hcard.le,hTV,hord,htrace⟩,hstat,hp,hbound⟩

theorem actualStation_limit (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (a : V) {I : Type u} (hI : #I ≤ ν) (M : I → ActualStation H)
    (dir : ∀ {n : ℕ} (q : Fin n → I), ∃ j, ∀ i, sub (M (q i)).hull (M j).hull = ⊤) :
    ∃ lim : ActualStation H, lim.hull = namedUnion (fun i => (M i).hull) ∧
      ∀ i, sub (M i).top lim.top = ⊤ := by
  let W := namedUnion (fun i : I => (M i).hull)
  have hsmall : #(W.idx) ≤ ν := namedUnion_cardinal _ hν.aleph0_le hI (fun i => (M i).small)
  have hTV := namedUnion_bvtv (fun i => (M i).hull) H (fun i => (M i).elementary) dir
  have hν' := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hν'
  let : Nonempty V := ⟨a⟩
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by rw [DeltaCount.stage_cof hν']; exact one_lt_aleph0.trans_le hν'.aleph0_le))
  have hMiss := protected_trace_some_missing (coherent_preparation_middle_protection_gch hν hGCH)
    a L (ordLabel_inj _) W hsmall
  let Z := traceHeightName L W
  have hZ : mem Z (check (ordPreset (succ ν).ord)) = ⊤ := by
    rw [check_ordPreset]
    exact traceHeightName_range L W hMiss
  have ha : Antitone (ordinalTrace L W) := by
    intro x y hxy
    change mem (check (L y)) W ≤ mem (check (L x)) W
    rw [namedUnion_mem,namedUnion_mem]
    apply iSup_mono
    intro i
    change ordinalTrace L (M i).hull y ≤ ordinalTrace L (M i).hull x
    rw [← (M i).trace x,← (M i).trace y]
    exact ordinal_name_antitone _ (M i).top (M i).ordinal hxy
  have htr : ∀ v : V, mem (check (L v)) Z = ordinalTrace L W v :=
    traceHeightName_trace L W hMiss ha check_ordLabel_mem_exact
  refine ⟨⟨W,Z,hsmall,hTV,hZ,htr⟩,rfl,?_⟩
  intro i
  apply ordinal_name_sub_from_trace (succ ν).ord _ _ (M i).ordinal
  intro v
  rw [(M i).trace v,htr v]
  change mem (check (L v)) (M i).hull ≤ mem (check (L v)) W
  rw [namedUnion_mem]
  exact le_iSup (fun j => mem (check (L v)) (M j).hull) i

end LockedRows

namespace EastonBV.Name
open Set Order
variable {B : Type u} [CompleteBooleanAlgebra B]

def twin (x y : Name B) : Name B :=
  .sup (ULift.{u} Bool) (fun i => if i.down then y else x) (fun _ => ⊤)

theorem twin_mem (w x y : Name B) :
    mem w (twin x y) = beq w x ⊔ beq w y := by
  change (⨆ i : ULift.{u} Bool, (⊤ : B) ⊓ beq w (if i.down then y else x)) = _
  simp only [top_inf_eq]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨b⟩
    cases b
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le
      (le_iSup_of_le (ULift.up false) le_rfl)
      (le_iSup_of_le (ULift.up true) le_rfl)

def namedPair (x y : Name B) : Name B :=
  twin (twin x x) (twin x y)

private theorem inherited_mem {D : B} {u v w : Name B}
    (h : D ≤ beq u v) (h₂ : D ≤ mem w u) : D ≤ mem w v :=
  (le_inf (h.trans (by rw [beq_iff]; exact inf_le_left)) h₂).trans (mem_congr_set le_rfl)

private theorem to_head {D : B} {x y a : Name B}
    (h : D ≤ beq (twin x x) (twin y a)) : D ≤ beq x y := by
  have h1 : D ≤ mem y (twin y a) := by rw [twin_mem,beq_refl,top_sup_eq]; exact le_top
  have h2 := inherited_mem (by simpa only [beq_symm (twin x x) (twin y a)] using h) h1
  rwa [twin_mem,sup_idem,beq_symm] at h2

private theorem twin_congr {D : B} {a b c d : Name B}
    (ha : D ≤ beq a c) (hb : D ≤ beq b d) : D ≤ beq (twin a b) (twin c d) := by
  apply ext_le <;> intro w <;> simp only [twin_mem,inf_sup_left]
  · apply sup_le
    · exact ((le_inf inf_le_right (inf_le_left.trans ha)).trans (beq_trans _ _ _)).trans le_sup_left
    · exact ((le_inf inf_le_right (inf_le_left.trans hb)).trans (beq_trans _ _ _)).trans le_sup_right
  · apply sup_le
    · rw [beq_symm a c] at ha
      exact ((le_inf inf_le_right (inf_le_left.trans ha)).trans (beq_trans _ _ _)).trans le_sup_left
    · rw [beq_symm b d] at hb
      exact ((le_inf inf_le_right (inf_le_left.trans hb)).trans (beq_trans _ _ _)).trans le_sup_right

theorem pair_eq (a b c d : Name B) :
    beq (namedPair a b) (namedPair c d) = beq a c ⊓ beq b d := by
  let D := beq (namedPair a b) (namedPair c d)
  have m (D : B) (x y : Name B) {u v : Name B}
      (h : D ≤ beq u (twin x y)) (h' : D ≤ mem v u) :
      D ≤ beq v x ⊔ beq v y := by
    rw [← twin_mem]
    exact inherited_mem h h'
  have ht : D ≤ beq (twin a a) (twin c c) ⊔ beq (twin a a) (twin c d) := by
    apply m D (twin c c) (twin c d) le_rfl
    rw [namedPair,twin_mem,beq_refl,top_sup_eq]
    exact le_top
  have hac : D ≤ beq a c := ht.trans (sup_le (to_head le_rfl) (to_head le_rfl))
  have hs₁ : D ≤ beq (twin a b) (twin c c) ⊔ beq (twin a b) (twin c d) := by
    apply m D (twin c c) (twin c d) le_rfl
    rw [namedPair,twin_mem,beq_refl,sup_top_eq]
    exact le_top
  have hs₂ : D ≤ beq (twin c d) (twin a a) ⊔ beq (twin c d) (twin a b) := by
    apply m D (twin a a) (twin a b)
    · exact (beq_symm _ _).le
    · rw [namedPair,twin_mem,beq_refl,sup_top_eq]
      exact le_top
  have hbc₁ : D ≤ beq b c ⊔ beq b d := by
    refine hs₁.trans (sup_le ?_ ?_)
    · exact (m _ c c (u := twin a b) (v := b) le_rfl
        (by rw [twin_mem,beq_refl,sup_top_eq]; exact le_top)).trans
        (by rw [sup_idem]; exact le_sup_left)
    · exact m _ c d (u := twin a b) (v := b) le_rfl
        (by rw [twin_mem,beq_refl,sup_top_eq]; exact le_top)
  have hda₁ : D ≤ beq d a ⊔ beq d b := by
    refine hs₂.trans (sup_le ?_ ?_)
    · exact (m _ a a (u := twin c d) (v := d) le_rfl
        (by rw [twin_mem,beq_refl,sup_top_eq]; exact le_top)).trans
        (by rw [sup_idem]; exact le_sup_left)
    · exact m _ a b (u := twin c d) (v := d) le_rfl
        (by rw [twin_mem,beq_refl,sup_top_eq]; exact le_top)
  refine le_antisymm (le_inf hac ?_) ?_
  · rw [beq_symm d b] at hda₁
    have hk : D ≤ (beq b c ⊓ beq d a) ⊔ beq b d := by
      rw [sup_inf_right]
      exact le_inf hbc₁ hda₁
    apply (le_inf hac hk).trans
    rw [inf_sup_left]
    apply sup_le _ inf_le_right
    have hba : beq a c ⊓ (beq b c ⊓ beq d a) ≤ beq b a :=
      (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (beq_symm a c).le)).trans
        (beq_trans b c a)
    exact (le_inf hba ((inf_le_right.trans inf_le_right).trans (beq_symm d a).le)).trans
      (beq_trans b a d)
  · exact twin_congr (twin_congr inf_le_left inf_le_left) (twin_congr inf_le_left inf_le_right)

def indexedGraph {I : Type u} (a : I → PSet.{u}) (value : I → Name B) (weight : I → B) :
    Name B := .sup I (fun i => namedPair (check (a i)) (value i)) weight

/-- Complete decode of the actual internally represented history:
the index is an old ordinal label, but the value is an arbitrary
well-founded W-name, and no ground-name restriction is placed on it. -/
theorem indexedGraph_read {I : Type u} (a : I → PSet.{u})
    (hinj : ∀ i j, PSet.Equiv (a i) (a j) → i = j)
    (value : I → Name B) (weight : I → B) (i : I) (v : Name B) :
    mem (namedPair (check (a i)) v) (indexedGraph a value weight) =
      weight i ⊓ beq v (value i) := by
  classical
  change (⨆ j, weight j ⊓ beq (namedPair (check (a i)) v)
    (namedPair (check (a j)) (value j))) = _
  simp only [pair_eq,check_beq]
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hh : PSet.Equiv (a i) (a j)
    · have hij := hinj i j hh
      subst j
      simp only [hh, ite_true,top_inf_eq,le_refl]
    · simp only [hh, ite_false,bot_inf_eq,inf_bot_eq,bot_le]
  · refine le_iSup_of_le i ?_
    simp only [show PSet.Equiv (a i) (a i) from PSet.Equiv.rfl, ite_true,top_inf_eq,le_refl]

end EastonBV.Name

namespace EastonGround
open EastonBV EastonBV.Name Set
variable {P : Type u} [Preorder P]
def namedHistory {J : Type u} [Preorder J] (code : J → PSet.{u}) (j : J)
    (past : Set.Iio j → Name (PosetRO P)) : Name (PosetRO P) :=
  indexedGraph (fun i => code i.1) past (fun _ => ⊤)
end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- This membership condition is used only for the actual proper
history graph at the next station. It does not assume stationarity,
elementarity of any output, graph iteration density or a preservation
statement. It is the remaining ambient (H(χ))-closure check. -/
def StationHistoryClosed (H : N) : Prop :=
  ∀ (j : V) (past : Iio j → N), (∀ i, #((past i).idx) ≤ ν ∧ sub (past i) H = ⊤) →
    mem (namedHistory L j past) H = ⊤

structure ActualStationExtension (H : N) {I : Type u} (params : I → N) (a : Rows)
    (i : V) (past : Iio i → ActualStation H) (S : ActualStation H) : Prop where
  monotoneHull : ∀ j : Iio i, sub (past j).hull S.hull = ⊤
  strictlyAbove : ∀ j : Iio i, mem (past j).top S.top = ⊤
  original : ∀ k, mem (params k) H ≤ mem (params k) S.hull
  atLimit : IsSuccLimit i → S.hull = namedUnion (fun j => (past j).hull)
  atNonlimit : ¬ IsSuccLimit i → mem S.top (stationaryRowName a) = ⊤ ∧
    mem (namedHistory L i (fun j => (past j).hull)) S.hull = ⊤ ∧
    ∀ v ≤ i, mem (check (L v)) S.top = ⊤

private theorem station_hull_trace_lookup (H : N) (X Y : ActualStation H) :
    mem X.top Y.hull = mem X.top Y.top := by
  rw [ordinal_name_trace _ X.top Y.hull X.ordinal,ordinal_name_trace _ X.top Y.top X.ordinal]
  exact iSup_congr (fun z => by rw [Y.trace z]; rfl)

private theorem station_ambient_top (H : N) (S : ActualStation H)
    (hH : ∀ v : V, mem (check (L v)) H = ⊤) :
    mem S.top H = ⊤ := by
  rw [ordinal_name_trace _ S.top H S.ordinal]
  simp only [hH,inf_top_eq]
  exact ordinal_name_cover _ S.top S.ordinal

set_option maxHeartbeats 450000 in
theorem one_actualStation_extension (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (hH : ∀ v : V, mem (check (L v)) H = ⊤)
    (hist : StationHistoryClosed H)
    {I : Type u} (params : I → N) (hI : #I ≤ ν) (a : Rows)
    (i : V) (past : Iio i → ActualStation H)
    (mono : ∀ ⦃j k : Iio i⦄, j ≤ k → sub (past j).hull (past k).hull = ⊤)
    (inc : ∀ ⦃j k : Iio i⦄, j < k → mem (past j).top (past k).top = ⊤)
    (old : ∀ (j : Iio i) (k : I), mem (params k) H ≤ mem (params k) (past j).hull) :
    ∃ S : ActualStation H, ActualStationExtension H params a i past S := by
  classical
  have hcut : #(Iio i) ≤ ν := Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i)
  by_cases hi : IsSuccLimit i
  · obtain ⟨j₀,hj₀⟩ := not_isMin_iff.1 hi.not_isMin
    have hDir {n : ℕ} (q : Fin n → Iio i) :
        ∃ j, ∀ k, sub (past (q k)).hull (past j).hull = ⊤ := by
      have hg (n : ℕ) (q : Fin n → Iio i) : ∃ j : Iio i, ∀ k, q k ≤ j := by
        induction n with
        | zero => exact ⟨⟨j₀,hj₀⟩,fun k => k.elim0⟩
        | succ n ih =>
          obtain ⟨j,hj⟩ := ih (fun k => q k.succ)
          exact ⟨max (q 0) j,fun k => Fin.cases (le_max_left _ _)
            (fun s => (hj s).trans (le_max_right _ _)) k⟩
      obtain ⟨j,hj⟩ := hg n q
      exact ⟨j,fun k => mono (hj k)⟩
    obtain ⟨S,hS,ht⟩ := actualStation_limit hν hGCH H i hcut past @hDir
    refine ⟨S,⟨?_,?_,?_,fun _ => hS, fun hn => (hn hi).elim⟩⟩
    · intro j
      rw [hS]
      exact namedUnion_includes (fun k => (past k).hull) j
    · intro j
      have hmid : ∃ x, j.val < x ∧ x < i := by
        by_contra! hn
        exact hi.isSuccPrelimit j.val ⟨j.property,fun c h₁ h₂ => (not_lt_of_ge (hn c h₁)) h₂⟩
      obtain ⟨k,hjk,hki⟩ := hmid
      let u : Iio i := ⟨k,hki⟩
      have h := mem_congr_set (z := (past j).top) (le_refl (sub (past u).top S.top))
      rw [ht u,top_inf_eq,inc (show j < u from hjk)] at h
      exact top_unique h
    · intro k
      rw [hS,namedUnion_mem]
      exact le_iSup_of_le (⟨j₀,hj₀⟩ : Iio i) (old _ k)
  · let W := namedUnion (fun k => (past k).hull)
    let Hist := namedHistory L i (fun k => (past k).hull)
    let J := W.idx ⊕ (Iio i ⊕ Option I)
    let param : J → N := Sum.elim W.item (Sum.elim (fun j => (past j).top)
      (fun x => x.elim Hist params))
    have hw : #(W.idx) ≤ ν := namedUnion_cardinal _ hν.aleph0_le hcut (fun j => (past j).small)
    have hJ : #J ≤ ν := by
      have ho : #(Option I) ≤ ν := by
        rw [Cardinal.mk_option]
        exact (add_le_add hI (le_rfl : (1 : Cardinal.{u}) ≤ 1)).trans
          (le_of_eq (Cardinal.add_one_eq hν.aleph0_le))
      change #(W.idx ⊕ (Iio i ⊕ Option I)) ≤ ν
      simp only [Cardinal.mk_sum,Cardinal.lift_id]
      have hs : ν + ν = ν := (Cardinal.add_eq_max hν.aleph0_le).trans (max_self _)
      exact (add_le_add hw ((add_le_add hcut ho).trans hs.le)).trans hs.le
    obtain ⟨S,hrow,hs,hb⟩ := actualStation_successor hν hGCH H hH param hJ a i
    refine ⟨S,⟨?_,?_,?_, fun h => (hi h).elim,fun _ => ⟨hrow,?_,hb⟩⟩⟩
    · intro j
      apply top_unique
      apply le_iInf
      intro k
      apply le_himp_iff.2
      rw [top_inf_eq]
      have hh := sub_apply (le_of_eq (past j).elementary.1.symm) k
      rw [top_inf_eq] at hh
      exact hh.trans (hs (Sum.inl (⟨j,k⟩ : W.idx)))
    · intro j
      have he := hs (Sum.inr (Sum.inl j))
      change mem (past j).top H ≤ mem (past j).top S.hull at he
      rw [station_ambient_top H (past j) hH,station_hull_trace_lookup H (past j) S] at he
      exact top_unique he
    · intro k
      exact hs (Sum.inr (Sum.inr (some k)))
    · have he := hs (Sum.inr (Sum.inr none))
      change mem Hist H ≤ mem Hist S.hull at he
      have hHist : mem Hist H = ⊤ := hist i (fun j => (past j).hull)
        (fun j => ⟨(past j).small,(past j).elementary.1⟩)
      rw [hHist] at he
      exact top_unique he

/-- The successor-thinned full chain of actual W-name stations.
A top-membership check for each proper history in the ambient name
is the only ambient closure guard. Both strict ordinal increase and
literal continuity at limit stages are conclusions, not assumptions. -/
theorem coherent_full_named_station_sequence (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (H : N) (hH : ∀ v : V, mem (check (L v)) H = ⊤) (hist : StationHistoryClosed H)
    {I : Type u} (params : I → N) (hI : #I ≤ ν) (a : Rows) (b : V) :
    ∃ M : V → ActualStation H,
      ∀ i : V, ActualStationExtension H params a i (fun j => M j.val) (M i) := by
  classical
  obtain ⟨default,_,_,_⟩ := actualStation_successor hν hGCH H hH params hI a b
  let step (i : V) (past : ∀ j, j < i → ActualStation H) :=
    if h : ∃ S, ActualStationExtension H params a i (fun j => past j.val j.property) S
    then h.choose else default
  let full := (wellFounded_lt (α := V)).fix step
  refine ⟨full,?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : ∃ S, ActualStationExtension H params a i (fun j => full j.val) S := by
      apply one_actualStation_extension hν hGCH H hH hist params hI a i (fun j => full j.val)
      · intro j k hjk
        rcases lt_or_eq_of_le hjk with h | h
        · exact (ih k.val k.property).monotoneHull ⟨j.val,h⟩
        · rw [h,← beq_refl (full k.val).hull,beq_iff,inf_idem]
      · intro j k hjk
        exact (ih k.val k.property).strictlyAbove ⟨j.val,hjk⟩
      · exact fun j k => (ih j.val j.property).original k
    have hfix : full i = he.choose := by
      show (wellFounded_lt (α := V)).fix step i = _
      rw [(wellFounded_lt (α := V)).fix_eq]
      exact dite_eq_left he
    rw [hfix]
    exact he.choose_spec

end LockedRows

end

section
namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "U" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

private theorem smallOrd_mem_self_bot (Z : N) (hZ : mem Z (check (ordPreset (succ ν).ord)) = ⊤) :
    mem Z Z = ⊥ := by
  apply bot_unique
  rw [ordinal_name_trace _ Z Z hZ]
  apply iSup_le
  intro z
  rw [name_mem_context (le_refl (beq Z (check (L z)))),check_ordLabel_mem_exact,
    ite_eq_right (lt_irrefl z),inf_bot_eq]

private theorem strictStation_distinct (X Y : N)
    (hY : mem Y (check (ordPreset (succ ν).ord)) = ⊤) (h : mem X Y = ⊤) :
    beq X Y = ⊥ := by
  apply bot_unique
  have hx := mem_congr_item X Y Y
  rw [h,inf_top_eq,smallOrd_mem_self_bot Y hY] at hx
  exact hx

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

private theorem checked_read_item_context {D : B} {x y R : N} (h : D ≤ beq x y) :
    D ⊓ mem x R = D ⊓ mem y R := by
  have h₁ := (le_inf inf_le_left inf_le_right).trans
    (show D ⊓ mem x R ≤ mem y R from
      (inf_le_inf_right _ h).trans (mem_congr_item _ _ _))
  have h₂ : D ⊓ mem y R ≤ mem x R :=
    (inf_le_inf_right _ (h.trans (beq_symm _ _).le)).trans (mem_congr_item _ _ _)
  exact (le_inf inf_le_left h₁).antisymm (le_inf inf_le_left h₂)

theorem checked_ordinal_height_monotone (Y Z : N)
    (hY : mem Y (check (ordPreset (succ ν).ord)) = ⊤)
    (hZ : mem Z (check (ordPreset (succ ν).ord)) = ⊤)
    (h : mem Y Z = ⊤) (v : V) :
    mem (check (L v)) Y ≤ mem (check (L v)) Z := by
  classical
  let C (i : V) := beq Y (check (L i))
  let E (j : V) := beq Z (check (L j))
  have hC : (⨆ i, C i) = ⊤ := ordinal_name_cover _ _ hY
  have hE : (⨆ j, E j) = ⊤ := ordinal_name_cover _ _ hZ
  rw [← top_inf_eq (mem (check (L v)) Y),← hC,iSup_inf_eq]
  apply iSup_le
  intro i
  rw [← top_inf_eq (C i ⊓ mem (check (L v)) Y),← hE,iSup_inf_eq]
  apply iSup_le
  intro j
  let D := E j ⊓ C i
  let B₀ := E j ⊓ (C i ⊓ mem (check (L v)) Y)
  have hD : B₀ ≤ D := by
    unfold B₀ D
    exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  have hm₁ := checked_read_item_context (D := D) (R := Z)
    (show D ≤ beq Y (check (L i)) from inf_le_right)
  have hm₂ := name_mem_context (show D ≤ beq Z (check (L j)) from inf_le_left) (check (L i))
  have hread : D = D ⊓ mem (check (L i)) (check (L j)) := by
    rw [← hm₂,← hm₁,h,inf_top_eq]
  by_cases hij : i < j
  · by_cases hvi : v < i
    · have hv : D ⊓ mem (check (L v)) Z = D := by
        rw [name_mem_context (show D ≤ beq Z (check (L j)) from inf_le_left),
          check_ordLabel_mem_exact,ite_eq_left (hvi.trans hij),inf_top_eq]
      exact hD.trans (hv.symm.trans_le inf_le_right)
    · have hz : D ⊓ mem (check (L v)) Y = ⊥ := by
        rw [name_mem_context (show D ≤ beq Y (check (L i)) from inf_le_right),
          check_ordLabel_mem_exact,ite_eq_right hvi,inf_bot_eq]
      exact (le_inf hD (inf_le_right.trans inf_le_right)).trans (hz.trans_le bot_le)
  · rw [check_ordLabel_mem_exact,ite_eq_right hij,inf_bot_eq] at hread
    exact hD.trans (hread.trans_le bot_le)

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "Q" => CoherentRows A ν
local notation "B" => PosetRO Q
local notation "N" => Name B

/-- The literal coherent two-tier preparation is genuinely
<ν-closed, not just the old second column or an external after-forcing
preorder. Both locks survive and each lower membership still has
its same-row upper membership at the union. -/
theorem coherent_rows_closed_short (hν : ν.IsRegular) :
    SparseSpectrum.ClosedBelow ν Q := by
  intro o ho p hp
  have hτ := isRegular_succ hν.aleph0_le
  have hl : #(o.ToType) < ν := (mk_toType o).trans_lt ho
  have hu : #(o.ToType) < succ ν := hl.trans (lt_succ ν)
  let U (i : o.ToType) := (p i).val.1
  let L (i : o.ToType) := (p i).val.2
  have hDu : DirectedBelow U := fun i j =>
    ⟨max i j,(hp (le_max_left i j)).1,(hp (le_max_right i j)).1⟩
  have hDl : DirectedBelow L := fun i j =>
    ⟨max i j,(hp (le_max_left i j)).2,(hp (le_max_right i j)).2⟩
  let t := rowUnion hτ hu U
  let l := rowUnion hν hl L
  have hC : CoversLower t l := by
    intro a x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i,(p i).property a hi⟩
  let q : Q := ⟨(t,l),hC⟩
  exact ⟨q,fun i => ⟨rowUnion_stronger hτ hu hDu i,rowUnion_stronger hν hl hDl i⟩⟩

/-- Short arbitrary W-name arrays with old label values are actually
captured at one original coherent strengthening. No assumption
that an individual input is a check name or has a unique ground
decider at the initial condition. -/
theorem coherent_capture_small_name_array (hν : ν.IsRegular)
    {I X : Type u} (hI : #I < ν) (label : X → PSet.{u}) (value : I → N) (p : Q)
    (h : ∀ i, condition p ≤ mem (value i) (check (.mk X label))) :
    ∃ q ≤ p, ∃ f : I → X, ∀ i, condition q ≤ beq (value i) (check (label (f i))) := by
  apply ro_decide_short ν (coherent_rows_closed_short hν) hI
    (fun (i : I) (x : X) => beq (value i) (check (label x))) p
  intro i
  have hi := h i
  change condition p ≤ ⨆ x : X, (⊤ : B) ⊓ beq (value i) (check (label x)) at hi
  simpa only [top_inf_eq] using hi

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {A : Type u} {ν : Cardinal.{u}}
local notation "U" => DeltaCount.Stage ν
local notation "Q" => CoherentRows A ν
local notation "B" => PosetRO Q
local notation "N" => Name B

/-- The exact book-sized candidate list leaves a target fresh
against an arbitrary <ν family of genuine names. A forbidden
name's unique possible collision index (or failure to collide)
is decided using original coherent <ν closure, not by assuming all
targets are ground names. -/
theorem fresh_named_window_target (hν : ν.IsRegular)
    (y : U → N) (hy : ∀ i j, i ≠ j → beq (y i) (y j) = ⊥)
    {J : Type u} (hJ : #J < ν) (avoid : J → N) (p : Q) :
    ∃ q ≤ p, ∃ i : U, ∀ j : J, condition q ≤ (beq (y i) (avoid j))ᶜ := by
  classical
  let F (j : J) (i : Option U) : B :=
    i.elim (⨆ k, beq (y k) (avoid j))ᶜ (fun k => beq (y k) (avoid j))
  have ht (j : J) : (⨆ i, F j i) = ⊤ := by
    let E := ⨆ k, beq (y k) (avoid j)
    have h₁ : E ≤ ⨆ i, F j i :=
      iSup_le (fun k => le_iSup_of_le (some k) le_rfl)
    have h₂ : Eᶜ ≤ ⨆ i, F j i := le_iSup_of_le none le_rfl
    exact top_unique (sup_compl_eq_top.symm.trans_le (sup_le h₁ h₂))
  obtain ⟨q,hqp,f,hf⟩ := ro_decide_short ν (coherent_rows_closed_short hν) hJ F p
    (fun j => (ht j).symm ▸ le_top)
  let dummy : U := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2 (aleph0_pos.trans_le hν.aleph0_le)⟩
  let used (j : J) : U := (f j).getD dummy
  have hUsed : #(range used) < ν := Cardinal.mk_range_le.trans_lt hJ
  obtain ⟨i,hi⟩ : ∃ i : U, i ∉ range used := by
    by_contra! h
    have e : range used = Set.univ := Set.eq_univ_of_forall h
    rw [e,Cardinal.mk_univ,Cardinal.mk_ord_toType] at hUsed
    exact (lt_irrefl ν) hUsed
  refine ⟨q,hqp,i,?_⟩
  intro j
  apply (hf j).trans
  cases e : f j with
  | none =>
    exact compl_le_compl (le_iSup (fun k => beq (y k) (avoid j)) i)
  | some k =>
    have hki : k ≠ i := by
      intro h
      exact hi ⟨j,by rw [← h]; simp only [used,e,Option.getD_some]⟩
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    change beq (y k) (avoid j) ⊓ beq (y i) (avoid j) ≤ (⊥ : B)
    rw [beq_symm (y i) (avoid j)]
    exact (beq_trans _ _ _).trans (hy k i hki).le

end LockedRows

end

section

namespace EastonGround
open Set Order Cardinal
variable {P J V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P

def leastRead (F : V → B) (v : V) : B :=
  F v ⊓ (⨆ u : Iio v, F u.val)ᶜ

omit [WellFoundedLT V] in
theorem leastRead_disjoint (F : V → B) {x y : V} (h : x ≠ y) :
    Disjoint (leastRead F x) (leastRead F y) := by
  have lower (x y : V) (hx : x < y) : Disjoint (leastRead F x) (leastRead F y) := by
    have hF : F x ≤ ⨆ u : Iio y, F u.val := le_iSup (fun u : Iio y => F u.val) ⟨x,hx⟩
    apply disjoint_iff_inf_le.2
    exact (inf_le_inf ((inf_le_left : leastRead F x ≤ F x).trans hF)
      (inf_le_right : leastRead F y ≤ (⨆ u : Iio y, F u.val)ᶜ)).trans_eq inf_compl_eq_bot
  rcases lt_or_gt_of_ne h with hxy|hyx
  · exact lower x y hxy
  · exact (lower y x hyx).symm

theorem leastRead_cover (F : V → B) : (⨆ v, leastRead F v) = ⨆ v, F v := by
  apply le_antisymm
  · exact iSup_le (fun v => inf_le_left.trans (le_iSup F v))
  · let D := ⨆ v, leastRead F v
    have hAll (v : V) : F v ≤ D := by
      refine wellFounded_lt.induction (C := fun w => F w ≤ D) v ?_
      intro w ih
      let Z := ⨆ u : Iio w, F u.val
      have hZ : Z ≤ D := iSup_le fun u => ih u.val (show u.val < w from u.property)
      calc
        F w = F w ⊓ (Z ⊔ Zᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
        _ = (F w ⊓ Z) ⊔ leastRead F w := by rw [inf_sup_left]; rfl
        _ ≤ D := sup_le (inf_le_right.trans hZ) (le_iSup (leastRead F) w)
    exact iSup_le hAll

/-- A bank of at most ρ completely arbitrary named nonempty subsets of
the regular roster has a common bound for one available witness per
member below a genuine strengthening. Not simultaneous decided values:
the individual label can still vary below that condition. -/
theorem joint_witness_bound {ρ : Cardinal.{u}} (hP : Protects P V ρ)
    (hJ : #J ≤ ρ) (F : J → V → B) (p : P)
    (hFull : ∀ j, (⨆ v, F j v) = ⊤) :
    ∃ q ≤ p, ∃ b : V, ∀ j, condition q ≤ ⨆ v : Iic b, F j v.val := by
  classical
  let D (j : J) := leastRead (F j)
  have htot (j : J) : (⨆ v, D j v) = ⊤ := (leastRead_cover (F j)).trans (hFull j)
  have hc := hP J hJ D htot (fun j _ _ h => leastRead_disjoint (F j) h)
  have hu : (⨆ b : V, (⨆ j : J, ⨆ c : Ioi b, D j c.val)ᶜ) = ⊤ := by
    have h := congrArg (fun a : B => aᶜ) hc
    simpa only [CofEvent,compl_iInf,compl_bot] using h
  obtain ⟨q,hq,b,hb⟩ := condition_choose (p := p) (hu.symm ▸ le_top)
  refine ⟨q,hq,b,fun j => ?_⟩
  rw [← inf_top_eq (condition q),← htot j,inf_iSup_eq]
  apply iSup_le
  intro v
  by_cases hv : v ≤ b
  · exact inf_le_right.trans ((show D j v ≤ F j v from inf_le_left).trans
      (le_iSup (fun x : Iic b => F j x.val) ⟨v,hv⟩))
  · have hd : D j v ≤ ⨆ j : J, ⨆ c : Ioi b, D j c.val :=
      le_iSup_of_le j (le_iSup (fun x : Ioi b => D j x.val) ⟨v,lt_of_not_ge hv⟩)
    exact ((inf_le_inf hb hd).trans_eq compl_inf_eq_bot).trans bot_le

end EastonGround


namespace EastonGround
open Set Order Cardinal
variable {P J V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
local notation "B" => PosetRO P

/-- Uniform bounded next witnesses to arbitrary true named clubs.
The bound is old and the witness for each club may still be named. -/
theorem named_clubs_next_bound {ν : Cardinal.{u}} (hP : Protects P V ν) (hJ : #J ≤ ν)
    (F : J → V → B) (hF : ∀ j, LockedRows.clubValue (F j) = ⊤) (p : P) (a : V) :
    ∃ q ≤ p, ∃ b > a, ∀ j, condition q ≤
      ⨆ x : {x : V // a < x ∧ x ≤ b}, F j x.val := by
  classical
  let E (j : J) (v : V) := if a < v then F j v else ⊥
  have hE (j : J) : (⨆ v : V, E j v) = ⊤ := by
    apply top_unique
    have h := (hF j).symm.trans_le (inf_le_left : LockedRows.clubValue (F j) ≤
      ⨅ c : V, ⨆ x : Ioi c, F j x.val)
    refine (h.trans (iInf_le _ a)).trans ?_
    apply iSup_le
    intro x
    exact le_iSup_of_le (f := E j) x.val (by
      change F j x.val ≤ if a < x.val then F j x.val else ⊥
      rw [ite_eq_left (show a < x.val from x.property)])
  obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hP hJ E p hE
  obtain ⟨z,hz⟩ := exists_gt (max a b)
  refine ⟨q,hq,z,(le_max_left a b).trans_lt hz,fun j => (hb j).trans ?_⟩
  apply iSup_le
  intro x
  by_cases hx : a < x.val
  · have he : x.val ≤ z := (x.property.trans (le_max_right a b)).trans hz.le
    exact le_iSup_of_le (⟨x.val,hx,he⟩ : {x : V // a < x ∧ x ≤ z})
      (by simp only [E,ite_eq_left hx]; exact le_rfl)
  · rw [show E j x.val = ⊥ from ite_eq_right hx]
    exact bot_le

/-- A genuinely named intersection of up to ν clubs is unbounded, given
the verified name-protection interface at ν→ν⁺. Only ground ω-closure
is used in the final fusion; no cross-model closure. -/
theorem named_club_intersection_unbounded {ν : Cardinal.{u}} (hων : ℵ₀ < ν)
    (hCof : ℵ₀ < Order.cof V)
    (hP : Protects P V ν) (hClosed : SparseSpectrum.ClosedBelow ν P) (hJ : #J ≤ ν)
    (F : J → V → B) (hF : ∀ j, LockedRows.clubValue (F j) = ⊤) (p : P) (a : V) :
    ∃ q ≤ p, ∃ z > a, ∀ j, condition q ≤ F j z := by
  classical
  have step (x : P × V) : ∃ y : P × V, y.1 ≤ x.1 ∧ x.2 < y.2 ∧
      ∀ j, condition y.1 ≤ ⨆ z : {z : V // x.2 < z ∧ z ≤ y.2}, F j z.val := by
    obtain ⟨q,hq,b,hb,h⟩ := named_clubs_next_bound hP hJ F hF x.1 x.2
    exact ⟨(q,b),hq,hb,h⟩
  choose next hn hInc hTest using step
  let seq : ℕ → P × V := Nat.rec (p,a) fun _ x => next x
  have he (n : ℕ) : (seq (n+1)).1 ≤ (seq n).1 := hn (seq n)
  have hlt (n : ℕ) : (seq n).2 < (seq (n+1)).2 := hInc (seq n)
  have hMono : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le he
  have hu : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by rw [mk_uLift,mk_nat,lift_aleph0]
  have hsmall : #(range (fun n : ℕ => (seq n).2)) < Order.cof V := by
    let f (n : ULift.{u} ℕ) := (seq n.down).2
    have he : range f = range (fun n : ℕ => (seq n).2) := by
      exact Subset.antisymm (fun _ ⟨n,h⟩ => ⟨n.down,h⟩) (fun _ ⟨n,h⟩ => ⟨⟨n⟩,h⟩)
    rw [← he]
    exact (mk_range_le.trans_eq hu).trans_lt hCof
  have hbounded : BddAbove (range (fun n : ℕ => (seq n).2)) :=
    BddAbove.of_not_isCofinal (fun h => hsmall.not_ge (cof_le h))
  obtain ⟨z,hz,hmin⟩ := wellFounded_lt.has_min (upperBounds (range (fun n : ℕ => (seq n).2))) hbounded
  have hz' (n : ℕ) : (seq n).2 < z := (hlt n).trans_le (hz (mem_range_self (n+1)))
  have hTop (c : V) (hc : c < z) : ∃ n : ℕ, c < (seq n).2 := by
    by_contra! h
    apply hmin c _ hc
    rintro _ ⟨n,rfl⟩
    exact h n
  have hlim : IsSuccLimit z := by
    refine ⟨not_isMin_iff.2 ⟨a,hz' 0⟩,fun b hb => ?_⟩
    obtain ⟨n,hn'⟩ := hTop b hb.lt
    exact (hz' n).not_ge (hb.ge_of_gt hn')
  have hU := hu.trans_lt hων
  let sq (n : ULift.{u} ℕ) := (seq n.down).1
  have hSQ : Antitone sq := fun _ _ hl => hMono hl
  have hStart (n : ULift.{u} ℕ) : sq n ≤ p := hMono (Nat.zero_le n.down)
  obtain ⟨q,hq,hAll'⟩ := lowerBound_below_wellOrder hClosed hU sq hSQ hStart
  have hAll (n : ℕ) : q ≤ (seq n).1 := hAll' ⟨n⟩
  refine ⟨q,hq,z,hz' 0,fun j => ?_⟩
  apply (condition_le_iff _ _).2
  apply (LockedRows.namedClub_from_value (F j) (hF j)).limit q z hlim
  intro c hc r hr
  obtain ⟨n,hn'⟩ := hTop c hc
  have hw := (condition_mono (hr.trans (hAll (n+1)))).trans (hTest (seq n) j)
  obtain ⟨t,ht,w,hw'⟩ := condition_choose hw
  exact ⟨t,ht,w.val,hn'.trans w.property.1,w.property.2.trans_lt (hz' (n+1)),
    (condition_le_iff _ _).1 hw'⟩

end EastonGround



namespace EastonGround
open Set Order Cardinal
variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
local notation "B" => PosetRO P

def diagonalClub (F : V → V → B) (z : V) : B := ⨅ j : Iio z, F j.val z

omit [NoMaxOrder V] in
/-- Ground ω-fusion with a prescribed stationary-scale limit bound. Its
tests relate the actual adjacent pairs, not a pointwise choice of names. -/
theorem actual_omega_cut_fusion {ν : Cardinal.{u}} (hων : ℵ₀ < ν) (hCof : ℵ₀ < Order.cof V)
    (hClosed : SparseSpectrum.ClosedBelow ν P)
    (D : (P × V) → (P × V) → Prop)
    (hD : ∀ x, ∃ y : P × V, y.1 ≤ x.1 ∧ x.2 < y.2 ∧ D x y) (p : P) (a : V) :
    ∃ q ≤ p, ∃ z > a, IsSuccLimit z ∧ ∃ seq : ℕ → P × V,
      (∀ n, q ≤ (seq n).1 ∧ (seq n).2 < z ∧ D (seq n) (seq (n+1))) ∧
      (∀ c < z, ∃ n : ℕ, ∀ m ≥ n, c < (seq m).2) := by
  classical
  choose next hn hInc hTest using hD
  let seq : ℕ → P × V := Nat.rec (p,a) fun _ x => next x
  have he (n : ℕ) : (seq (n+1)).1 ≤ (seq n).1 := hn (seq n)
  have hlt (n : ℕ) : (seq n).2 < (seq (n+1)).2 := hInc (seq n)
  have hMono : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le he
  have hOrd : Monotone (fun n => (seq n).2) :=
    (strictMono_nat_of_lt_succ hlt).monotone
  have hu : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by rw [mk_uLift,mk_nat,lift_aleph0]
  have hsmall : #(range (fun n : ℕ => (seq n).2)) < Order.cof V := by
    let f (n : ULift.{u} ℕ) := (seq n.down).2
    have eq : range f = range (fun n : ℕ => (seq n).2) :=
      Subset.antisymm (fun _ ⟨n,h⟩ => ⟨n.down,h⟩) (fun _ ⟨n,h⟩ => ⟨⟨n⟩,h⟩)
    rw [← eq]
    exact (mk_range_le.trans_eq hu).trans_lt hCof
  have hBound : BddAbove (range (fun n : ℕ => (seq n).2)) :=
    BddAbove.of_not_isCofinal (fun h => hsmall.not_ge (cof_le h))
  obtain ⟨z,hz,hmin⟩ := wellFounded_lt.has_min (upperBounds (range (fun n : ℕ => (seq n).2))) hBound
  have hz' (n : ℕ) : (seq n).2 < z := (hlt n).trans_le (hz (mem_range_self (n+1)))
  have hTop (c : V) (hc : c < z) : ∃ n : ℕ, c < (seq n).2 := by
    by_contra! h
    apply hmin c _ hc
    rintro _ ⟨n,rfl⟩
    exact h n
  have hlim : IsSuccLimit z := by
    refine ⟨not_isMin_iff.2 ⟨a,hz' 0⟩,fun b hb => ?_⟩
    obtain ⟨n,hn'⟩ := hTop b hb.lt
    exact (hz' n).not_ge (hb.ge_of_gt hn')
  let sq (n : ULift.{u} ℕ) := (seq n.down).1
  have hSQ : Antitone sq := fun _ _ hl => hMono hl
  have hStart (n : ULift.{u} ℕ) : sq n ≤ p := hMono (Nat.zero_le n.down)
  obtain ⟨q,hq,hAll⟩ := lowerBound_below_wellOrder hClosed (hu.trans_lt hων) sq hSQ hStart
  refine ⟨q,hq,z,hz' 0,hlim,seq,fun n => ⟨hAll ⟨n⟩,hz' n,hTest (seq n)⟩,?_⟩
  intro c hc
  obtain ⟨n,hn'⟩ := hTop c hc
  exact ⟨n,fun m hm => hn'.trans_le (hOrd hm)⟩

/-- Literal ν⁺ diagonal intersection of arbitrary genuine named clubs.
The ordinal-indexed family need not consist of check names. -/
theorem actual_named_diagonal_is_club {ν : Cardinal.{u}} (hων : ℵ₀ < ν)
    (hCof : ℵ₀ < Order.cof V) (hP : Protects P V ν)
    (hClosed : SparseSpectrum.ClosedBelow ν P) (hSize : ∀ a : V, #(Iic a) ≤ ν)
    (F : V → V → B) (hF : ∀ j, LockedRows.clubValue (F j) = ⊤) :
    LockedRows.clubValue (diagonalClub F) = ⊤ := by
  have hUnb (p : P) (a : V) : ∃ q ≤ p, ∃ z > a, condition q ≤ diagonalClub F z := by
    let D (x y : P × V) := ∀ j ≤ x.2, condition y.1 ≤ F j y.2
    have hD (x : P × V) : ∃ y : P × V, y.1 ≤ x.1 ∧ x.2 < y.2 ∧ D x y := by
      obtain ⟨q,hq,z,hz,h⟩ := named_club_intersection_unbounded hων hCof hP hClosed
        (hSize x.2) (fun j : Iic x.2 => F j.val) (fun j => hF j.val) x.1 x.2
      exact ⟨(q,z),hq,hz,fun j hj => h ⟨j,hj⟩⟩
    obtain ⟨q,hq,z,hz,hzl,s,hs,hC⟩ := actual_omega_cut_fusion hων hCof hClosed D hD p a
    refine ⟨q,hq,z,hz,?_⟩
    apply le_iInf
    intro j
    apply (condition_le_iff _ _).2
    apply (LockedRows.namedClub_from_value (F j.val) (hF j.val)).limit q z hzl
    intro b hb m hm
    obtain ⟨n,hn⟩ := hC (max b j.val) (max_lt hb j.property)
    have hJ : j.val ≤ (s n).2 := ((le_max_right b j.val).trans_lt (hn n le_rfl)).le
    have hB : b < (s (n+1)).2 := (le_max_left b j.val).trans_lt (hn (n+1) (Nat.le_succ n))
    have hH := (condition_mono (hm.trans (hs (n+1)).1)).trans ((hs n).2.2 j.val hJ)
    exact ⟨m,le_rfl,(s (n+1)).2,hB,(hs (n+1)).2.1,(condition_le_iff _ _).1 hH⟩
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro a p _
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,z,hz,h⟩ := hUnb r a
    exact ⟨s,hs,⟨z,hz⟩,(condition_le_iff _ _).1 h⟩
  · apply le_iInf
    intro z
    rw [top_le_iff,himp_eq_top_iff]
    let U := ⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, diagonalClub F x.val
    show U ≤ diagonalClub F z.val
    apply le_iInf
    intro j
    have hClause : (⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, F j.val x.val) ≤ F j.val z.val := by
      have hh := (hF j.val).symm.trans_le (inf_le_right :
        LockedRows.clubValue (F j.val) ≤ ⨅ z : {z : V // IsSuccLimit z},
          ((⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, F j.val x.val) ⇨ F j.val z.val))
      exact himp_eq_top_iff.1 (top_unique (hh.trans (iInf_le _ z)))
    refine le_trans ?_ hClause
    apply le_iInf
    intro a
    let b : Iio z.val := ⟨max a.val j.val,max_lt a.property j.property⟩
    refine (iInf_le _ b).trans ?_
    apply iSup_le
    intro x
    exact le_iSup_of_le
      (⟨x.val,(le_max_left a.val j.val).trans_lt x.property.1,x.property.2⟩ :
        {x : V // a.val < x ∧ x < z.val})
      (iInf_le (fun i : Iio x.val => F i.val x.val) ⟨j.val,(le_max_right a.val j.val).trans_lt x.property.1⟩)

end EastonGround


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

theorem coherent_named_diagonal_isClub (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (F : V → V → B) (hF : ∀ j, clubValue (F j) = ⊤) :
    clubValue (diagonalClub F) = ⊤ := by
  have hτ := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hc : Order.cof V = succ ν := DeltaCount.stage_cof hτ
  have hcof : ℵ₀ < Order.cof V := hc.symm ▸ hων.trans (lt_succ ν)
  let : Nonempty V := Cardinal.mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
  let : NoMaxOrder V :=
    (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 (one_lt_aleph0.trans hcof))
  have hSize (a : V) : #(Iic a) ≤ ν := by
    obtain ⟨b,hb⟩ := exists_gt a
    let e (x : Iic a) : Iio b := ⟨x.val,x.property.trans_lt hb⟩
    have hinj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun w : Iio b => w.val) h)
    exact (mk_le_of_injective hinj).trans (Order.lt_succ_iff.1 (DeltaCount.stage_initial_small b))
  exact actual_named_diagonal_is_club hων hcof (coherent_preparation_middle_protection_gch hν hGCH)
    (coherent_rows_closed_short hν) hSize F hF

end LockedRows


namespace EastonGround
open Set Order EastonBV EastonBV.Name
variable {P V : Type u} [Preorder P] [LinearOrder V]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem contextMeet {D a b a' b' : B}
    (ha : D ⊓ a = D ⊓ a') (hb : D ⊓ b = D ⊓ b') :
    D ⊓ (a ⊓ b) = D ⊓ (a' ⊓ b') := by
  rw [show D ⊓ (a ⊓ b) = (D ⊓ a) ⊓ (D ⊓ b) from
    (inf_inf_inf_comm D a D b |>.trans (by rw [inf_idem])).symm]
  rw [ha,hb,inf_inf_inf_comm,inf_idem]

theorem contextComplement {D a a' : B} (h : D ⊓ a = D ⊓ a') :
    D ⊓ aᶜ = D ⊓ a'ᶜ := by
  have hx (u : B) : D ⊓ (D ⊓ u)ᶜ = D ⊓ uᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← hx a,h,hx]

theorem contextHimp {D a b a' b' : B}
    (ha : D ⊓ a = D ⊓ a') (hb : D ⊓ b = D ⊓ b') :
    D ⊓ (a ⇨ b) = D ⊓ (a' ⇨ b') := by
  simp only [himp_eq,inf_sup_left,contextComplement ha,hb]

theorem contextISup {ι : Type*} {D : B} {a a' : ι → B}
    (h : ∀ i, D ⊓ a i = D ⊓ a' i) :
    D ⊓ (⨆ i, a i) = D ⊓ (⨆ i, a' i) := by
  rw [inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

theorem contextIInf {ι : Type*} {D : B} {a a' : ι → B}
    (h : ∀ i, D ⊓ a i = D ⊓ a' i) :
    D ⊓ (⨅ i, a i) = D ⊓ (⨅ i, a' i) := by
  apply le_antisymm
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    exact ((inf_le_inf_left _ (iInf_le _ i)).trans_eq (h i)).trans inf_le_right
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    exact ((inf_le_inf_left _ (iInf_le _ i)).trans_eq (h i).symm).trans inf_le_right

def namedOverlap (S C : V → B) : B := ⨆ i, S i ⊓ C i

theorem namedClub_context (D : B) {C C' : V → B}
    (h : ∀ i, D ⊓ C i = D ⊓ C' i) :
    D ⊓ LockedRows.clubValue C = D ⊓ LockedRows.clubValue C' := by
  apply contextMeet
  · exact contextIInf (fun _ => contextISup (fun i => h i.val))
  · exact contextIInf (fun j => contextHimp
      (contextIInf (fun _ => contextISup (fun i => h i.val))) (h j.val))

omit [LinearOrder V] in
theorem namedOverlap_context (D : B) (S : V → B) {C C' : V → B}
    (h : ∀ i, D ⊓ C i = D ⊓ C' i) :
    D ⊓ namedOverlap S C = D ⊓ namedOverlap S C' :=
  contextISup (fun i => contextMeet rfl (h i))

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

noncomputable def trueStationary (S : V → B) : B :=
  ⨅ W : N, clubValue (ordinalTrace L W) ⇨ namedOverlap S (ordinalTrace L W)

theorem choose_name_club_exclusion (S : V → B) (d : B)
    (hp : d ≤ (trueStationary S)ᶜ) :
    ∃ W : N, d ≤ clubValue (ordinalTrace L W) ⊓ (namedOverlap S (ordinalTrace L W))ᶜ := by
  let φ (W : N) := clubValue (ordinalTrace L W) ⊓ (namedOverlap S (ordinalTrace L W))ᶜ
  have hChoose (X Y : N) : beq X Y ⊓ φ X ≤ φ Y := by
    let D := beq X Y
    have hh (i : V) : D ⊓ ordinalTrace L X i = D ⊓ ordinalTrace L Y i :=
      name_mem_context (le_refl D) (check (L i))
    have hc := namedClub_context D hh
    have hm := namedOverlap_context D S hh
    exact (contextMeet hc (contextComplement hm)).trans_le inf_le_right
  obtain ⟨W,hW⟩ := maximum_name φ hChoose
  refine ⟨W,?_⟩
  change d ≤ φ W
  rw [hW]
  simpa only [trueStationary,compl_iInf,compl_himp,_root_.sdiff_eq,φ] using hp

/-- Actual Boolean pressing down in the original preparation. A
genuinely named regressive relation on a stationary set has a stationary
constant fibre below one original strengthening. It need not be a
single-valued name. Local versions pose no global well-formedness
obligation on the club chosen from the failed fibre. -/
theorem coherent_actual_named_pressing_down (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (S : V → B) (F : V → V → B) (p : Q)
    (hs : condition p ≤ trueStationary S)
    (hReg : ∀ z, condition p ⊓ S z ≤ ⨆ j : Iio z, F z j.val) :
    ∃ q ≤ p, ∃ j, condition q ≤ trueStationary (fun z => S z ⊓ F z j) := by
  classical
  have hτ := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  let : Nonempty V := Cardinal.mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 (by
      rw [DeltaCount.stage_cof hτ]; exact one_lt_aleph0.trans_le hτ.aleph0_le))
  by_contra! hn
  let Γ := condition p
  let fibre (j z : V) := S z ⊓ F z j
  have hNo (j : V) : Γ ≤ (trueStationary (fibre j))ᶜ := by
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    intro q hq
    have hq' := (roSet_inf _ _ _).1 hq
    obtain ⟨r,hr,hrp⟩ := (lower_mem_double (principalDown Q p) q).1 hq'.1 q le_rfl
    exact False.elim (hn r hrp j ((condition_le_iff _ _).2 ((trueStationary (fibre j)).val.lower hr hq'.2)))
  choose W hW using fun j => choose_name_club_exclusion (fibre j) Γ (hNo j)
  let C (j : V) := ordinalTrace L (W j)
  let K (j : V) := pasteClub (clubValue (C j)) (C j)
  have hK (j : V) : clubValue (K j) = ⊤ := pasteClub_isClub (C j)
  have hCut (j z : V) : Γ ⊓ K j z = Γ ⊓ C j z := by
    have he := congrArg (fun e : B => Γ ⊓ e) (pasteClub_context (clubValue (C j)) (C j) z)
    have hΓ : Γ ≤ clubValue (C j) := (hW j).trans inf_le_left
    simpa only [← inf_assoc,inf_eq_left.2 hΓ] using he
  let D := diagonalClub K
  have hD : clubValue D = ⊤ := coherent_named_diagonal_isClub hν hων hGCH K hK
  let d : N := .sup V (fun i => check (L i)) D
  have hd : ordinalTrace L d = D := by
    funext i
    exact ground_indicator_read _ (ordLabel_inj _) _ i
  have hHit : Γ ≤ namedOverlap S D := by
    have h := hs.trans (iInf_le (fun W : N => clubValue (ordinalTrace L W) ⇨
      namedOverlap S (ordinalTrace L W)) d)
    rw [hd,hD,top_himp] at h
    exact h
  have hZero (z : V) : (Γ ⊓ S z) ⊓ D z ≤ ⊥ := by
    let T := (Γ ⊓ S z) ⊓ D z
    have hb : T ≤ ⨆ j : Iio z, F z j.val := inf_le_left.trans (hReg z)
    calc
      T = T ⊓ (⨆ j : Iio z, F z j.val) := (inf_eq_left.2 hb).symm
      _ = ⨆ j : Iio z, T ⊓ F z j.val := inf_iSup_eq _ _
      _ ≤ ⊥ := by
        apply iSup_le
        intro j
        let Z := T ⊓ F z j.val
        have hΓ : Z ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
        have hS : Z ≤ S z := inf_le_left.trans (inf_le_left.trans inf_le_right)
        have hD' : Z ≤ D z := inf_le_left.trans inf_le_right
        have hK' : Z ≤ K j.val z :=
          hD'.trans (iInf_le (fun x : Iio z => K x.val z) j)
        have hC : Z ≤ C j.val z := (le_inf hΓ hK').trans ((hCut j.val z).trans_le inf_le_right)
        have hh : Z ≤ namedOverlap (fibre j.val) (C j.val) :=
          (le_inf (le_inf hS inf_le_right) hC).trans (le_iSup (fun w => fibre j.val w ⊓ C j.val w) z)
        have hn' := hΓ.trans ((hW j.val).trans inf_le_right)
        exact (le_inf hn' hh).trans_eq compl_inf_eq_bot
  have hbot : Γ ≤ ⊥ := calc
    Γ = Γ ⊓ namedOverlap S D := (inf_eq_left.2 hHit).symm
    _ = ⨆ z, Γ ⊓ (S z ⊓ D z) := inf_iSup_eq _ _
    _ ≤ ⊥ := iSup_le (fun z => (inf_assoc Γ (S z) (D z)).symm.trans_le (hZero z))
  exact roSet_bot p ((condition_le_iff _ _).1 hbot)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

noncomputable def originalStationaryTail (a : Rows) (b z : V) : B := by
  classical
  exact if b < z ∧ Order.cof (Iio z) = ν then pairWord a z else ⊥

/-- Literal original prepared row is stationary in the same internal
all-name sense consumed by pressing down, above any prescribed old bound. -/
theorem originalStationaryTail_top (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (a : Rows) (b : V) :
    trueStationary (originalStationaryTail a b) = ⊤ := by
  classical
  apply top_unique
  apply le_iInf
  intro W
  rw [top_le_iff,himp_eq_top_iff]
  refine (coherent_row_stationary_value hν
    (DeltaCount.regular_small_power_of_local_gch hν hGCH).le (ordinalTrace L W) a b).trans ?_
  apply iSup_le
  intro z
  apply le_iSup_of_le z.val
  rw [originalStationaryTail,ite_eq_left z.property]

theorem coherent_regressive_original_row (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (a : Rows) (b : V) (F : V → V → B) (p : Q)
    (hf : ∀ z, condition p ⊓ originalStationaryTail a b z ≤ ⨆ j : Iio z, F z j.val) :
    ∃ q ≤ p, ∃ j,
      condition q ≤ trueStationary (fun z => originalStationaryTail a b z ⊓ F z j) :=
  coherent_actual_named_pressing_down hν hων hGCH _ F p
    ((originalStationaryTail_top hν hGCH a b).symm ▸ le_top) hf

end LockedRows



namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V I : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
local notation "B" => PosetRO P

/-- Name-valued small intersection is club, not just unbounded.
Closure is checked at each true successor-limit value. -/
theorem actual_named_club_intersection_is_club {ν : Cardinal.{u}} (hων : ℵ₀ < ν)
    (hCof : ℵ₀ < Order.cof V) (hP : Protects P V ν)
    (hClosed : SparseSpectrum.ClosedBelow ν P) (hI : #I ≤ ν)
    (F : I → V → B) (hF : ∀ i, LockedRows.clubValue (F i) = ⊤) :
    LockedRows.clubValue (fun z => ⨅ i, F i z) = ⊤ := by
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro a p _
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,z,hz,h⟩ := named_club_intersection_unbounded hων hCof hP hClosed hI F hF r a
    exact ⟨s,hs,⟨z,hz⟩,(condition_le_iff _ _).1 (le_iInf h)⟩
  · apply le_iInf
    intro z
    rw [top_le_iff,himp_eq_top_iff]
    let U := ⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, ⨅ i, F i x.val
    show U ≤ ⨅ i, F i z.val
    apply le_iInf
    intro j
    have hClause : (⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, F j x.val) ≤ F j z.val := by
      have hh := (hF j).symm.trans_le (inf_le_right :
        LockedRows.clubValue (F j) ≤ ⨅ z : {z : V // IsSuccLimit z},
          ((⨅ a : Iio z.val, ⨆ x : {x : V // a.val < x ∧ x < z.val}, F j x.val) ⇨ F j z.val))
      exact himp_eq_top_iff.1 (top_unique (hh.trans (iInf_le _ z)))
    refine le_trans ?_ hClause
    exact iInf_mono fun a => iSup_mono fun x => iInf_le (fun k => F k x.val) j

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows I : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem trueStationary_mono {S T : V → B} (h : ∀ z, S z ≤ T z) :
    trueStationary S ≤ trueStationary T := by
  apply iInf_mono
  intro W
  apply le_himp_iff.2
  exact (himp_inf_le : ((clubValue (ordinalTrace L W) ⇨ namedOverlap S (ordinalTrace L W)) ⊓
    clubValue (ordinalTrace L W)) ≤ namedOverlap S (ordinalTrace L W)).trans
    (iSup_mono fun z => inf_le_inf_right _ (h z))

/-- The genuine prepared nonstationary ideal is closed under these
internally named unions, precisely at the ν bound. The selected
constant-code part of an internal Δ-system can therefore be obtained
with its original short-array scopes, without specializing all codes. -/
theorem coherent_named_stationary_small_union (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hI : #I ≤ ν) (S : I → V → B) :
    trueStationary (fun z => ⨆ j, S j z) = ⨆ j, trueStationary (S j) := by
  classical
  apply le_antisymm
  · let T := trueStationary (fun z => ⨆ j, S j z)
    let Z := ⨆ j, trueStationary (S j)
    show T ≤ Z
    have cl : (Zᶜ)ᶜ = Z := compl_compl _
    rw [← cl]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    intro p hp
    have h := (condition_le_iff _ _).2 hp
    let Γ := condition p
    have hτ := isRegular_succ hν.aleph0_le
    let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
    have hcof : ℵ₀ < Order.cof V := by rw [DeltaCount.stage_cof hτ]; exact hων.trans (lt_succ ν)
    let : Nonempty V := Cardinal.mk_ne_zero_iff.1 (by
      rw [show #V = succ ν from mk_ord_toType _]
      exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
    let : NoMaxOrder V :=
      (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 (one_lt_aleph0.trans hcof))
    have hNo (j : I) : Γ ≤ (trueStationary (S j))ᶜ :=
      (h.trans inf_le_right).trans (compl_le_compl (le_iSup (fun i => trueStationary (S i)) j))
    choose W hW using fun j => choose_name_club_exclusion (S j) Γ (hNo j)
    let C (j : I) := ordinalTrace L (W j)
    let K (j : I) := pasteClub (clubValue (C j)) (C j)
    have hK (j : I) : clubValue (K j) = ⊤ := pasteClub_isClub (C j)
    have hCut (j : I) (z : V) : Γ ⊓ K j z = Γ ⊓ C j z := by
      have he := congrArg (fun x : B => Γ ⊓ x) (pasteClub_context (clubValue (C j)) (C j) z)
      have hc : Γ ≤ clubValue (C j) := (hW j).trans inf_le_left
      simpa only [← inf_assoc,inf_eq_left.2 hc] using he
    let D (z : V) := ⨅ j, K j z
    have hD : clubValue D = ⊤ := actual_named_club_intersection_is_club hων hcof
      (coherent_preparation_middle_protection_gch hν hGCH) (coherent_rows_closed_short hν)
      hI K hK
    let W' : N := .sup V (fun i => check (L i)) D
    have hd : ordinalTrace L W' = D := by
      funext z
      exact ground_indicator_read _ (ordLabel_inj _) _ z
    have hHit : Γ ≤ namedOverlap (fun z => ⨆ j, S j z) D := by
      have h' := (h.trans inf_le_left : Γ ≤ T).trans (iInf_le
        (fun W : N => clubValue (ordinalTrace L W) ⇨
          namedOverlap (fun z => ⨆ j, S j z) (ordinalTrace L W)) W')
      rw [hd,hD,top_himp] at h'
      exact h'
    have hZero (z : V) (j : I) : Γ ⊓ (S j z ⊓ D z) ≤ ⊥ := by
      let E := Γ ⊓ (S j z ⊓ D z)
      have hC : E ≤ C j z :=
        (le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans
          (iInf_le (fun k => K k z) j))).trans ((hCut j z).trans_le inf_le_right)
      have hp' : E ≤ namedOverlap (S j) (C j) :=
        (le_inf (inf_le_right.trans inf_le_left) hC).trans (le_iSup (fun w => S j w ⊓ C j w) z)
      have hn' := (inf_le_left : E ≤ Γ).trans ((hW j).trans inf_le_right)
      exact (le_inf hn' hp').trans_eq compl_inf_eq_bot
    have hbot : Γ ≤ ⊥ := calc
      Γ = Γ ⊓ namedOverlap (fun z => ⨆ j, S j z) D := (inf_eq_left.2 hHit).symm
      _ = ⨆ z, Γ ⊓ ((⨆ j, S j z) ⊓ D z) := inf_iSup_eq _ _
      _ ≤ ⊥ := by
        apply iSup_le
        intro z
        rw [iSup_inf_eq,inf_iSup_eq]
        exact iSup_le (hZero z)
    exact False.elim (roSet_bot p ((condition_le_iff p ⊥).1 hbot))
  · exact iSup_le fun j => trueStationary_mono (fun z => le_iSup (fun k => S k z) j)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows I : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem trueStationary_context (d : B) {S S' : V → B}
    (h : ∀ z, d ⊓ S z = d ⊓ S' z) :
    d ⊓ trueStationary S = d ⊓ trueStationary S' :=
  contextIInf (fun _W : N => contextHimp rfl
    (contextISup (fun z => contextMeet (h z) rfl)))

/-- An arbitrary actual named short collection of colors on an actual
stationary domain has one stationary colour after actual strengthening.
Color section names may vary with the original preparation. -/
theorem coherent_actual_stationary_colour (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hI : #I ≤ ν) (S : V → B) (F : V → I → B) (p : Q)
    (hS : condition p ≤ trueStationary S)
    (hTot : ∀ z, condition p ⊓ S z ≤ ⨆ i, F z i) :
    ∃ q ≤ p, ∃ i, condition q ≤ trueStationary (fun z => S z ⊓ F z i) := by
  let T (i : I) (z : V) := S z ⊓ F z i
  have h (z : V) : condition p ⊓ S z = condition p ⊓ ⨆ i, T i z := by
    calc
      condition p ⊓ S z = (condition p ⊓ S z) ⊓ (⨆ i, F z i) := (inf_eq_left.2 (hTot z)).symm
      _ = condition p ⊓ (S z ⊓ (⨆ i, F z i)) := inf_assoc _ _ _
      _ = condition p ⊓ ⨆ i, T i z := by rw [inf_iSup_eq (S z)]
  have hNew : condition p ≤ trueStationary (fun z => ⨆ i, T i z) :=
    ((inf_eq_left.2 hS).symm.trans (trueStationary_context _ h)).trans_le inf_le_right
  rw [coherent_named_stationary_small_union hν hων hGCH hI T] at hNew
  exact condition_choose hNew

end LockedRows


namespace EastonGround
open Set Order Cardinal
variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
local notation "B" => PosetRO P

/-- Boolean boundedness of one ordinal subset. -/
def boundedValues (S : V → B) (b : V) : B :=
  ⨅ x : Ioi b, (S x.val)ᶜ

/-- The closure club for an actual named sequence of bounded subsets.
Every earlier support lies strictly below a member of this club. -/
def prefixSealedValues (S : V → V → B) (z : V) : B :=
  ⨅ j : Iio z, ⨅ x : Ici z, (S j.val x.val)ᶜ

theorem actual_named_support_club {ν : Cardinal.{u}} (hων : ℵ₀ < ν)
    (hCof : ℵ₀ < Order.cof V) (hP : Protects P V ν)
    (hClosed : SparseSpectrum.ClosedBelow ν P) (hSize : ∀ z : V, #(Iic z) ≤ ν)
    (S : V → V → B) (hS : ∀ j, (⨆ b, boundedValues (S j) b) = ⊤) :
    LockedRows.clubValue (prefixSealedValues S) = ⊤ := by
  have hm (j : V) : Monotone (boundedValues (S j)) := by
    intro a b hab
    apply le_iInf
    intro x
    exact iInf_le _ (⟨x.val,hab.trans_lt x.property⟩ : Ioi a)
  have hUnb (p : P) (a : V) : ∃ q ≤ p, ∃ z > a, condition q ≤ prefixSealedValues S z := by
    let D (u v : P × V) := ∀ j ≤ u.2, condition v.1 ≤ boundedValues (S j) v.2
    have hD (u : P × V) : ∃ v : P × V, v.1 ≤ u.1 ∧ u.2 < v.2 ∧ D u v := by
      obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hP (hSize u.2)
        (fun j : Iic u.2 => boundedValues (S j.val)) u.1 (fun j => hS j.val)
      obtain ⟨b',hb'⟩ := exists_gt (max b u.2)
      exact ⟨(q,b'),hq,(le_max_right b u.2).trans_lt hb',fun j hj =>
        (hb ⟨j,hj⟩).trans (iSup_le (fun x : Iic b => hm j (x.property.trans
          ((le_max_left b u.2).trans hb'.le))))⟩
    obtain ⟨q,hq,z,hz,_,s,hs,hC⟩ := actual_omega_cut_fusion hων hCof hClosed D hD p a
    refine ⟨q,hq,z,hz,?_⟩
    apply le_iInf
    intro j
    apply le_iInf
    intro x
    obtain ⟨n,hn⟩ := hC j.val j.property
    have hq' := (condition_mono (hs (n+1)).1).trans ((hs n).2.2 j.val (hn n le_rfl).le)
    exact hq'.trans (iInf_le _ (⟨x.val,(hs (n+1)).2.1.trans_le x.property⟩ : Ioi (s (n+1)).2))
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro a p _
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨q,hq,z,hz,h⟩ := hUnb r a
    exact ⟨q,hq,⟨z,hz⟩,(condition_le_iff _ _).1 h⟩
  · apply le_iInf
    intro z
    rw [top_le_iff,himp_eq_top_iff]
    let D := ⨅ a : Iio z.val, ⨆ c : {c : V // a.val < c ∧ c < z.val}, prefixSealedValues S c.val
    show D ≤ prefixSealedValues S z.val
    apply le_iInf
    intro j
    apply le_iInf
    intro x
    refine (iInf_le _ j).trans ?_
    apply iSup_le
    intro c
    exact (iInf_le _ (⟨j.val,c.property.1⟩ : Iio c.val)).trans
      (iInf_le _ (⟨x.val,c.property.2.le.trans x.property⟩ : Ici c.val))

end EastonGround


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Intersecting an actual stationary name with an actual club preserves
stationarity in the same original algebra, not just in a generic trace. -/
theorem trueStationary_meet_global_club (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (S C : V → B) (hC : clubValue C = ⊤) :
    trueStationary S ≤ trueStationary (fun z => S z ⊓ C z) := by
  classical
  have hτ := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hcof : ℵ₀ < Order.cof V := by rw [DeltaCount.stage_cof hτ]; exact hων.trans (lt_succ ν)
  let : Nonempty V := Cardinal.mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
  let : NoMaxOrder V :=
    (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 (one_lt_aleph0.trans hcof))
  apply le_iInf
  intro W
  apply le_himp_iff.2
  let G := ordinalTrace L W
  let D := trueStationary S ⊓ clubValue G
  let G' := pasteClub (clubValue G) G
  have hG' : clubValue G' = ⊤ := pasteClub_isClub G
  let E (i : ULift.{u} Bool) (z : V) : B := if i.down then C z else G' z
  have hE (i : ULift.{u} Bool) : clubValue (E i) = ⊤ := by
    cases e : i.down
    · simpa only [E,e,Bool.false_eq_true,ite_false] using hG'
    · simpa only [E,e,ite_true] using hC
  have hI : #(ULift.{u} Bool) ≤ ν := by
    rw [mk_uLift,Cardinal.mk_fintype,show Fintype.card Bool = 2 from rfl,Cardinal.lift_natCast]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hν.aleph0_le
  have href (z : V) : (⨅ i, E i z) = C z ⊓ G' z := by
    apply le_antisymm
    · exact le_inf ((iInf_le _ (ULift.up true)).trans_eq (ite_eq_left rfl))
        ((iInf_le _ (ULift.up false)).trans_eq (ite_eq_right Bool.false_ne_true))
    · apply le_iInf
      intro i
      cases e : i.down
      · simpa only [E,e,Bool.false_eq_true,ite_false] using (inf_le_right : C z ⊓ G' z ≤ G' z)
      · simpa only [E,e,ite_true] using (inf_le_left : C z ⊓ G' z ≤ C z)
  let R(z : V) : B := C z ⊓ G' z
  have hR : clubValue R = ⊤ := by
    rw [show R = (fun z => ⨅ i, E i z) from funext (fun z => (href z).symm)]
    exact actual_named_club_intersection_is_club hων hcof
      (coherent_preparation_middle_protection_gch hν hGCH) (coherent_rows_closed_short hν) hI E hE
  let Y : N := .sup V (fun z => check (L z)) R
  have hY : ordinalTrace L Y = R := funext (fun z => ground_indicator_read _ (ordLabel_inj _) _ z)
  have hHit : D ≤ namedOverlap S R := by
    have h := (inf_le_left : D ≤ trueStationary S).trans
      (iInf_le (fun W : N => clubValue (ordinalTrace L W) ⇨ namedOverlap S (ordinalTrace L W)) Y)
    rwa [hY,hR,top_himp] at h
  change D ≤ namedOverlap (fun z => S z ⊓ C z) G
  have hCut (z : V) : D ⊓ G' z = D ⊓ G z := by
    have h := congrArg (fun b : B => D ⊓ b) (pasteClub_context (clubValue G) G z)
    have he : D ⊓ clubValue G = D := inf_eq_left.2 inf_le_right
    simpa only [← inf_assoc,he] using h
  have hh : D ⊓ namedOverlap S R = D ⊓ namedOverlap (fun z => S z ⊓ C z) G := by
    apply contextISup
    intro z
    change D ⊓ (S z ⊓ (C z ⊓ G' z)) = D ⊓ ((S z ⊓ C z) ⊓ G z)
    rw [← inf_assoc (S z)]
    exact contextMeet rfl (hCut z)
  exact (inf_eq_left.2 hHit).symm.trans_le (hh.trans_le inf_le_right)

end LockedRows



namespace EastonGround
open Set Cardinal Ordinal Order EastonBV EastonBV.Name
variable {P X I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Exact full range of an arbitrary short family of names, including
all possible members of the named set rather than only listed labels. -/
def completeRangeValue (C : N) (e : I → N) : B :=
  ⨅ w : N, ((mem w C ⇨ ⨆ i, beq w (e i)) ⊓ ((⨆ i, beq w (e i)) ⇨ mem w C))

theorem completeRangeValue_context (d : B) {C : N} {e : I → N}
    (h : d ≤ completeRangeValue C e) (w : N) :
    d ⊓ mem w C = d ⊓ (⨆ i, beq w (e i)) := by
  have hw := h.trans (iInf_le _ w)
  exact (le_inf inf_le_left (le_himp_iff.1 (hw.trans inf_le_left))).antisymm
    (le_inf inf_le_left (le_himp_iff.1 (hw.trans inf_le_right)))

/-- Short capture in any actual earlier closed forcing, not just the
original preparation and not a bank of presupposed raw names. -/
theorem prefix_capture_named_small_set {ν : Cardinal.{u}}
    (hP : SparseSpectrum.ClosedBelow ν P) (hI : #I < ν)
    (label : X → PSet.{u}) (value : I → N) (G : N) (p : P)
    (h : ∀ i, condition p ≤ mem (value i) (check (.mk X label)))
    (hRange : ∀ w : N, condition p ⊓ mem w G =
      condition p ⊓ (⨆ i : I, beq w (value i))) :
    ∃ q ≤ p, ∃ f : I → X, condition q ≤ beq G (check (.mk I (label ∘ f))) := by
  have hh (i : I) : condition p ≤ ⨆ x, beq (value i) (check (label x)) := by
    have hi := h i
    change condition p ≤ ⨆ x : X, (⊤ : B) ⊓ beq (value i) (check (label x)) at hi
    simpa only [top_inf_eq] using hi
  obtain ⟨q,hq,f,hf⟩ := ro_decide_short ν hP hI
    (fun i x => beq (value i) (check (label x))) p hh
  let C := condition q
  let R : N := check (.mk I (label ∘ f))
  have hp : C ≤ condition p := condition_mono hq
  have hmem (w : N) : C ⊓ mem w G = C ⊓ mem w R := by
    have h₁ : C ⊓ mem w G = C ⊓ (⨆ i : I, beq w (value i)) := by
      have he := congrArg (fun x : B => C ⊓ x) (hRange w)
      simpa only [← inf_assoc,inf_eq_left.2 hp] using he
    rw [h₁]
    change C ⊓ (⨆ i : I, beq w (value i)) = C ⊓
      (⨆ i : I, (⊤ : B) ⊓ beq w (check (label (f i))))
    simp only [top_inf_eq,inf_iSup_eq]
    apply iSup_congr
    intro i
    have h₂ : C ⊓ beq w (value i) ≤ beq w (check (label (f i))) :=
      (le_inf inf_le_right (inf_le_left.trans (hf i))).trans (beq_trans _ _ _)
    have h₃ : C ⊓ beq w (check (label (f i))) ≤ beq w (value i) :=
      (le_inf inf_le_right (inf_le_left.trans ((hf i).trans (beq_symm _ _).le))).trans
        (beq_trans _ _ _)
    exact (le_inf inf_le_left h₂).antisymm (le_inf inf_le_left h₃)
  refine ⟨q,hq,f,?_⟩
  apply ext_le
  · exact fun w => (hmem w).trans_le inf_le_right
  · exact fun w => (hmem w).symm.trans_le inf_le_right

end EastonGround

namespace EastonGround
open Set Order
variable {P : Type u} [Preorder P]
theorem le_of_positive_dense {D E : PosetRO P}
    (h : ∀ p ∈ roSet D, ∃ q ≤ p, q ∈ roSet E) :
    D ≤ E := by
  intro p hp
  apply (regularize_roSet E p).1
  intro r hr
  exact h r (D.val.lower hr hp)
end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

/-- Arbitrary short named supports can be locally (but not jointly)
read as one actual old short support. The relevant hF is derived from
literal W-name short capture, not selection of the entire ν⁺ array. -/
def CapturableSupports (F : V → V → B) : Prop :=
  ∀ z (p : Q), ∃ q ≤ p, ∃ S : Set V, #S < ν ∧
    ∀ x, condition q ≤ (by classical exact if x ∈ S then F z x else (F z x)ᶜ)

theorem capturable_supports_bounded (hν : ν.IsRegular) {F : V → V → B}
    (hF : CapturableSupports F) (z : V) : (⨆ b, boundedValues (F z) b) = ⊤ := by
  classical
  have hτ := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hCof : Order.cof V = succ ν := DeltaCount.stage_cof hτ
  apply top_unique
  apply le_of_positive_dense
  intro p _
  obtain ⟨q,hq,S,hS,hRead⟩ := hF z p
  have hB : BddAbove S := BddAbove.of_not_isCofinal (fun h =>
    ((hS.trans (lt_succ ν)).trans_eq hCof.symm).not_ge (cof_le h))
  obtain ⟨b,hb⟩ := hB
  have hQ : condition q ≤ boundedValues (F z) b := by
    apply le_iInf
    intro x
    have hx : x.val ∉ S := fun h => x.property.not_ge (hb h)
    simpa only [ite_eq_right hx] using hRead x.val
  exact ⟨q,hq,(condition_le_iff _ _).1 (hQ.trans (le_iSup (boundedValues (F z)) b))⟩

noncomputable def cutBoundValue (F : V → V → B) (z b : V) : B := by
  classical
  exact if b < z then ⨅ x : {x : V // b < x ∧ x < z}, (F z x.val)ᶜ else ⊥

/-- Inner regressive cut: each captured short support has a bounded
part below every relevant true station of cofinality ν. -/
theorem support_regressive_on_original_row {F : V → V → B} (hF : CapturableSupports F)
    (a : Rows) (b : V) (C : V → B) (p : Q) (z : V) :
    condition p ⊓ (originalStationaryTail a b z ⊓ C z) ≤
      ⨆ j : Iio z, cutBoundValue F z j.val := by
  classical
  by_cases hf : b < z ∧ Order.cof (Iio z) = ν
  · apply le_of_positive_dense
    intro r _
    obtain ⟨q,hq,S,hS,hRead⟩ := hF z r
    let U : Set (Iio z) := Subtype.val ⁻¹' S
    have hCard : #U < ν :=
      (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt hS
    have hBound : BddAbove U := BddAbove.of_not_isCofinal (fun h =>
      (hCard.trans_eq hf.2.symm).not_ge (cof_le h))
    obtain ⟨j,hj⟩ := hBound
    have hAct : condition q ≤ cutBoundValue F z j.val := by
      rw [cutBoundValue,ite_eq_left (show j.val < z from j.property)]
      apply le_iInf
      intro x
      have hx : x.val ∉ S := fun hh =>
        x.property.1.not_ge (show x.val ≤ j.val from hj (show (⟨x.val,x.property.2⟩ : Iio z) ∈ U from hh))
      simpa only [ite_eq_right hx] using hRead x.val
    exact ⟨q,hq,(condition_le_iff _ _).1 (hAct.trans (le_iSup (fun k : Iio z => cutBoundValue F z k.val) j))⟩
  · rw [originalStationaryTail,ite_eq_right hf,bot_inf_eq,inf_bot_eq]
    exact bot_le

noncomputable def namedRootRead (F : V → V → B) (z : V) (U : Set V) : B := by
  classical
  exact ⨅ x : Iio z, if x.val ∈ U then F z x.val else (F z x.val)ᶜ

theorem named_cut_ground_roots_cover {F : V → V → B} (hF : CapturableSupports F)
    (W : V → B) (p : Q) (z b : V) :
    condition p ⊓ (W z ⊓ cutBoundValue F z b) ≤
      ⨆ U : {S : Set V // S ⊆ Iic b ∧ #S < ν}, namedRootRead F z U.val := by
  classical
  by_cases hz : b < z
  · apply le_of_positive_dense
    intro r h
    have hr := (condition_le_iff _ _).2 h
    obtain ⟨q,hq,T,hT,hRead⟩ := hF z r
    let S := T ∩ Iio z
    have hBound (x : V) (hx : x ∈ S) : x ≤ b := by
      by_contra! hb
      have hn := ((condition_mono hq).trans (hr.trans (inf_le_right.trans inf_le_right)))
      rw [cutBoundValue,ite_eq_left hz] at hn
      have ho := hn.trans (iInf_le (fun y : {y : V // b < y ∧ y < z} => (F z y.val)ᶜ)
        ⟨x,hb,hx.2⟩)
      have hy := hRead x
      rw [ite_eq_left hx.1] at hy
      have h0 := (le_inf hy ho).trans_eq inf_compl_eq_bot
      exact roSet_bot _ ((condition_le_iff _ _).1 h0)
    let U : {S : Set V // S ⊆ Iic b ∧ #S < ν} :=
      ⟨S,⟨fun x hx => hBound x hx,(mk_le_mk_of_subset inter_subset_left).trans_lt hT⟩⟩
    have hRoot : condition q ≤ namedRootRead F z U.val := by
      apply le_iInf
      intro x
      have he : x.val ∈ U.val ↔ x.val ∈ T :=
        ⟨fun h => h.1,fun h => ⟨h,x.property⟩⟩
      simpa only [he] using hRead x.val
    exact ⟨q,hq,(condition_le_iff _ _).1 (hRoot.trans (le_iSup (fun u : {S : Set V // S ⊆ Iic b ∧ #S < ν} => namedRootRead F z u.val) U))⟩
  · rw [cutBoundValue,ite_eq_right hz,inf_bot_eq,inf_bot_eq]
    exact bot_le

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

/-- Genuine internal stationary Δ-system on the original prepared
stationary row. Each short support may be an arbitrary name; there
is no simultaneous ground-deciding hypothesis on the whole roster. -/
theorem coherent_actual_named_support_delta (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (F : V → V → B) (hF : CapturableSupports F) (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ U : Set V, #U < ν ∧ ∃ H : V → B, condition q ≤ trueStationary H ∧
      ∀ x y, x < y → ∀ v,
        condition q ⊓ (H x ⊓ H y) ≤
          (by classical exact if v ∈ U then F x v ⊓ F y v else (F x v ⊓ F y v)ᶜ) := by
  classical
  have hτ := isRegular_succ hν.aleph0_le
  let : IsRegularCardinalOrder V := DeltaCount.regularStage hτ
  have hcof : ℵ₀ < Order.cof V := by rw [DeltaCount.stage_cof hτ]; exact hων.trans (lt_succ ν)
  let : Nonempty V := Cardinal.mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
  let : NoMaxOrder V :=
    (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 (one_lt_aleph0.trans hcof))
  have hSize (x : V) : #(Iic x) ≤ ν := by
    obtain ⟨b,hb⟩ := exists_gt x
    let e (y : Iic x) : Iio b := ⟨y.val,y.property.trans_lt hb⟩
    have hinj : Function.Injective e := fun _ _ h => Subtype.ext
      (congrArg (fun z : Iio b => z.val) h)
    exact (mk_le_of_injective hinj).trans (Order.lt_succ_iff.1 (DeltaCount.stage_initial_small b))
  let C := prefixSealedValues F
  let W (x : V) := originalStationaryTail a base x ⊓ C x
  have hClub : clubValue C = ⊤ := actual_named_support_club hων hcof
    (coherent_preparation_middle_protection_gch hν hGCH) (coherent_rows_closed_short hν)
    hSize F (capturable_supports_bounded hν hF)
  have hW : condition p ≤ trueStationary W :=
    (((originalStationaryTail_top hν hGCH a base).symm ▸ le_top :
      condition p ≤ trueStationary (originalStationaryTail a base))).trans
      (trueStationary_meet_global_club hν hων hGCH _ C hClub)
  obtain ⟨r,hr,b,hR⟩ := coherent_actual_named_pressing_down hν hων hGCH W (cutBoundValue F) p
    hW (support_regressive_on_original_row hF a base C p)
  let T (z : V) := W z ⊓ cutBoundValue F z b
  let R := {S : Set V // S ⊆ Iic b ∧ #S < ν}
  have hRCard : #R ≤ ν := DeltaCount.small_subsets_in_card_le (Iic b) hν.aleph0_le le_rfl
    (hSize b) (DeltaCount.regular_small_power_of_local_gch hν hGCH).le
  obtain ⟨q,hqr,U,hU⟩ := coherent_actual_stationary_colour hν hων hGCH hRCard T
    (fun z (U : R) => namedRootRead F z U.val) r hR
    (fun z => named_cut_ground_roots_cover hF W r z b)
  let H (z : V) := T z ⊓ namedRootRead F z U.val
  refine ⟨q,hqr.trans hr,U.val,U.property.2,H,hU,?_⟩
  intro x y hxy v
  let D := condition q ⊓ (H x ⊓ H y)
  have hx : D ≤ H x := inf_le_right.trans inf_le_left
  have hy : D ≤ H y := inf_le_right.trans inf_le_right
  by_cases hbx : b < x
  · have hby : b < y := hbx.trans hxy
    have hRo (z : V) (hz : D ≤ H z) {v : V} (hv : v < z) :
        D ≤ if v ∈ U.val then F z v else (F z v)ᶜ :=
      (hz.trans inf_le_right).trans (iInf_le
        (fun j : Iio z => if j.val ∈ U.val then F z j.val else (F z j.val)ᶜ) ⟨v,hv⟩)
    by_cases hv : v ∈ U.val
    · have hb : v ≤ b := U.property.1 hv
      have hX := hRo x hx (hb.trans_lt hbx)
      have hY := hRo y hy (hb.trans_lt hby)
      rw [ite_eq_left hv] at hX hY ⊢
      exact le_inf hX hY
    · rw [ite_eq_right hv]
      by_cases hvy : v < y
      · have hY := hRo y hy hvy
        rw [ite_eq_right hv] at hY
        exact hY.trans (compl_le_compl inf_le_right)
      · have hyC : D ≤ prefixSealedValues F y := hy.trans
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
        have hn : D ≤ (F x v)ᶜ := (hyC.trans
          (iInf_le (fun j : Iio y => ⨅ s : Ici y, (F j.val s.val)ᶜ) ⟨x,hxy⟩)).trans
            (iInf_le _ (⟨v,le_of_not_gt hvy⟩ : Ici y))
        exact hn.trans (compl_le_compl inf_le_left)
  · have hn := hx.trans (inf_le_left.trans inf_le_right)
    rw [cutBoundValue,ite_eq_right hbx] at hn
    exact hn.trans bot_le

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- The literal internal shortness of a named ordinal support. The
enumerator ranges over all genuine names, not prespecified old labels. -/
noncomputable def shortOrdinalSupport (R : N) : B :=
  ⨆ i : DeltaCount.Stage ν, ⨆ e : i.toOrd.val.ToType → N,
    (⨅ j, mem (e j) (check (ordPreset (succ ν).ord))) ⊓ completeRangeValue R e

theorem read_old_ordinal_range {I : Type u} (f : I → V) (x : V) :
    ordinalTrace L (check (.mk I (L ∘ f)) : N) x =
      (by classical exact if x ∈ range f then ⊤ else ⊥) := by
  classical
  change (⨆ i : I, (⊤ : B) ⊓ beq (check (L x)) (check (L (f i)))) =
    if x ∈ range f then ⊤ else ⊥
  simp only [top_inf_eq,check_beq]
  by_cases h : x ∈ range f
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    apply top_unique
    exact le_iSup_of_le i (by rw [hi,ite_eq_left (PSet.Equiv.refl _)])
  · rw [ite_eq_right h]
    apply bot_unique
    apply iSup_le
    intro i
    rw [ite_eq_right (fun hh => h ⟨i,(ordLabel_inj _ _ _ hh).symm⟩)]

theorem names_give_capturable_ordinal_supports (hν : ν.IsRegular) (R : V → N)
    (hR : ∀ z, shortOrdinalSupport (R z) = ⊤) :
    CapturableSupports (fun z => ordinalTrace L (R z)) := by
  classical
  intro z p
  have hTot : condition p ≤ shortOrdinalSupport (R z) := (hR z).symm ▸ le_top
  obtain ⟨r,hr,i,hi⟩ := condition_choose (show condition p ≤
    ⨆ i : DeltaCount.Stage ν, ⨆ e : i.toOrd.val.ToType → N,
      (⨅ j, mem (e j) (check (ordPreset (succ ν).ord))) ⊓ completeRangeValue (R z) e from hTot)
  obtain ⟨s,hs,e,he⟩ := condition_choose hi
  have hI : #(i.toOrd.val.ToType) < ν :=
    (mk_toType _).trans_lt (Cardinal.lt_ord.1 i.toOrd.property)
  obtain ⟨q,hq,f,hf⟩ := prefix_capture_named_small_set (coherent_rows_closed_short hν)
    hI L e (R z) s (fun j => by
      have hh := he.trans (inf_le_left.trans (iInf_le _ j))
      rwa [check_ordPreset] at hh)
    (completeRangeValue_context _ (he.trans inf_le_right))
  refine ⟨q,hq.trans (hs.trans hr),range f,mk_range_le.trans_lt hI,?_⟩
  intro x
  have hh : condition q ⊓ ordinalTrace L (R z) x =
      condition q ⊓ ordinalTrace L (check (.mk _ (L ∘ f)) : N) x :=
    name_mem_context hf (check (L x))
  rw [read_old_ordinal_range f x] at hh
  by_cases hx : x ∈ range f
  · rw [ite_eq_left hx,inf_top_eq] at hh
    rw [ite_eq_left hx]
    exact hh.symm.trans_le inf_le_right
  · rw [ite_eq_right hx,inf_bot_eq] at hh
    rw [ite_eq_right hx]
    exact le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 hh.le)

/-- Unconditional original internally named Δ-system for the old
regular check-τ labels: all supports are arbitrary W-names satisfying
the literal shortness clause, and no old/support synchrony is assumed. -/
theorem coherent_actual_short_ordinal_delta (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (R : V → N) (hR : ∀ z, shortOrdinalSupport (R z) = ⊤)
    (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ U : Set V, #U < ν ∧ ∃ H : V → B, condition q ≤ trueStationary H ∧
      ∀ x y, x < y → ∀ v,
        condition q ⊓ (H x ⊓ H y) ≤
          (by classical exact if v ∈ U then ordinalTrace L (R x) v ⊓ ordinalTrace L (R y) v
            else (ordinalTrace L (R x) v ⊓ ordinalTrace L (R y) v)ᶜ) :=
  coherent_actual_named_support_delta hν hων hGCH _ (names_give_capturable_ordinal_supports hν R hR)
    a base p

end LockedRows



namespace ShelahActual
open Set Cardinal Ordinal EastonGround
variable {V : Type u} {ν : Cardinal.{u}}

/-- Sh:175a §1.4, stage zero condition: a small induced reflexive
and symmetric graph. No part of the edge set lies outside the domain. -/
structure FirstGraph (V : Type u) (ν : Cardinal.{u}) where
  vertices : Set V
  small : #vertices < ν
  edge : V → V → Prop
  supported : ∀ {x y}, edge x y → x ∈ vertices ∧ y ∈ vertices
  symmetric : ∀ {x y}, edge x y → edge y x
  reflexive : ∀ {x}, x ∈ vertices → edge x x

instance : Preorder (FirstGraph V ν) where
  le p q := q.vertices ⊆ p.vertices ∧
    ∀ x ∈ q.vertices, ∀ y ∈ q.vertices, (p.edge x y ↔ q.edge x y)
  le_refl _ := ⟨Subset.rfl,fun _ _ _ _ => Iff.rfl⟩
  le_trans a b c h₁ h₂ := ⟨h₂.1.trans h₁.1,fun x hx y hy =>
    (h₁.2 x (h₂.1 hx) y (h₂.1 hy)).trans (h₂.2 x hx y hy)⟩

theorem graph_vertices_mono {p q : FirstGraph V ν} (h : p ≤ q) :
    q.vertices ⊆ p.vertices := h.1

theorem graph_edge_iff {p q : FirstGraph V ν} (h : p ≤ q)
    {x y : V} (hx : x ∈ q.vertices) (hy : y ∈ q.vertices) :
    p.edge x y ↔ q.edge x y := h.2 x hx y hy

theorem graph_edge_mono {p q : FirstGraph V ν} (h : p ≤ q)
    {x y : V} (e : q.edge x y) : p.edge x y :=
  (graph_edge_iff h (q.supported e).1 (q.supported e).2).2 e

/-- Directed union is still literally the union of edges, not a
re-interpretation of old edge names. -/
def graphUnion {I : Type u} (hν : ν.IsRegular) (hI : #I < ν)
    (f : I → FirstGraph V ν) : FirstGraph V ν where
  vertices := ⋃ i, (f i).vertices
  small := (card_iUnion_lt_iff_forall_of_isRegular hν hI).2 (fun i => (f i).small)
  edge x y := ∃ i, (f i).edge x y
  supported := by
    rintro x y ⟨i,e⟩
    exact ⟨mem_iUnion.2 ⟨i,((f i).supported e).1⟩,mem_iUnion.2 ⟨i,((f i).supported e).2⟩⟩
  symmetric := by
    rintro x y ⟨i,e⟩
    exact ⟨i,(f i).symmetric e⟩
  reflexive := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact ⟨i,(f i).reflexive hi⟩

theorem graphUnion_stronger {I : Type u} (hν : ν.IsRegular) (hI : #I < ν)
    (f : I → FirstGraph V ν) (hf : ∀ i j, ∃ k, f k ≤ f i ∧ f k ≤ f j) (i : I) :
    graphUnion hν hI f ≤ f i := by
  refine ⟨(fun x hx => mem_iUnion.2 ⟨i,hx⟩),fun x hx y hy => ?_⟩
  constructor
  · rintro ⟨j,e⟩
    obtain ⟨k,hki,hkj⟩ := hf i j
    exact (graph_edge_iff hki hx hy).1 (graph_edge_mono hkj e)
  · exact fun h => ⟨i,h⟩

theorem firstGraph_closed (hν : ν.IsRegular) :
    SparseSpectrum.ClosedBelow ν (FirstGraph V ν) := by
  intro o ho p hp
  have hI : #(o.ToType) < ν := (mk_toType o).trans_lt ho
  refine ⟨graphUnion hν hI p,graphUnion_stronger hν hI p ?_⟩
  exact fun i j => ⟨max i j,hp (le_max_left i j),hp (le_max_right i j)⟩

/-- Plant a new vertex and prescribe all its signs towards the old
domain. Outside the old domain the prescription is ignored. -/
def graphPlant (hν : ν.IsRegular) (g : FirstGraph V ν) (z : V)
    (s : V → Prop) : FirstGraph V ν where
  vertices := insert z g.vertices
  small := by
    have h₁ : #({z} : Set V) < ν := by
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le hν.aleph0_le
    rw [show insert z g.vertices = {z} ∪ g.vertices by ext x; simp]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le h₁ g.small)
  edge x y := g.edge x y ∨ (x = z ∧ y = z) ∨
    (x = z ∧ y ∈ g.vertices ∧ s y) ∨ (y = z ∧ x ∈ g.vertices ∧ s x)
  supported := by
    intro x y e
    rcases e with e|⟨rfl,rfl⟩|⟨rfl,hy,_⟩|⟨rfl,hx,_⟩
    · exact ⟨mem_insert_of_mem _ (g.supported e).1,mem_insert_of_mem _ (g.supported e).2⟩
    · exact ⟨mem_insert _ _,mem_insert _ _⟩
    · exact ⟨mem_insert _ _,mem_insert_of_mem _ hy⟩
    · exact ⟨mem_insert_of_mem _ hx,mem_insert _ _⟩
  symmetric := by
    intro x y e
    rcases e with e|⟨hx,hy⟩|⟨hx,hy,h⟩|⟨hy,hx,h⟩
    · exact Or.inl (g.symmetric e)
    · exact Or.inr (Or.inl ⟨hy,hx⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hx,hy,h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy,hx,h⟩))
  reflexive := by
    intro x hx
    rcases mem_insert_iff.1 hx with rfl|h
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl (g.reflexive h)

theorem graphPlant_stronger (hν : ν.IsRegular) (g : FirstGraph V ν)
    {z : V} (hz : z ∉ g.vertices) (s : V → Prop) :
    graphPlant hν g z s ≤ g := by
  refine ⟨subset_insert _ _,fun x hx y hy => ?_⟩
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  change (g.edge x y ∨ (x = z ∧ y = z) ∨
    (x = z ∧ y ∈ g.vertices ∧ s y) ∨ (y = z ∧ x ∈ g.vertices ∧ s x)) ↔ g.edge x y
  simp [hxz,hyz]

theorem graphPlant_sign (hν : ν.IsRegular) (g : FirstGraph V ν) {z x : V}
    (hz : z ∉ g.vertices) (hx : x ∈ g.vertices) (s : V → Prop) :
    (graphPlant hν g z s).edge z x ↔ s x := by
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hn : ¬ g.edge z x := fun h => hz (g.supported h).1
  change (g.edge z x ∨ (z = z ∧ x = z) ∨
    (z = z ∧ x ∈ g.vertices ∧ s x) ∨ (x = z ∧ z ∈ g.vertices ∧ s z)) ↔ s x
  simp [hxz,hx,hn]

theorem prep_firstGraph_closed {P : Type u} [Preorder P]
    (hν : ν.IsRegular) (hP : SparseSpectrum.ClosedBelow ν P) :
    SparseSpectrum.ClosedBelow ν (P × FirstGraph V ν) := by
  intro o ho p hp
  obtain ⟨q,hq⟩ := hP o ho (fun i => (p i).1) (fun _ _ h => (hp h).1)
  obtain ⟨g,hg⟩ := firstGraph_closed (V := V) hν o ho (fun i => (p i).2)
    (fun _ _ h => (hp h).2)
  exact ⟨(q,g),fun i => ⟨hq i,hg i⟩⟩

end ShelahActual


namespace ShelahActual
open Set Cardinal Ordinal Order EastonGround SparseSpectrum
variable {V : Type u} {ν : Cardinal.{u}}

def firstGraphMerge (hν : ν.IsRegular) (g h : FirstGraph V ν) : FirstGraph V ν where
  vertices := g.vertices ∪ h.vertices
  small := (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le g.small h.small)
  edge x y := g.edge x y ∨ h.edge x y
  supported := by
    rintro x y (e | e)
    · exact ⟨Or.inl (g.supported e).1,Or.inl (g.supported e).2⟩
    · exact ⟨Or.inr (h.supported e).1,Or.inr (h.supported e).2⟩
  symmetric := by
    rintro x y (e | e)
    · exact Or.inl (g.symmetric e)
    · exact Or.inr (h.symmetric e)
  reflexive := by
    rintro x (hx | hx)
    · exact Or.inl (g.reflexive hx)
    · exact Or.inr (h.reflexive hx)

theorem firstGraphMerge_compatible (hν : ν.IsRegular) (g h : FirstGraph V ν)
    (hAgree : ∀ x ∈ g.vertices ∩ h.vertices, ∀ y ∈ g.vertices ∩ h.vertices,
      (g.edge x y ↔ h.edge x y)) :
    SparseNames.Compatible g h := by
  refine ⟨firstGraphMerge hν g h,⟨fun _ e => Or.inl e,?_⟩,⟨fun _ e => Or.inr e,?_⟩⟩
  · intro x hx y hy
    constructor
    · rintro (e | e)
      · exact e
      · exact (hAgree x ⟨hx,(h.supported e).1⟩ y ⟨hy,(h.supported e).2⟩).2 e
    · exact Or.inl
  · intro x hx y hy
    constructor
    · rintro (e | e)
      · exact (hAgree x ⟨(g.supported e).1,hx⟩ y ⟨(g.supported e).2,hy⟩).1 e
      · exact e
    · exact Or.inr

noncomputable def firstGraphRootColour (U : Set V) (g : FirstGraph V ν) : U → U → ULift.{u} Bool :=
  fun x y => by classical exact ULift.up (decide (g.edge x.val y.val))

theorem firstGraphRootColours_small (hν : ν.IsRegular) (hPow : ν ^< ν ≤ ν)
    (U : Set V) (hU : #U < ν) : #(U → U → ULift.{u} Bool) ≤ ν := by
  have hb : #(ULift.{u} Bool) ≤ ν := by
    rw [mk_uLift,Cardinal.mk_fintype,show Fintype.card Bool = 2 from rfl,Cardinal.lift_natCast]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hν.aleph0_le
  have ha := (card_pi_le_power (fun _ : U => ULift.{u} Bool) (fun _ => hb)).trans
    ((le_powerlt ν hU).trans hPow)
  exact (card_pi_le_power (fun _ : U => U → ULift.{u} Bool) (fun _ => ha)).trans
    ((le_powerlt ν hU).trans hPow)

theorem firstGraphRootColour_compatible (hν : ν.IsRegular)
    {U : Set V} {g h : FirstGraph V ν} (hU : g.vertices ∩ h.vertices = U)
    (hC : firstGraphRootColour U g = firstGraphRootColour U h) : SparseNames.Compatible g h := by
  classical
  apply firstGraphMerge_compatible hν g h
  intro x hx y hy
  rw [hU] at hx hy
  have he := congrArg ULift.down (congrFun (congrFun hC (⟨x,hx⟩ : U)) (⟨y,hy⟩ : U))
  change decide (g.edge x y) = decide (h.edge x y) at he
  constructor
  · intro h
    exact of_decide_eq_true (he.symm.trans (decide_eq_true h))
  · intro h
    exact of_decide_eq_true (he.trans (decide_eq_true h))

end ShelahActual

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "G" => FirstGraph V ν

/-- Every truly stationary name is unbounded in the actual proper-cut
ordinal, not merely nonempty in a ground interpretation. -/
theorem trueStationary_unbounded_actual (hν : ν.IsRegular) (S : V → B) (b : V) :
    trueStationary S ≤ ⨆ z : Ioi b, S z.val := by
  classical
  let : Nonempty V := ⟨b⟩
  have hCof : 1 < Order.cof V := by
    rw [DeltaCount.stage_cof (isRegular_succ hν.aleph0_le)]
    exact one_lt_aleph0.trans_le (isRegular_succ hν.aleph0_le).aleph0_le
  let : NoMaxOrder V := (noTopOrder_iff_noMaxOrder _).1 (Order.one_lt_cof_iff.1 hCof)
  let C : V → B := fun z => if b < z then ⊤ else ⊥
  let W : N := check (.mk (Ioi b) (L ∘ Subtype.val))
  have hW (z : V) : ordinalTrace L W z = C z := by
    change ordinalTrace L (check (.mk (Ioi b) (L ∘ Subtype.val))) z = _
    rw [read_old_ordinal_range (fun w : Ioi b => w.val)]
    have hr : z ∈ range (fun w : Ioi b => w.val) ↔ b < z := by
      constructor
      · rintro ⟨v,rfl⟩
        exact v.property
      · exact fun h => ⟨⟨z,h⟩,rfl⟩
    simp only [C,hr]
  have hCW : clubValue C = ⊤ := by
    apply top_unique
    apply le_inf
    · apply le_iInf
      intro a
      obtain ⟨w,hw⟩ := exists_gt (max a b)
      apply le_iSup_of_le (⟨w,(le_max_left a b).trans_lt hw⟩ : Ioi a)
      exact top_le_iff.2 (ite_eq_left ((le_max_right a b).trans_lt hw))
    · apply le_iInf
      intro z
      rw [top_le_iff,himp_eq_top_iff]
      by_cases hz : b < z.val
      · exact le_top.trans_eq (ite_eq_left hz).symm
      · have hz' : z.val ≤ b := le_of_not_gt hz
        obtain ⟨a,ha⟩ := not_isMin_iff.1 z.property.1
        refine (iInf_le _ (⟨a,ha⟩ : Iio z.val)).trans ?_
        simp only [C,ite_eq_right hz]
        apply iSup_le
        intro x
        exact (ite_eq_right (not_lt_of_ge (x.property.2.le.trans hz'))).le
  have h := iInf_le (fun Y : N => clubValue (ordinalTrace L Y) ⇨ namedOverlap S (ordinalTrace L Y)) W
  rw [show ordinalTrace L W = C from funext hW,hCW,top_himp] at h
  refine h.trans (iSup_le fun z => ?_)
  by_cases hz : b < z
  · exact le_iSup_of_le (⟨z,hz⟩ : Ioi b) inf_le_left
  · simp only [C,ite_eq_right hz,inf_bot_eq]
    exact bot_le

noncomputable def assignedGraphSupport (A : V → G → B) (i v : V) : B :=
  ⨆ g : {g : G // v ∈ g.vertices}, A i g.val

theorem graph_support_read_actual (A : V → G → B)
    (hUnique : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h))
    (i v : V) (g : G) :
    A i g ≤ (by classical exact if v ∈ g.vertices then assignedGraphSupport A i v
      else (assignedGraphSupport A i v)ᶜ) := by
  classical
  by_cases hv : v ∈ g.vertices
  · rw [ite_eq_left hv]
    exact le_iSup_of_le (⟨g,hv⟩ : {g : G // v ∈ g.vertices}) le_rfl
  · rw [ite_eq_right hv]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    rw [assignedGraphSupport,inf_iSup_eq]
    apply iSup_le
    intro h
    exact disjoint_iff_inf_le.1 (hUnique i g h.val (fun e => hv (e ▸ h.property)))

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "G" => FirstGraph V ν

theorem assigned_graphs_capture (A : V → G → B)
    (hTot : ∀ i, (⨆ g, A i g) = ⊤)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h)) :
    CapturableSupports (assignedGraphSupport A) := by
  classical
  intro i p
  have hp : condition p ≤ ⨆ g, A i g := (hTot i).symm ▸ le_top
  obtain ⟨q,hq,g,hg⟩ := condition_choose hp
  exact ⟨q,hq,g.vertices,g.small,fun z => hg.trans (graph_support_read_actual A hUni i z g)⟩

/-- Shelah stage zero internally in the preparation: an arbitrary
genuine named family of length checked τ cannot be an antichain.
The names are read only on individual strengthening branches. -/
theorem coherent_actual_firstGraph_chain_condition (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (A : V → G → B) (hTot : ∀ i, (⨆ g, A i g) = ⊤)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h))
    (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ x y : V, x < y ∧ ∃ g h : G,
      SparseNames.Compatible g h ∧ condition q ≤ A x g ⊓ A y h := by
  classical
  obtain ⟨q,hq,U,hU,H,hH,hMeet⟩ := coherent_actual_named_support_delta hν hων hGCH
    _ (assigned_graphs_capture A hTot hUni) a base p
  let C (i : V) (k : U → U → ULift.{u} Bool) := ⨆ g : {g : G // firstGraphRootColour U g = k}, A i g.val
  have hC (i : V) : (⨆ k, C i k) = ⊤ := by
    rw [← hTot i]
    apply le_antisymm
    · exact iSup_le fun k => iSup_le fun g => le_iSup_of_le g.val le_rfl
    · apply iSup_le
      intro g
      exact le_iSup_of_le (firstGraphRootColour U g)
        (le_iSup_of_le (⟨g,rfl⟩ : {h : G // firstGraphRootColour U h = firstGraphRootColour U g}) le_rfl)
  have hSz := firstGraphRootColours_small hν (DeltaCount.regular_small_power_of_local_gch hν hGCH).le U hU
  obtain ⟨r,hr,k,hk⟩ := coherent_actual_stationary_colour hν hων hGCH hSz H C q hH
    (fun i => le_top.trans_eq (hC i).symm)
  let S (i : V) : B := H i ⊓ C i k
  obtain ⟨s,hs,x,hx⟩ := condition_choose (hk.trans (trueStationary_unbounded_actual hν S base))
  obtain ⟨t,ht,y,hy⟩ := condition_choose
    (((condition_mono hs).trans hk).trans (trueStationary_unbounded_actual hν S x.val))
  have htH : condition t ≤ H x.val ⊓ H y.val :=
    le_inf (((condition_mono ht).trans hx).trans inf_le_left) (hy.trans inf_le_left)
  obtain ⟨v,hv,g,hg⟩ := condition_choose (show condition t ≤ C x.val k from
    ((condition_mono ht).trans hx).trans inf_le_right)
  obtain ⟨w,hw,h,hh⟩ := condition_choose (show condition v ≤ C y.val k from
    ((condition_mono hv).trans hy).trans inf_le_right)
  have hwq : w ≤ q := hw.trans (hv.trans (ht.trans (hs.trans hr)))
  have hwt : w ≤ t := hw.trans hv
  have wX : condition w ≤ A x.val g.val := (condition_mono hw).trans hg
  have wY : condition w ≤ A y.val h.val := hh
  have hInter : g.val.vertices ∩ h.val.vertices = U := by
    ext z
    have hp := (le_inf (condition_mono hwq) ((condition_mono hwt).trans htH)).trans
      (hMeet x.val y.val y.property z)
    have hX := wX.trans (graph_support_read_actual A hUni x.val z g.val)
    have hY := wY.trans (graph_support_read_actual A hUni y.val z h.val)
    have bad {d : B} (hd : condition w ≤ d) (hn : condition w ≤ dᶜ) : False :=
      roSet_bot w ((condition_le_iff _ _).1 ((le_inf hd hn).trans (inf_compl_eq_bot).le))
    change (z ∈ g.val.vertices ∧ z ∈ h.val.vertices) ↔ z ∈ U
    constructor
    · rintro ⟨h1,h2⟩
      by_contra h0
      rw [ite_eq_right h0] at hp
      rw [ite_eq_left h1] at hX
      rw [ite_eq_left h2] at hY
      exact bad (le_inf hX hY) hp
    · intro h0
      rw [ite_eq_left h0] at hp
      constructor
      · by_contra h1
        rw [ite_eq_right h1] at hX
        exact bad (hp.trans inf_le_left) hX
      · by_contra h2
        rw [ite_eq_right h2] at hY
        exact bad (hp.trans inf_le_right) hY
  exact ⟨w,hwq.trans hq,x.val,y.val,y.property,g.val,h.val,
    firstGraphRootColour_compatible hν hInter (g.property.trans h.property.symm),le_inf wX wY⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν

noncomputable def graphFamilyAt (ℓ : G → PSet.{u}) (f : V → N) (i : V) (g : G) : B :=
  beq (f i) (check (ℓ g))

theorem checked_graph_total (ℓ : G → PSet.{u}) (n : N) :
    mem n (check (.mk G ℓ)) = ⨆ g : G, beq n (check (ℓ g)) := by
  change (⨆ g : G, (⊤ : B) ⊓ beq n (check (ℓ g))) = _
  simp only [top_inf_eq]

theorem graphFamilyAt_disjoint (ℓ : G → PSet.{u})
    (hℓ : ∀ g h, PSet.Equiv (ℓ g) (ℓ h) → g = h) (f : V → N)
    (i : V) (g h : G) (hne : g ≠ h) : Disjoint (graphFamilyAt ℓ f i g) (graphFamilyAt ℓ f i h) := by
  classical
  apply disjoint_iff_inf_le.2
  unfold graphFamilyAt
  rw [beq_symm (f i) (check (ℓ g))]
  refine (beq_trans _ _ _).trans ?_
  rw [check_beq,ite_eq_right (fun hE => hne (hℓ g h hE))]

def emptyFirstGraph (hν : ν.IsRegular) : G where
  vertices := ∅
  small := by
    have h : #(∅ : Set V) = 0 := Cardinal.mk_eq_zero_iff.2 ⟨fun x => x.property⟩
    rw [h]
    exact aleph0_pos.trans_le hν.aleph0_le
  edge _ _ := False
  supported h := h.elim
  symmetric h := h
  reflexive h := h.elim

theorem local_assignment_one_default (A : V → G → B) (c : B) (g₀ : G)
    (hTot : ∀ i, c ≤ ⨆ g, A i g)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h)) :
    ∃ A' : V → G → B, (∀ i, (⨆ g, A' i g) = ⊤) ∧
      (∀ i g h, g ≠ h → Disjoint (A' i g) (A' i h)) ∧
      ∀ i g, c ⊓ A' i g ≤ A i g := by
  classical
  let A' (i : V) (g : G) := (c ⊓ A i g) ⊔ (if g = g₀ then cᶜ else ⊥)
  refine ⟨A',?_,?_,?_⟩
  · intro i
    apply top_unique
    have hP : c ≤ ⨆ g, A' i g := by
      have hh : c ≤ ⨆ g, c ⊓ A i g := by
        rw [← inf_iSup_eq]
        exact le_inf le_rfl (hTot i)
      exact hh.trans (iSup_le fun g => le_iSup_of_le g le_sup_left)
    have hN : cᶜ ≤ ⨆ g, A' i g := by
      apply le_iSup_of_le g₀
      unfold A'
      rw [ite_eq_left rfl]
      exact le_sup_right
    exact sup_compl_eq_top.symm.trans_le (sup_le hP hN)
  · intro i g h hne
    unfold A'
    rw [disjoint_sup_left,disjoint_sup_right,disjoint_sup_right]
    refine ⟨⟨(hUni i g h hne).mono inf_le_right inf_le_right,?_⟩,?_⟩
    · by_cases eqh : h = g₀
      · rw [ite_eq_left eqh]
        exact disjoint_compl_right.mono_left inf_le_left
      · rw [ite_eq_right eqh]
        exact disjoint_bot_right
    · by_cases eqg : g = g₀
      · rw [ite_eq_left eqg,ite_eq_right (fun eqh => hne (eqg.trans eqh.symm))]
        exact ⟨disjoint_compl_left.mono_right inf_le_left,disjoint_bot_right⟩
      · rw [ite_eq_right eqg]
        exact ⟨disjoint_bot_left,disjoint_bot_left⟩
  · intro i g
    unfold A'
    rw [inf_sup_left,inf_left_idem]
    apply sup_le inf_le_right
    by_cases eqg : g = g₀
    · rw [ite_eq_left eqg,inf_compl_eq_bot]
      exact bot_le
    · rw [ite_eq_right eqg,inf_bot_eq]
      exact bot_le

/-- Actual named stage-zero chain condition with literal W-names
in any condition context. Its order is the original ground small
induced-graph order, not a Boolean quotient or formal tag order. -/
theorem coherent_actual_firstGraph_names_no_antichain (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (ℓ : G → PSet.{u}) (hℓ : ∀ g h, PSet.Equiv (ℓ g) (ℓ h) → g = h)
    (F : V → N) (p : Q) (a : Rows) (base : V)
    (hF : ∀ i, condition p ≤ mem (F i) (check (.mk G ℓ))) :
    ∃ q ≤ p, ∃ x y : V, x < y ∧ ∃ g h : G,
      SparseNames.Compatible g h ∧
      condition q ≤ beq (F x) (check (ℓ g)) ⊓ beq (F y) (check (ℓ h)) := by
  have hTot (i : V) : condition p ≤ ⨆ g, graphFamilyAt ℓ F i g := by
    unfold graphFamilyAt
    rw [← checked_graph_total ℓ (F i)]
    exact hF i
  obtain ⟨A,hAT,hAU,hOn⟩ := local_assignment_one_default (graphFamilyAt ℓ F) (condition p)
    (emptyFirstGraph hν) hTot (graphFamilyAt_disjoint ℓ hℓ F)
  obtain ⟨q,hq,x,y,hxy,g,h,hcomp,hNames⟩ :=
    coherent_actual_firstGraph_chain_condition hν hων hGCH A hAT hAU a base p
  exact ⟨q,hq,x,y,hxy,g,h,hcomp,le_inf
    ((le_inf (condition_mono hq) (hNames.trans inf_le_left)).trans (hOn x g))
    ((le_inf (condition_mono hq) (hNames.trans inf_le_right)).trans (hOn y h))⟩

end LockedRows




namespace EastonGround
open Set Cardinal Ordinal Order
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- True first-stage gate for one SECOND-stage condition and an
arbitrary condition test in the product. -/
def productGateLower (D : PosetRO (P × Q)) (q : Q) : LowerSet P :=
  ⟨{p | (p,q) ∈ roSet D},fun p r h he =>
    (D : LowerSet (P × Q)).lower (show (r,q) ≤ (p,q) from ⟨h,le_rfl⟩) he⟩

def productGate (D : PosetRO (P × Q)) (q : Q) : PosetRO P :=
  Heyting.Regular.toRegular (productGateLower D q)

theorem productGate_exact (D : PosetRO (P × Q)) (q : Q) (p : P) :
    condition p ≤ productGate D q ↔
      ∀ r ≤ p, ∃ s ≤ r, (s,q) ∈ roSet D := by
  rw [condition_le_iff]
  apply (lower_mem_double (productGateLower D q) p).trans
  rfl

theorem productGate_pos (D : PosetRO (P × Q)) {p : P} {q : Q} (hp : (p,q) ∈ roSet D) :
    condition p ≤ productGate D q :=
  (productGate_exact D q p).2 (fun r hr => ⟨r,le_rfl,(D : LowerSet (P × Q)).lower (show (r,q) ≤ (p,q) from ⟨hr,le_rfl⟩) hp⟩)

theorem productGates_compat_disjoint {D E : PosetRO (P × Q)} (he : Disjoint D E)
    {g h : Q} (hc : SparseNames.Compatible g h) :
    Disjoint (productGate D g) (productGate E h) := by
  obtain ⟨k,hkg,hkh⟩ := hc
  apply disjoint_iff_inf_le.2
  intro p hp
  have hh := (roSet_inf _ _ _).1 hp
  obtain ⟨r,hr,rD⟩ := (productGate_exact D g p).1 ((condition_le_iff _ _).2 hh.1) p le_rfl
  obtain ⟨s,hs,sE⟩ := (productGate_exact E h p).1 ((condition_le_iff _ _).2 hh.2) r hr
  have hD := (D : LowerSet (P × Q)).lower (show (s,k) ≤ (r,g) from ⟨hs,hkg⟩) rD
  have hE := (E : LowerSet (P × Q)).lower (show (s,k) ≤ (s,h) from ⟨le_rfl,hkh⟩) sE
  exact (roSet_bot (s,k) ((disjoint_iff_inf_le.1 he) ((roSet_inf _ _ _).2 ⟨hD,hE⟩))).elim

/-- The part of an actual name that some legitimate second condition
can still decide, interpreted at the first stage. -/
def productPossibility (D : PosetRO (P × Q)) : PosetRO P := ⨆ g : Q, productGate D g

theorem productPossibility_pos (D : PosetRO (P × Q)) {p : P} {g : Q}
    (h : (p,g) ∈ roSet D) : condition p ≤ productPossibility D :=
  (productGate_pos D h).trans (le_iSup _ g)

end EastonGround

namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P

def earlierNamedBad (i : V) (f : ∀ j : V, j < i → V → B) (x : V) : B :=
  ⨆ j : Iio i, ⨆ y : Ici x, f j.val j.property y.val

noncomputable def namedIncreasingRead (T : V → B) : V → V → B :=
  wellFounded_lt.fix (fun i f x => leastRead (fun z => T z ⊓ (earlierNamedBad i f z)ᶜ) x)

theorem namedIncreasingRead_step (T : V → B) (i x : V) :
    namedIncreasingRead T i x =
      leastRead (fun z => T z ⊓ (earlierNamedBad i (fun j _ => namedIncreasingRead T j) z)ᶜ) x := by
  unfold namedIncreasingRead
  exact congrFun (WellFounded.fix_eq _ _ _) x

theorem namedIncreasingRead_le (T : V → B) (i x : V) : namedIncreasingRead T i x ≤ T x :=
  (namedIncreasingRead_step T i x).le.trans (inf_le_left.trans inf_le_left)

theorem namedIncreasingRead_unique (T : V → B) (i x y : V) (h : x ≠ y) :
    Disjoint (namedIncreasingRead T i x) (namedIncreasingRead T i y) := by
  rw [namedIncreasingRead_step T i x,namedIncreasingRead_step T i y]
  exact leastRead_disjoint _ h

theorem namedIncreasingRead_increasing (T : V → B) {i j x y : V} (hij : i < j) (hyx : y ≤ x) :
    Disjoint (namedIncreasingRead T i x) (namedIncreasingRead T j y) := by
  rw [namedIncreasingRead_step T j y]
  let C := earlierNamedBad j (fun i _ => namedIncreasingRead T i) y
  have h1 : namedIncreasingRead T i x ≤ C :=
    le_iSup_of_le (⟨i,hij⟩ : Iio j) (le_iSup_of_le (⟨x,hyx⟩ : Ici y) le_rfl)
  exact disjoint_compl_right.mono h1 (inf_le_left.trans inf_le_right)

omit [WellFoundedLT V] in
theorem condition_avoids_above_read {c : B} {F : V → B} (b x : V) (hbx : b < x)
    (hUnique : ∀ x y, x ≠ y → Disjoint (F x) (F y))
    (hc : c ≤ ⨆ y : Iic b, F y.val) : c ≤ (F x)ᶜ := by
  apply hc.trans
  apply iSup_le
  intro y
  exact le_compl_iff_disjoint_right.2 (hUnique y.val x (fun h => hbx.not_ge (h ▸ y.property)))

/-- Turn one actual internally unbounded named subset of the protected
regular cut into an honest increasing named sequence of its points,
without an external generic or an assumed no-collapse principle.
At every proper step there are only ≤ν earlier members. -/
theorem namedIncreasingRead_total {ν : Cardinal.{u}} (hP : Protects P V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν) (T : V → B) (p : P) (base : V)
    (hunb : ∀ b : V, condition p ≤ ⨆ x : Ioi b, T x.val) :
    ∀ i, condition p ≤ ⨆ x, namedIncreasingRead T i x := by
  classical
  intro i
  refine wellFounded_lt.induction (C := fun i => condition p ≤ ⨆ x, namedIncreasingRead T i x) i ?_
  intro i ih
  let f (j : Iio i) (x : V) := namedIncreasingRead T j.val x
  let Bad (z : V) := earlierNamedBad i (fun j _ => namedIncreasingRead T j) z
  have he : (⨆ x, namedIncreasingRead T i x) = ⨆ x, T x ⊓ (Bad x)ᶜ := by
    simp only [namedIncreasingRead_step,Bad]
    exact leastRead_cover _
  rw [he,condition_le_iff,roSet_iSup]
  intro s hs
  let A (j : Iio i) (x : V) := f j x ⊔ (if x = base then (condition p)ᶜ else ⊥)
  have hA (j : Iio i) : (⨆ x, A j x) = ⊤ := by
    apply top_unique
    rw [← (sup_compl_eq_top (x := condition p))]
    apply sup_le
    · exact (ih j.val j.property).trans (iSup_le fun x => le_iSup_of_le x le_sup_left)
    · exact le_iSup_of_le base (by simp only [A]; exact le_sup_right)
  obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hP (hSize i) A s hA
  have hqp : condition q ≤ condition p := condition_mono (hq.trans hs)
  have hOld (j : Iio i) : condition q ≤ ⨆ y : Iic b, f j y.val := by
    rw [← inf_eq_left.2 (hb j),inf_iSup_eq]
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    change condition q ⊓ (f j y.val ⊔ (if y.val = base then (condition p)ᶜ else ⊥)) ≤ _
    rw [inf_sup_left]
    apply sup_le inf_le_right
    by_cases h : y.val = base
    · rw [ite_eq_left h]
      exact ((inf_le_inf_right _ hqp).trans_eq inf_compl_eq_bot).trans bot_le
    · rw [ite_eq_right h,inf_bot_eq]
      exact bot_le
  obtain ⟨q',hq',x,hx⟩ := condition_choose (hqp.trans (hunb b))
  refine ⟨q',hq'.trans hq,x.val,(condition_le_iff _ _).1 (le_inf hx ?_)⟩
  apply le_compl_iff_disjoint_right.2
  apply disjoint_iff_inf_le.2
  unfold Bad earlierNamedBad
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  rw [inf_iSup_eq]
  apply iSup_le
  intro y
  have hbY : b < y.val := x.property.trans_le y.property
  have hr := condition_avoids_above_read b y.val hbY (namedIncreasingRead_unique T j.val) (hOld j)
  exact disjoint_iff_inf_le.1 (le_compl_iff_disjoint_right.1 ((condition_mono hq').trans hr))

end EastonGround


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V Q : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [Preorder Q]
local notation "B" => PosetRO P
local notation "B₂" => PosetRO (P × Q)

/-- The second actual order's no-τ-antichain assertion in the first
name universe, expressed directly on all genuine assignments. -/
def NamedComparablePair (P V Q : Type u) [Preorder P] [LinearOrder V] [Preorder Q] : Prop :=
  ∀ (A : V → Q → PosetRO P) (p : P),
    (∀ i, condition p ≤ ⨆ g, A i g) →
    (∀ i g h, g ≠ h → Disjoint (A i g) (A i h)) →
    ∃ r ≤ p, ∃ i j : V, i < j ∧ ∃ g h : Q,
      SparseNames.Compatible g h ∧ condition r ≤ A i g ⊓ A j h

set_option maxHeartbeats 1200000 in
theorem named_chain_bounds_product_possibility {ν : Cardinal.{u}}
    (hP : Protects P V ν) (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : NamedComparablePair P V Q) (F : V → B₂)
    (hDis : ∀ x y, x ≠ y → Disjoint (F x) (F y)) (p₀ : P) (base : V) :
    ∃ p ≤ p₀, ∃ b : V, ∀ z > b, condition p ≤ (productPossibility (F z))ᶜ := by
  classical
  let T (x : V) := productPossibility (F x)
  by_contra! hn
  have hUnb (b : V) : condition p₀ ≤ ⨆ x : Ioi b, T x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    have hNo : ¬ condition r ≤ (⨆ x : Ioi b, T x.val)ᶜ := by
      intro h
      obtain ⟨z,hz,hnz⟩ := hn r hr b
      exact hnz (h.trans (compl_le_compl (le_iSup_of_le (⟨z,hz⟩ : Ioi b) le_rfl)))
    rw [condition_le_iff] at hNo
    let U : PosetRO P := ⨆ x : Ioi b, T x.val
    change r ∉ ((U : LowerSet P)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (U : LowerSet P) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hsT⟩ := hNeg
    have hRead : condition s ≤ U := (condition_le_iff s U).2 hsT
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let D (i x : V) := namedIncreasingRead T i x
  have hD (i : V) : condition p₀ ≤ ⨆ x, D i x := namedIncreasingRead_total hP hSize T p₀ base hUnb i
  let K := (#(V × Q)).ord.ToType
  let e : K ≃ V × Q := Classical.choice (Cardinal.eq.1 (mk_ord_toType _))
  let Pair (i : V) (k : K) := D i (e k).1 ⊓ productGate (F (e k).1) (e k).2
  let Selected (i : V) (k : K) := leastRead (Pair i) k
  let A (i : V) (q : Q) := ⨆ k : {k : K // (e k).2 = q}, Selected i k.val
  have hPair (i : V) : condition p₀ ≤ ⨆ k, Pair i k := by
    apply (hD i).trans
    apply iSup_le
    intro x
    have h := namedIncreasingRead_le T i x
    change D i x ≤ ⨆ g : Q, productGate (F x) g at h
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    exact le_iSup_of_le (e.symm (x,g)) (by simp only [Pair,Equiv.apply_symm_apply,le_refl])
  have hTot (i : V) : condition p₀ ≤ ⨆ g, A i g := by
    apply (hPair i).trans
    rw [← leastRead_cover]
    apply iSup_le
    intro k
    exact le_iSup_of_le (e k).2 (le_iSup_of_le (⟨k,rfl⟩ : {l : K // (e l).2 = (e k).2}) le_rfl)
  have hUni (i : V) (g h : Q) (hne : g ≠ h) : Disjoint (A i g) (A i h) := by
    apply disjoint_iff_inf_le.2
    change (⨆ k : {k : K // (e k).2 = g}, Selected i k.val) ⊓
      (⨆ k : {k : K // (e k).2 = h}, Selected i k.val) ≤ ⊥
    rw [iSup_inf_eq]
    apply iSup_le
    intro k
    rw [inf_iSup_eq]
    apply iSup_le
    intro l
    exact disjoint_iff_inf_le.1 (leastRead_disjoint (Pair i) (fun eq =>
      hne (k.property.symm.trans ((congrArg (fun r : K => (e r).2) eq).trans l.property))))
  obtain ⟨r,hr,i,j,hij,g,h,hComp,hRead⟩ := hCC A p₀ hTot hUni
  obtain ⟨s,hs,k,hk⟩ := condition_choose (show condition r ≤ A i g from hRead.trans inf_le_left)
  obtain ⟨t,ht,l,hl⟩ := condition_choose (show condition s ≤ A j h from
    (condition_mono hs).trans (hRead.trans inf_le_right))
  have h1 : condition t ≤ Pair i k.val := ((condition_mono ht).trans hk).trans inf_le_left
  have h2 : condition t ≤ Pair j l.val := hl.trans inf_le_left
  let x := (e k.val).1
  let y := (e l.val).1
  have hlt : x < y := by
    apply lt_of_not_ge
    intro hn
    have hd := namedIncreasingRead_increasing T hij hn
    exact roSet_bot t ((condition_le_iff _ _).1 ((le_inf (h1.trans inf_le_left)
      (h2.trans inf_le_left)).trans (disjoint_iff_inf_le.1 hd)))
  have hK : SparseNames.Compatible (e k.val).2 (e l.val).2 :=
    k.property.symm ▸ l.property.symm ▸ hComp
  have hd := productGates_compat_disjoint (hDis x y hlt.ne) hK
  exact roSet_bot t ((condition_le_iff _ _).1 ((le_inf (h1.trans inf_le_right)
    (h2.trans inf_le_right)).trans (disjoint_iff_inf_le.1 hd)))

end EastonGround


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V Q : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [Preorder Q]
local notation "B" => PosetRO P
local notation "B₂" => PosetRO (P × Q)

/-- Full ν→τ preservation for the actual product when the earlier
protected cut has the named chain condition for its actual next
order. One product name may depend arbitrarily on both coordinates. -/
theorem product_protects_named_chain {ν : Cardinal.{u}}
    (hP : Protects P V ν) (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : NamedComparablePair P V Q) (base : V) : Protects (P × Q) V ν := by
  intro J hJ F _ hDis
  let E (j : J) (b : V) : B := (⨆ x : Ioi b, productPossibility (F j x.val))ᶜ
  have hE (j : J) : (⨆ b, E j b) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,b,hb⟩ := named_chain_bounds_product_possibility hP hSize hCC (F j) (hDis j) r base
    refine ⟨s,hs,b,(condition_le_iff _ _).1 ?_⟩
    unfold E
    rw [compl_iSup]
    exact le_iInf fun x => hb x.val x.property
  have hMono (j : J) : Monotone (E j) := by
    intro b c hbc
    apply compl_le_compl
    apply iSup_le
    intro x
    exact le_iSup_of_le (⟨x.val,hbc.trans_lt x.property⟩ : Ioi b) le_rfl
  apply bot_unique
  intro w hw
  obtain ⟨r,hr,b,hb⟩ := joint_witness_bound hP hJ E w.1 hE
  have hBound (j : J) : condition r ≤ E j b :=
    (hb j).trans (iSup_le fun z => hMono j z.property)
  have hStrong : (r,w.2) ≤ w := ⟨hr,le_rfl⟩
  have hw' := ((CofEvent F : B₂) : LowerSet (P × Q)).lower hStrong hw
  have hPos : condition (r,w.2) ≤ ⨆ j : J, ⨆ x : Ioi b, F j x.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 hw' b)
  obtain ⟨s,hs,j,hj⟩ := condition_choose hPos
  obtain ⟨t,ht,x,hx⟩ := condition_choose hj
  have hTrue := productPossibility_pos (F j x.val) ((condition_le_iff _ _).1 hx)
  have hn : condition t.1 ≤ (productPossibility (F j x.val))ᶜ :=
    ((condition_mono (ht.1.trans hs.1)).trans (hBound j)).trans
      (compl_le_compl (le_iSup_of_le x le_rfl))
  exact (roSet_bot t.1 ((condition_le_iff _ _).1
    ((le_inf hTrue hn).trans (inf_compl_eq_bot).le))).elim

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "G" => FirstGraph V ν

theorem coherent_firstGraph_named_compare (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (a : Rows) (base : V) : NamedComparablePair Q V G := by
  intro A p hT hU
  obtain ⟨A',hT',hU',hOn⟩ := local_assignment_one_default A (condition p) (emptyFirstGraph hν) hT hU
  obtain ⟨r,hr,i,j,hij,g,h,hC,hA⟩ :=
    coherent_actual_firstGraph_chain_condition hν hων hGCH A' hT' hU' a base p
  exact ⟨r,hr,i,j,hij,g,h,hC,le_inf
    ((le_inf (condition_mono hr) (hA.trans inf_le_left)).trans (hOn i g))
    ((le_inf (condition_mono hr) (hA.trans inf_le_right)).trans (hOn j h))⟩

/-- Exact ordinary ν→ν⁺ protection for the genuine positive
preparation × first graph prefix at Shelah stage zero. -/
theorem coherent_firstGraph_protects_middle (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (a : Rows) (base : V) : Protects (Q × G) V ν :=
  product_protects_named_chain (coherent_preparation_middle_protection_gch hν hGCH)
    (fun i => lt_succ_iff.1 (DeltaCount.stage_initial_small i))
    (coherent_firstGraph_named_compare hν hων hGCH a base) base

end LockedRows



namespace LockedRows
open Set Cardinal Ordinal Order EastonGround ShelahActual
variable {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "G" => FirstGraph V ν

def firstGraphPositiveBank (g : G) : Set (V × V) :=
  {p | g.edge p.1 p.2}

theorem firstGraphPositiveBank_injective :
    Function.Injective (firstGraphPositiveBank (ν := ν)) := by
  intro g h eq
  have edge : g.edge = h.edge := by
    funext x y
    apply propext
    exact Iff.of_eq (congrArg (fun u : Set (V × V) => (x,y) ∈ u) eq)
  have vert : g.vertices = h.vertices := by
    ext x
    constructor
    · intro hx
      exact (h.supported (edge ▸ g.reflexive hx)).1
    · intro hx
      exact (g.supported (edge.symm ▸ h.reflexive hx)).1
  cases g
  cases h
  cases edge
  cases vert
  rfl

theorem firstGraphPositiveBank_size (hν : ν.IsRegular) (g : G) :
    #(firstGraphPositiveBank g) < ν := by
  let f (p : firstGraphPositiveBank g) : g.vertices × g.vertices :=
    (⟨p.val.1,(g.supported p.property).1⟩,⟨p.val.2,(g.supported p.property).2⟩)
  have hf : Function.Injective f := fun x y h => Subtype.ext (Prod.ext
    (congrArg (fun p : g.vertices × g.vertices => p.1.val) h)
    (congrArg (fun p : g.vertices × g.vertices => p.2.val) h))
  refine (mk_le_of_injective hf).trans_lt ?_
  simp only [mk_prod,Cardinal.lift_id]
  exact mul_lt_of_lt hν.aleph0_le g.small g.small

theorem firstGraph_card_le (hν : ν.IsRegular) (hAt : (2 : Cardinal) ^ ν = succ ν) :
    #G ≤ succ ν := by
  let f (g : G) : {s : Set (V × V) // #s ≤ ν} :=
    ⟨firstGraphPositiveBank g,(firstGraphPositiveBank_size hν g).le⟩
  have hf : Function.Injective f := fun g h he =>
    firstGraphPositiveBank_injective (congrArg Subtype.val he)
  refine (mk_le_of_injective hf).trans ((mk_bounded_set_le (V × V) ν).trans ?_)
  have hV : #V = succ ν := mk_ord_toType _
  have hτ := hν.aleph0_le.trans (le_succ ν)
  simp only [mk_prod,Cardinal.lift_id,hV]
  rw [mul_eq_max hτ hτ,max_self,max_eq_left hτ,← hAt,← power_mul,
    mul_eq_max hν.aleph0_le hν.aleph0_le,max_self]

end LockedRows


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V U : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [Preorder U]
local notation "B" => PosetRO P

set_option maxHeartbeats 1200000 in
/-- In an actual narrow protected cut, the genuinely named chain
condition bounds every named antichain's labels, provided the whole
actual raw alphabet injects into the checked cut. -/
theorem named_antichain_bounded_by_alphabet {ν : Cardinal.{u}} (hP : Protects P V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν) (hCC : NamedComparablePair P V U) (ord : U → V)
    (hi : Function.Injective ord) (M : U → B) (p₀ : P) (base : V)
    (hA : ∀ g h : U, g ≠ h → SparseNames.Compatible g h →
      condition p₀ ⊓ (M g ⊓ M h) ≤ ⊥) :
    ∃ q ≤ p₀, ∃ b : V, ∀ g, b < ord g → condition q ≤ (M g)ᶜ := by
  classical
  let T (z : V) : B := ⨆ g : {g : U // ord g = z}, M g.val
  by_contra! hn
  have hUnb (b : V) : condition p₀ ≤ ⨆ x : Ioi b, T x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    let X : B := ⨆ x : Ioi b, T x.val
    have hNo : ¬ condition r ≤ Xᶜ := by
      intro hc
      obtain ⟨g,hg,hnG⟩ := hn r hr b
      have h : M g ≤ X := le_iSup_of_le (⟨ord g,hg⟩ : Ioi b)
        (le_iSup_of_le (⟨g,rfl⟩ : {g' : U // ord g' = ord g}) le_rfl)
      exact hnG (hc.trans (compl_le_compl h))
    rw [condition_le_iff] at hNo
    change r ∉ ((X : LowerSet P)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (X : LowerSet P) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hX⟩ := hNeg
    have hRead : condition s ≤ X := (condition_le_iff _ _).2 hX
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let R (i x : V) := namedIncreasingRead T i x
  let A (i : V) (g : U) := R i (ord g) ⊓ M g
  have hTot (i : V) : condition p₀ ≤ ⨆ g, A i g := by
    apply (namedIncreasingRead_total hP hSize T p₀ base hUnb i).trans
    apply iSup_le
    intro z
    have h := namedIncreasingRead_le T i z
    change R i z ≤ ⨆ g : {g : U // ord g = z}, M g.val at h
    change R i z ≤ ⨆ g, A i g
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    apply le_iSup_of_le g.val
    change R i z ⊓ M g.val ≤ R i (ord g.val) ⊓ M g.val
    rw [g.property]
  have hUni (i : V) (g h : U) (hne : g ≠ h) : Disjoint (A i g) (A i h) :=
    (namedIncreasingRead_unique T i (ord g) (ord h) (fun he => hne (hi he))).mono
      inf_le_left inf_le_left
  obtain ⟨r,hr,i,j,hij,g,h,hComp,hRead⟩ := hCC A p₀ hTot hUni
  have hlt : ord g < ord h := by
    apply lt_of_not_ge
    intro hn'
    have hd := namedIncreasingRead_increasing T hij hn'
    exact roSet_bot r ((condition_le_iff _ _).1 ((hRead.trans (inf_le_inf inf_le_left inf_le_left)).trans
      (disjoint_iff_inf_le.1 hd)))
  have hne : g ≠ h := fun he => hlt.ne (congrArg ord he)
  exact roSet_bot r ((condition_le_iff _ _).1
    ((le_inf (condition_mono hr) (hRead.trans (inf_le_inf inf_le_right inf_le_right))).trans
      (hA g h hne hComp)))

end EastonGround



namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

def WideCapturableSupports (F : V → X → B) : Prop :=
  ∀ i (p : Q), ∃ q ≤ p, ∃ C : Set X, #C < ν ∧
    ∀ x, condition q ≤ (by classical exact if x ∈ C then F i x else (F i x)ᶜ)

def WideShort (X : Type u) (ν : Cardinal.{u}) := {s : Set X // #s < ν}

noncomputable def wideSupportTag (C : WideShort X ν) : C.val ↪ K :=
  Classical.choice ((Cardinal.le_def _ _).1 ((C.property.le).trans_eq (mk_ord_toType ν).symm))

noncomputable def wideSupportCodeValue (F : V → X → B)
    (i : V) (C : WideShort X ν) : B :=
  ⨅ x, (by classical exact if x ∈ C.val then F i x else (F i x)ᶜ)

theorem wideSupportCodeValue_total (F : V → X → B) (hF : WideCapturableSupports F) (i : V) :
    (⨆ C : WideShort X ν, wideSupportCodeValue F i C) = ⊤ := by
  apply eq_top_of_all_roSet
  intro p
  apply (roSet_iSup _ _).2
  intro r hr
  obtain ⟨s,hs,C,hC,hRead⟩ := hF i r
  exact ⟨s,hs,⟨C,hC⟩,(condition_le_iff _ _).1 (le_iInf hRead)⟩

theorem wideSupportCodeValue_disjoint (F : V → X → B) (i : V) {C D : WideShort X ν} (hne : C ≠ D) :
    Disjoint (wideSupportCodeValue F i C) (wideSupportCodeValue F i D) := by
  classical
  have diff : ∃ x, (x ∈ C.val ∧ x ∉ D.val) ∨ (x ∈ D.val ∧ x ∉ C.val) := by
    by_contra! hh
    apply hne
    apply Subtype.ext
    ext x
    exact ⟨(hh x).1,(hh x).2⟩
  obtain ⟨x,hx⟩ := diff
  have a := iInf_le (fun x => if x ∈ C.val then F i x else (F i x)ᶜ) x
  have b := iInf_le (fun x => if x ∈ D.val then F i x else (F i x)ᶜ) x
  rcases hx with ⟨hc,hd⟩|⟨hd,hc⟩
  · rw [ite_eq_left hc] at a
    rw [ite_eq_right hd] at b
    exact disjoint_compl_right.mono a b
  · rw [ite_eq_right hc] at a
    rw [ite_eq_left hd] at b
    exact disjoint_compl_left.mono a b

def WideListed (k : K) (x : X) :=
  {C : WideShort X ν // ∃ hx : x ∈ C.val, wideSupportTag C ⟨x,hx⟩ = k}

noncomputable def wideOccurrence (F : V → X → B) (i : V) (k : K) (x : X) : B :=
  ⨆ C : WideListed k x, wideSupportCodeValue F i C.val

theorem wideOccurrence_unique (F : V → X → B) (i : V) (k : K) {x y : X} (hne : x ≠ y) :
    Disjoint (wideOccurrence F i k x) (wideOccurrence F i k y) := by
  apply disjoint_iff_inf_le.2
  simp only [wideOccurrence,iSup_inf_eq]
  apply iSup_le
  intro C
  rw [inf_iSup_eq]
  apply iSup_le
  intro D
  apply disjoint_iff_inf_le.1 (wideSupportCodeValue_disjoint F i ?_)
  intro h
  obtain ⟨hx,hKx⟩ := C.property
  have hd := Eq.mp (congrArg (fun S : WideShort X ν =>
    ∃ hy : y ∈ S.val, wideSupportTag S ⟨y,hy⟩ = k) h.symm) D.property
  obtain ⟨hy,hKy⟩ := hd
  have he := (wideSupportTag C.val).injective (hKx.trans hKy.symm)
  exact hne (congrArg Subtype.val he)

theorem wideOccurrence_value (F : V → X → B) (hF : WideCapturableSupports F) (i : V) (x : X) :
    (⨆ k : K, wideOccurrence F i k x) = F i x := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro k
    apply iSup_le
    intro C
    obtain ⟨hx,_⟩ := C.property
    have ha := iInf_le (fun t => if t ∈ C.val.val then F i t else (F i t)ᶜ) x
    rwa [ite_eq_left hx] at ha
  · rw [← inf_top_eq (F i x),← wideSupportCodeValue_total F hF i,inf_iSup_eq]
    apply iSup_le
    intro C
    by_cases hx : x ∈ C.val
    · let k := wideSupportTag C ⟨x,hx⟩
      exact inf_le_right.trans (le_iSup_of_le k (le_iSup_of_le (⟨C,⟨hx,rfl⟩⟩ : WideListed k x) le_rfl))
    · have ha := iInf_le (fun t => if t ∈ C.val then F i t else (F i t)ᶜ) x
      rw [ite_eq_right hx] at ha
      exact ((inf_le_inf_left _ ha).trans_eq inf_compl_eq_bot).trans bot_le

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

noncomputable def wideSlotOrder (hν : ν.IsRegular) : V ≃ V × K := by
  have hV : #V = succ ν := mk_ord_toType _
  have hK : #K = ν := mk_ord_toType _
  have hCard : #V = #(V × K) := by
    simp only [mk_prod,Cardinal.lift_id,hV,hK]
    rw [mul_eq_left (hν.aleph0_le.trans (le_succ ν)) (le_succ ν)
      (ne_of_gt (aleph0_pos.trans_le hν.aleph0_le))]
  exact Classical.choice (Cardinal.eq.1 hCard)

noncomputable def wideFirst (e : V ≃ V × K) (F : V → X → B) (x : X) (v : V) : B :=
  leastRead (fun k => wideOccurrence F (e k).1 (e k).2 x) v

theorem wideFirst_covers (e : V ≃ V × K) (F : V → X → B) (hF : WideCapturableSupports F)
    (i : V) (x : X) : F i x ≤ ⨆ p, wideFirst e F x p := by
  rw [← wideOccurrence_value F hF i x]
  unfold wideFirst
  rw [leastRead_cover]
  apply iSup_le
  intro k
  exact le_iSup_of_le (e.symm (i,k)) (by simp only [Equiv.apply_symm_apply,le_refl])

theorem wideFirst_injective (e : V ≃ V × K) (F : V → X → B) (v : V)
    {x y : X} (hne : x ≠ y) : Disjoint (wideFirst e F x v) (wideFirst e F y v) :=
  (wideOccurrence_unique F (e v).1 (e v).2 hne).mono inf_le_left inf_le_left

noncomputable def wideEncoded (e : V ≃ V × K) (F : V → X → B) (i v : V) : B :=
  ⨆ x, F i x ⊓ wideFirst e F x v

theorem wideEncoded_exact (e : V ≃ V × K) (F : V → X → B) (i v : V) (x : X) :
    wideFirst e F x v ⊓ wideEncoded e F i v = wideFirst e F x v ⊓ F i x := by
  classical
  rw [wideEncoded,inf_iSup_eq]
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases eq : x = y
    · subst y
      exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
        (disjoint_iff_inf_le.1 (wideFirst_injective e F v eq))).trans bot_le
  · exact le_iSup_of_le x (le_inf inf_le_left (le_inf inf_le_right inf_le_left))

theorem wideEncoded_capturable (hν : ν.IsRegular) (e : V ≃ V × K)
    (F : V → X → B) (hF : WideCapturableSupports F) : CapturableSupports (wideEncoded e F) := by
  classical
  intro i p
  obtain ⟨q,hq,C,hC,hDec⟩ := hF i p
  have hEach (x : C) : condition q ≤ ⨆ v, wideFirst e F x.val v := by
    have h := hDec x.val
    rw [ite_eq_left x.property] at h
    exact h.trans (wideFirst_covers e F hF i x.val)
  obtain ⟨r,hr,k,hk⟩ := ro_decide_short ν (coherent_rows_closed_short hν) hC
    (fun x : C => wideFirst e F x.val) q hEach
  refine ⟨r,hr.trans hq,range k,mk_range_le.trans_lt hC,fun v => ?_⟩
  by_cases hv : v ∈ range k
  · rw [ite_eq_left hv]
    obtain ⟨x,rfl⟩ := hv
    have hx := hDec x.val
    rw [ite_eq_left x.property] at hx
    exact (le_inf ((condition_mono hr).trans hx) (hk x)).trans (le_iSup_of_le x.val le_rfl)
  · rw [ite_eq_right hv]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    rw [wideEncoded,inf_iSup_eq]
    apply iSup_le
    intro x
    by_cases hx : x ∈ C
    · let a : C := ⟨x,hx⟩
      have hn : k a ≠ v := fun eq => hv ⟨a,eq⟩
      have hd := leastRead_disjoint (fun z => wideOccurrence F (e z).1 (e z).2 x) hn
      exact (le_inf (inf_le_left.trans (hk a)) (inf_le_right.trans inf_le_right)).trans
        (disjoint_iff_inf_le.1 hd)
    · have h := hDec x
      rw [ite_eq_right hx] at h
      exact (le_inf (inf_le_left.trans ((condition_mono hr).trans h)) (inf_le_right.trans inf_le_left)).trans
        (compl_inf_eq_bot).le

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

set_option maxHeartbeats 1200000 in
/-- Exact named stationary Δ-system for arbitrary ground label spaces:
the full ground alphabet can have cardinality far above checked τ.
The participating union is recoded by actual first occurrences. -/
theorem coherent_actual_wide_support_delta (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (F : V → X → B) (hF : WideCapturableSupports F) (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ U : Set X, #U < ν ∧ ∃ H : V → B,
      condition q ≤ trueStationary H ∧ ∀ i j, i < j → ∀ x,
        condition q ⊓ (H i ⊓ H j) ≤
          (by classical exact if x ∈ U then F i x ⊓ F j x else (F i x ⊓ F j x)ᶜ) := by
  classical
  let e := wideSlotOrder hν
  let E := wideEncoded e F
  let C := wideFirst e F
  obtain ⟨q,hq,U,hU,H,hH,hMeet⟩ := coherent_actual_named_support_delta hν hων hGCH E
    (wideEncoded_capturable hν e F hF) a base p
  have hLive (v : U) : condition q ≤ ⨆ x, C x v.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    have hS : condition r ≤ trueStationary H := (condition_mono hr).trans hH
    obtain ⟨s,hs,i,hi⟩ := condition_choose (hS.trans (trueStationary_unbounded_actual hν H base))
    obtain ⟨t,ht,j,hj⟩ := condition_choose (((condition_mono hs).trans hS).trans
      (trueStationary_unbounded_actual hν H i.val))
    have hT := (le_inf (condition_mono (ht.trans (hs.trans hr)))
      (le_inf ((condition_mono ht).trans hi) hj)).trans (hMeet i.val j.val j.property v.val)
    rw [ite_eq_left v.property] at hT
    have hE : condition t ≤ ⨆ x, C x v.val :=
      (hT.trans inf_le_left).trans (iSup_le fun x => le_iSup_of_le x inf_le_right)
    obtain ⟨u,hu,x,hx⟩ := condition_choose hE
    exact ⟨u,hu.trans (ht.trans hs),x,(condition_le_iff _ _).1 hx⟩
  obtain ⟨r,hr,f,hf⟩ := ro_decide_short ν (coherent_rows_closed_short hν) hU
    (fun v : U => fun x => C x v.val) q hLive
  refine ⟨r,hr.trans hq,range f,mk_range_le.trans_lt hU,H,(condition_mono hr).trans hH,?_⟩
  intro i j hij x
  let d : B := condition r ⊓ (H i ⊓ H j)
  have hD (v : V) : d ≤
      (if v ∈ U then E i v ⊓ E j v else (E i v ⊓ E j v)ᶜ) :=
    (le_inf (inf_le_left.trans (condition_mono hr)) inf_le_right).trans (hMeet i j hij v)
  by_cases hx : x ∈ range f
  · rw [ite_eq_left hx]
    obtain ⟨v,rfl⟩ := hx
    have hC : d ≤ C (f v) v.val := inf_le_left.trans (hf v)
    have hE := hD v.val
    rw [ite_eq_left v.property] at hE
    apply le_inf
    · exact ((le_inf hC (hE.trans inf_le_left)).trans_eq (wideEncoded_exact e F i v.val (f v))).trans inf_le_right
    · exact ((le_inf hC (hE.trans inf_le_right)).trans_eq (wideEncoded_exact e F j v.val (f v))).trans inf_le_right
  · rw [ite_eq_right hx]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    let D : B := d ⊓ (F i x ⊓ F j x)
    have hDcap : D ≤ ⨆ v, C x v :=
      (inf_le_right.trans inf_le_left).trans (wideFirst_covers e F hF i x)
    show D ≤ ⊥
    rw [← inf_eq_left.2 hDcap,inf_iSup_eq]
    apply iSup_le
    intro v
    by_cases hv : v ∈ U
    · let w : U := ⟨v,hv⟩
      have he : f w ≠ x := fun eq => hx ⟨w,eq⟩
      have hDis := wideFirst_injective e F v he
      exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (hf w)))) inf_le_right).trans
        (disjoint_iff_inf_le.1 hDis)
    · have h := hD v
      rw [ite_eq_right hv] at h
      have hI : D ⊓ C x v ≤ E i v := (le_inf
        (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right).trans (le_iSup_of_le x le_rfl)
      have hJ : D ⊓ C x v ≤ E j v := (le_inf
        (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans (le_iSup_of_le x le_rfl)
      exact (le_inf (inf_le_left.trans (inf_le_left.trans h)) (le_inf hI hJ)).trans (compl_inf_eq_bot).le

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows X : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B

noncomputable def wideActualShortName (L : X → PSet.{u}) (A : N) : B :=
  ⨆ i : DeltaCount.Stage ν, ⨆ a : i.toOrd.val.ToType → N,
    (⨅ j, mem (a j) (check (.mk X L))) ⊓ completeRangeValue A a

theorem checkedWideRange_read (L : X → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {I : Type u} (f : I → X) (x : X) :
    mem (check (L x) : N) (check (.mk I (L ∘ f))) =
      (by classical exact if x ∈ range f then ⊤ else ⊥) := by
  classical
  change (⨆ i : I, (⊤ : B) ⊓ beq (check (L x)) (check (L (f i)))) =
    if x ∈ range f then ⊤ else ⊥
  simp only [top_inf_eq,check_beq]
  by_cases h : x ∈ range f
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    apply top_unique
    exact le_iSup_of_le i (by rw [hi,ite_eq_left (PSet.Equiv.refl _)])
  · rw [ite_eq_right h]
    apply bot_unique
    apply iSup_le
    intro i
    rw [ite_eq_right (fun hh => h ⟨i,(hinj _ _ hh).symm⟩)]

theorem wideNameShort_actual_capturable (hν : ν.IsRegular) (L : X → PSet.{u})
    (hinj : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (A : V → N) (hA : ∀ i, wideActualShortName L (A i) = ⊤) :
    WideCapturableSupports (fun i x => mem (check (L x)) (A i)) := by
  classical
  intro i p
  have hp : condition p ≤ wideActualShortName L (A i) := (hA i).symm ▸ le_top
  obtain ⟨q,hq,k,hk⟩ := condition_choose (show condition p ≤
    ⨆ k : DeltaCount.Stage ν, ⨆ e : k.toOrd.val.ToType → N,
      (⨅ j, mem (e j) (check (.mk X L))) ⊓ completeRangeValue (A i) e from hp)
  obtain ⟨r,hr,e,he⟩ := condition_choose hk
  have hI : #(k.toOrd.val.ToType) < ν := (mk_toType _).trans_lt (Cardinal.lt_ord.1 k.toOrd.property)
  obtain ⟨s,hs,g,hg⟩ := prefix_capture_named_small_set (coherent_rows_closed_short hν)
    hI L e (A i) r (fun j => he.trans (inf_le_left.trans (iInf_le _ j)))
    (completeRangeValue_context _ (he.trans inf_le_right))
  refine ⟨s,hs.trans (hr.trans hq),range g,mk_range_le.trans_lt hI,?_⟩
  intro x
  have hh := name_mem_context hg (check (L x))
  rw [checkedWideRange_read L hinj g x] at hh
  by_cases hx : x ∈ range g
  · rw [ite_eq_left hx,inf_top_eq] at hh
    rw [ite_eq_left hx]
    exact hh.symm.trans_le inf_le_right
  · rw [ite_eq_right hx,inf_bot_eq] at hh
    rw [ite_eq_right hx]
    exact le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 hh.le)

theorem coherent_actual_wide_named_delta (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (L : X → PSet.{u}) (hinj : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (A : V → N) (hA : ∀ i, wideActualShortName L (A i) = ⊤)
    (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ U : Set X, #U < ν ∧ ∃ H : V → B,
      condition q ≤ trueStationary H ∧ ∀ i j, i < j → ∀ x,
        condition q ⊓ (H i ⊓ H j) ≤
        (by classical exact if x ∈ U then mem (check (L x)) (A i) ⊓ mem (check (L x)) (A j)
          else (mem (check (L x)) (A i) ⊓ mem (check (L x)) (A j))ᶜ) :=
  coherent_actual_wide_support_delta hν hων hGCH _ (wideNameShort_actual_capturable hν L hinj A hA) a base p

end LockedRows



namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Scanned Sh:175a §1.4(B)(I), printed p.71: the base is
ordinal κ·i, and its lower bound in γ is inclusive. -/
noncomputable def printedBlockBase (i : V) : Ordinal.{u} := ν.ord * i.toOrd.val

theorem printedBlock_top_lt (hν : ℵ₀ ≤ ν) (i : V) :
    printedBlockBase i + ν.ord < (succ ν).ord := by
  have hi : i.toOrd.val.card ≤ ν :=
    lt_succ_iff.1 (Cardinal.lt_ord.1 i.toOrd.property)
  apply Cardinal.lt_ord.2
  unfold printedBlockBase
  rw [Ordinal.card_add,Ordinal.card_mul,Cardinal.card_ord]
  calc
    ν * i.toOrd.val.card + ν ≤ ν * ν + ν := add_le_add (mul_le_mul' (le_refl ν) hi) (le_refl ν)
    _ = ν := by rw [mul_eq_max hν hν,max_self,add_eq_self hν]
    _ < succ ν := lt_succ _

theorem printedBlock_source_le (hν : ℵ₀ ≤ ν) (i : V) :
    i.toOrd.val ≤ printedBlockBase i :=
  Ordinal.le_mul_right _ (Cardinal.ord_pos.2 (aleph0_pos.trans_le hν))

noncomputable def printedBlockGamma (hν : ℵ₀ ≤ ν) (i : V) (k : K) : V :=
  Ordinal.ToType.mk ⟨printedBlockBase i + k.toOrd.val,by
    change printedBlockBase i + k.toOrd.val < (succ ν).ord
    exact ((add_lt_add_iff_left _).2 k.toOrd.property).trans (printedBlock_top_lt hν i)⟩

noncomputable def printedBlockNext (hν : ℵ₀ ≤ ν) (g : V) : V :=
  Ordinal.ToType.mk ⟨g.toOrd.val + 1,by
    change g.toOrd.val + 1 < (succ ν).ord
    rw [← Order.succ_eq_add_one]
    exact (Order.isSuccPrelimit_iff_succ_lt.1 (Cardinal.isSuccLimit_ord (hν.trans (le_succ ν))).isSuccPrelimit)
      g.toOrd.val (Set.mem_Iio.1 g.toOrd.property)⟩

theorem printedBlockGamma_ord (hν : ℵ₀ ≤ ν) (i : V) (k : K) :
    (printedBlockGamma hν i k).toOrd.val = printedBlockBase i + k.toOrd.val := by
  simp only [printedBlockGamma,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem printedBlockNext_ord (hν : ℵ₀ ≤ ν) (g : V) : (printedBlockNext hν g).toOrd.val = g.toOrd.val + 1 := by
  simp only [printedBlockNext,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem printedBlockNext_nonlimit (hν : ℵ₀ ≤ ν) (g : V) : ¬ IsSuccLimit (printedBlockNext hν g) := by
  intro hn
  have hgg : g < printedBlockNext hν g := by
    change g.toOrd.val < (printedBlockNext hν g).toOrd.val
    rw [printedBlockNext_ord,← Order.succ_eq_add_one]
    exact lt_succ _
  obtain ⟨j,hgj,hjs⟩ := (isSuccPrelimit_iff_forall_lt_nonempty_Ioo.1 hn.isSuccPrelimit) g hgg
  change g.toOrd.val < j.toOrd.val at hgj
  change j.toOrd.val < (printedBlockNext hν g).toOrd.val at hjs
  rw [printedBlockNext_ord,← Order.succ_eq_add_one] at hjs
  exact hgj.not_ge (lt_succ_iff.1 hjs)

theorem printedBlockNext_mono (hν : ℵ₀ ≤ ν) : StrictMono (printedBlockNext hν) := by
  intro g h hgh
  change (printedBlockNext hν g).toOrd.val < (printedBlockNext hν h).toOrd.val
  rw [printedBlockNext_ord,printedBlockNext_ord,← Order.succ_eq_add_one,← Order.succ_eq_add_one]
  exact Order.succ_lt_succ hgh

theorem printedBlockGamma_mono (hν : ℵ₀ ≤ ν) (i : V) : StrictMono (printedBlockGamma hν i) := by
  intro a b hab
  change (printedBlockGamma hν i a).toOrd.val < (printedBlockGamma hν i b).toOrd.val
  rw [printedBlockGamma_ord,printedBlockGamma_ord]
  exact (add_lt_add_iff_left _).2 hab

theorem printedBlock_exact_offset (hν : ℵ₀ ≤ ν) (i g : V)
    (h0 : printedBlockBase i ≤ g.toOrd.val) (h1 : g.toOrd.val < printedBlockBase i + ν.ord) :
    ∃! k : K, printedBlockGamma hν i k = g := by
  let k : K := Ordinal.ToType.mk ⟨g.toOrd.val - printedBlockBase i,by
    change g.toOrd.val - printedBlockBase i < ν.ord
    rw [← add_lt_add_iff_left (printedBlockBase i),Ordinal.add_sub_cancel_of_le h0]
    exact h1⟩
  refine ⟨k,?_,?_⟩
  · apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    change (printedBlockGamma hν i k).toOrd.val = g.toOrd.val
    rw [printedBlockGamma_ord]
    have hk : k.toOrd.val = g.toOrd.val - printedBlockBase i := by
      simp only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
    rw [hk,Ordinal.add_sub_cancel_of_le h0]
  · intro k' h
    apply (printedBlockGamma_mono hν i).injective
    exact h.trans (by
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      change g.toOrd.val = (printedBlockGamma hν i k).toOrd.val
      rw [printedBlockGamma_ord]
      have hk : k.toOrd.val = g.toOrd.val - printedBlockBase i := by
        simp only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
      rw [hk,Ordinal.add_sub_cancel_of_le h0])

/-- EXACT literal admissibility: source less than target, target
a named successor station height, indexed by the inclusive
ground ordinal block κ·i ≤ γ < κ·i+κ. -/
noncomputable def printedAllowedValue {H : N} (M : V → ActualStation H) (i : V) (z : N) : B :=
  mem (check (L i)) z ⊓
    ⨆ g : {g : V // printedBlockBase i ≤ g.toOrd.val ∧ g.toOrd.val < printedBlockBase i + ν.ord},
      ⨆ s : {s : V // s.toOrd.val = g.val.toOrd.val + 1}, beq z (M s.val).top

noncomputable def printedWindowKey {H : N} (hν : ℵ₀ ≤ ν)
    (M : V → ActualStation H) (i : V) (z : N) (k : K) : B :=
  mem (check (L i)) z ⊓ beq z (M (printedBlockNext hν (printedBlockGamma hν i k))).top

theorem printedWindowKey_all {H : N} (hν : ℵ₀ ≤ ν) (M : V → ActualStation H) (i : V) (z : N) :
    (⨆ k : K, printedWindowKey hν M i z k) = printedAllowedValue M i z := by
  unfold printedWindowKey printedAllowedValue
  rw [← inf_iSup_eq]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro k
    have hg : printedBlockBase i ≤ (printedBlockGamma hν i k).toOrd.val ∧
        (printedBlockGamma hν i k).toOrd.val < printedBlockBase i + ν.ord := by
      rw [printedBlockGamma_ord]
      refine ⟨?_,(add_lt_add_iff_left _).2 k.toOrd.property⟩
      simpa only [add_zero] using ((add_le_add_iff_left (printedBlockBase i)).2
        (show (0 : Ordinal.{u}) ≤ k.toOrd.val from zero_le))
    apply le_iSup_of_le (⟨printedBlockGamma hν i k,hg⟩ :
      {g : V // printedBlockBase i ≤ g.toOrd.val ∧ g.toOrd.val < printedBlockBase i + ν.ord})
    exact le_iSup_of_le (⟨printedBlockNext hν (printedBlockGamma hν i k),printedBlockNext_ord _ _⟩ :
      {s : V // s.toOrd.val = (printedBlockGamma hν i k).toOrd.val + 1}) le_rfl
  · apply iSup_le
    intro g
    apply iSup_le
    intro s
    obtain ⟨k,hk,_⟩ := printedBlock_exact_offset hν i g.val g.property.1 g.property.2
    have hs : printedBlockNext hν g.val = s.val := by
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      change (printedBlockNext hν g.val).toOrd.val = s.val.toOrd.val
      rw [printedBlockNext_ord,s.property]
    exact le_iSup_of_le k (by rw [hk,hs])

theorem printedWindowKey_recovers {H : N} (hν : ℵ₀ ≤ ν) (M : V → ActualStation H)
    (i : V) (z z' : N) (k : K) :
    printedWindowKey hν M i z k ⊓ printedWindowKey hν M i z' k ≤ beq z z' := by
  let y := (M (printedBlockNext hν (printedBlockGamma hν i k))).top
  exact (le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans ((inf_le_right : printedWindowKey hν M i z' k ≤ beq z' y).trans
      (beq_symm _ _).le))).trans (beq_trans _ _ _)

theorem printedWindow_candidates {H : N} (hν : ℵ₀ ≤ ν)
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i)) (i : V) :
    ∃ y : K → N, (∀ k l, k ≠ l → beq (y k) (y l) = ⊥) ∧
      ∀ k, printedWindowKey hν M i (y k) k = ⊤ ∧
        mem (y k) (stationaryRowName a) = ⊤ ∧ mem (y k) (check (ordPreset (succ ν).ord)) = ⊤ := by
  let s (k : K) := printedBlockNext hν (printedBlockGamma hν i k)
  let y (k : K) := (M (s k)).top
  have hMono : StrictMono s := (printedBlockNext_mono hν).comp (printedBlockGamma_mono hν i)
  refine ⟨y,?_,?_⟩
  · intro k l hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact strictStation_distinct _ _ (M (s l)).ordinal
        ((good (s l)).strictlyAbove ⟨s k,hMono h⟩)
    · rw [beq_symm]
      exact strictStation_distinct _ _ (M (s k)).ordinal
        ((good (s k)).strictlyAbove ⟨s l,hMono h⟩)
  · intro k
    have hS : i ≤ s k := by
      change i.toOrd.val ≤ (s k).toOrd.val
      rw [show (s k).toOrd.val = (printedBlockGamma hν i k).toOrd.val + 1 from
        printedBlockNext_ord hν _ ,printedBlockGamma_ord]
      have hl : printedBlockBase i ≤ printedBlockBase i + k.toOrd.val := by
        simpa only [add_zero] using ((add_le_add_iff_left (printedBlockBase i)).2
          (show (0 : Ordinal.{u}) ≤ k.toOrd.val from zero_le))
      exact (printedBlock_source_le hν i).trans (hl.trans (lt_add_one _).le)
    have hN := (good (s k)).atNonlimit (printedBlockNext_nonlimit hν _)
    refine ⟨?_,hN.1,(M (s k)).ordinal⟩
    change mem (check (L i)) (y k) ⊓ beq (y k) (y k) = ⊤
    rw [hN.2.2 i hS,beq_refl,top_inf_eq]

theorem printedFreshWindow (hν : ν.IsRegular) {H : N}
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (i : V) {J : Type u} (hJ : #J < ν) (avoid : J → N) (q : Q) :
    ∃ r ≤ q, ∃ y : N, condition r ≤ printedAllowedValue M i y ⊓
      (mem y (stationaryRowName a) ⊓ mem y (check (ordPreset (succ ν).ord))) ∧
      ∀ j, condition r ≤ (beq y (avoid j))ᶜ := by
  obtain ⟨y,hDis,hLegal⟩ := printedWindow_candidates hν.aleph0_le M good i
  obtain ⟨r,hr,k,hk⟩ := fresh_named_window_target hν y hDis hJ avoid q
  have hA : condition r ≤ printedAllowedValue M i (y k) := by
    rw [← printedWindowKey_all hν.aleph0_le]
    exact le_iSup_of_le k ((hLegal k).1.symm ▸ le_top)
  have hRow : condition r ≤ mem (y k) (stationaryRowName a) := (hLegal k).2.1.symm ▸ le_top
  have hOrd : condition r ≤ mem (y k) (check (ordPreset (succ ν).ord)) := (hLegal k).2.2.symm ▸ le_top
  exact ⟨r,hr,y k,le_inf hA (le_inf hRow hOrd),hk⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- The repaired guard for Point (ii) of §1.16: take the earlier
slots of the SAME source block, not all station heights above the
numeric source-block index. The actual station heights may be
arbitrary W-names; all of these short many values are captured
below one literal preparation condition. -/
theorem printedSameBlockPast_capture (hν : ν.IsRegular) {H : N} (M : V → ActualStation H)
    (i : V) (k : K) (p : Q) :
    ∃ q ≤ p, ∃ f : Iio k → V, #(range f) < ν ∧
      ∀ a : Iio k, condition q ≤ beq
        (M (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le i a.val))).top
        (check (L (f a))) := by
  let A (a : Iio k) := (M (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le i a.val))).top
  have hA (a : Iio k) : condition p ≤ mem (A a) (check (.mk V L)) := by
    have h := (M (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le i a.val))).ordinal
    rw [check_ordPreset] at h
    exact h.symm ▸ le_top
  have hK : #(Iio k) < ν := DeltaCount.stage_initial_small k
  obtain ⟨q,hq,f,hf⟩ := coherent_capture_small_name_array hν hK L A p hA
  exact ⟨q,hq,f,mk_range_le.trans_lt hK,hf⟩

theorem printedSameBlockPast_candidate (hν : ℵ₀ ≤ ν) {H : N}
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (i : V) {k l : K} (hkl : k < l) :
    mem (M (printedBlockNext hν (printedBlockGamma hν i k))).top
        (M (printedBlockNext hν (printedBlockGamma hν i l))).top = ⊤ :=
  (good _).strictlyAbove ⟨_,printedBlockNext_mono hν (printedBlockGamma_mono hν i hkl)⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem printedWindow_value_congr {H : N} (M : V → ActualStation H) (v : V) (y z : N) :
    beq y z ⊓ printedAllowedValue M v y ≤ printedAllowedValue M v z := by
  let c := beq y z
  have hm := name_mem_context (le_refl c) (check (L v))
  apply le_inf
  · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq hm).trans inf_le_right
  · refine (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans ?_
    rw [inf_iSup_eq]
    apply iSup_le
    intro g
    rw [inf_iSup_eq]
    apply iSup_le
    intro s
    exact le_iSup_of_le g (le_iSup_of_le s
      ((inf_le_inf_right _ (beq_symm _ _).le).trans (beq_trans _ _ _)))

theorem printedFreshWindowFull (hν : ν.IsRegular) {H : N} {I : Type u}
    {params : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H params a i (fun j => M j.val) (M i))
    (v : V) {J : Type u} (hJ : #J < ν) (used : J → N) (p : Q) :
    ∃ q ≤ p, ∃ y : N, condition q ≤ printedAllowedValue M v y ⊓
        mem (check (L v)) y ⊓ mem y (check (ordPreset (succ ν).ord)) ⊓
        mem y (stationaryRowName a) ∧
      ∀ j, condition q ≤ (beq y (used j))ᶜ := by
  obtain ⟨q,hq,y,hY,hB⟩ := printedFreshWindow hν M good v hJ used p
  have hW := hY.trans inf_le_left
  have hv : condition q ≤ mem (check (L v)) y := hW.trans inf_le_left
  exact ⟨q,hq,y,le_inf (le_inf (le_inf hW hv) (hY.trans (inf_le_right.trans inf_le_right)))
    (hY.trans (inf_le_right.trans inf_le_left)),hB⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- In one actual named context, comparing two checked targets for
the same source is exactly comparing their original block slots.
This binds the reduced §1.16(e) guard at the genuine image values. -/
theorem printedCheckedTargets_earlier_slot (hν : ℵ₀ ≤ ν) {H : N}
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (i : V) {x y : V} {k l : K} (r : Q)
    (hX : condition r ≤ printedWindowKey hν M i (check (L x)) k)
    (hY : condition r ≤ printedWindowKey hν M i (check (L y)) l)
    (hxy : x < y) : k < l := by
  classical
  let s (k : K) := (M (printedBlockNext hν (printedBlockGamma hν i k))).top
  let c : B := condition r
  have hxb : c ≤ beq (check (L x)) (s k) := hX.trans inf_le_right
  have hyb : c ≤ beq (check (L y)) (s l) := hY.trans inf_le_right
  have bad (h : c ≤ ⊥) : False := roSet_bot r ((condition_le_iff _ _).1 h)
  rcases lt_trichotomy k l with he | he | he
  · exact he
  · subst l
    have hh := (le_inf hxb (hyb.trans (beq_symm _ _).le)).trans (beq_trans _ _ _)
    rw [check_beq,ite_eq_right (fun H => hxy.ne (ordLabel_inj _ _ _ H))] at hh
    exact (bad hh).elim
  · have hm : mem (s l) (s k) = ⊤ := printedSameBlockPast_candidate hν M good i he
    have h1 : c ⊓ mem (s l) (s k) = c ⊓ mem (check (L y)) (s k) :=
      checked_read_item_context (hyb.trans (beq_symm _ _).le)
    have h2 : c ⊓ mem (check (L y)) (s k) = c ⊓ mem (check (L y)) (check (L x)) :=
      name_mem_context (hxb.trans (beq_symm _ _).le) (check (L y))
    have hc := h1.trans h2
    rw [hm,inf_top_eq,check_ordLabel_mem_exact,ite_eq_right (not_lt_of_ge hxy.le),inf_bot_eq] at hc
    exact (bad hc.le).elim

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround
variable {Rows X G : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q

noncomputable def finitelySupportedNames (S : G → Set X) (A : V → G → B) (i : V) (v : X) : B :=
  ⨆ g : {g : G // v ∈ S g}, A i g.val

theorem finitelySupportedNames_read (S : G → Set X) (A : V → G → B)
    (hUnique : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h))
    (i : V) (v : X) (g : G) :
    A i g ≤ (by classical exact if v ∈ S g then finitelySupportedNames S A i v
      else (finitelySupportedNames S A i v)ᶜ) := by
  classical
  by_cases hv : v ∈ S g
  · rw [ite_eq_left hv]
    exact le_iSup_of_le (⟨g,hv⟩ : {g : G // v ∈ S g}) le_rfl
  · rw [ite_eq_right hv]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    rw [finitelySupportedNames,inf_iSup_eq]
    apply iSup_le
    intro h
    exact disjoint_iff_inf_le.1 (hUnique i g h.val (fun e => hv (e ▸ h.property)))

theorem finitelySupportedNames_capture (S : G → Set X) (hS : ∀ g, #(S g) < ν) (A : V → G → B)
    (hTot : ∀ i, (⨆ g, A i g) = ⊤)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h)) :
    WideCapturableSupports (finitelySupportedNames S A) := by
  classical
  intro i p
  have hp : condition p ≤ ⨆ g, A i g := (hTot i).symm ▸ le_top
  obtain ⟨q,hq,g,hg⟩ := condition_choose hp
  exact ⟨q,hq,S g,hS g,fun z => hg.trans (finitelySupportedNames_read S A hUni i z g)⟩

set_option maxHeartbeats 900000 in
/-- Simultaneous named keyed thinning: the support and the key
depend on the actual W-name. The key can encode actual window
offsets, rather than prechosen raw image labels. -/
theorem coherent_actual_keyed_support_pair (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (S : G → Set X) (hS : ∀ g, #(S g) < ν)
    (A : V → G → B) (hTot : ∀ i, (⨆ g, A i g) = ⊤)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h))
    (Key : Set X → Type u) (hKey : ∀ U : Set X, #U < ν → #(Key U) ≤ ν)
    (ReadKey : ∀ U : Set X, G → Key U → B)
    (hRead : ∀ U : Set X, #U < ν → ∀ i g, A i g ≤ ⨆ k, ReadKey U g k)
    (a : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ (g h : G) (U : Set X) (k : Key U),
      #U < ν ∧ S g ∩ S h = U ∧
      condition q ≤ (A i g ⊓ A j h) ⊓ (ReadKey U g k ⊓ ReadKey U h k) := by
  classical
  obtain ⟨q,hq,U,hU,H,hH,hMeet⟩ := coherent_actual_wide_support_delta hν hων hGCH
    _ (finitelySupportedNames_capture S hS A hTot hUni) a base p
  let C (i : V) (k : Key U) := ⨆ g : G, A i g ⊓ ReadKey U g k
  have hC (i : V) : (⨆ k, C i k) = ⊤ := by
    apply top_unique
    rw [← hTot i]
    apply iSup_le
    intro g
    have he := hRead U hU i g
    rw [← inf_eq_left.2 he,inf_iSup_eq]
    apply iSup_le
    intro k
    exact le_iSup_of_le k (le_iSup_of_le g le_rfl)
  have hSz := hKey U hU
  obtain ⟨r,hr,k,hk⟩ := coherent_actual_stationary_colour hν hων hGCH hSz H C q hH
    (fun i => le_top.trans_eq (hC i).symm)
  let ST (i : V) : B := H i ⊓ C i k
  obtain ⟨s,hs,x,hx⟩ := condition_choose (hk.trans (trueStationary_unbounded_actual hν ST base))
  obtain ⟨t,ht,y,hy⟩ := condition_choose
    (((condition_mono hs).trans hk).trans (trueStationary_unbounded_actual hν ST x.val))
  have htH : condition t ≤ H x.val ⊓ H y.val :=
    le_inf (((condition_mono ht).trans hx).trans inf_le_left) (hy.trans inf_le_left)
  obtain ⟨v,hv,g,hg⟩ := condition_choose (show condition t ≤ C x.val k from
    ((condition_mono ht).trans hx).trans inf_le_right)
  obtain ⟨w,hw,h,hh⟩ := condition_choose (show condition v ≤ C y.val k from
    ((condition_mono hv).trans hy).trans inf_le_right)
  have hwq : w ≤ q := hw.trans (hv.trans (ht.trans (hs.trans hr)))
  have hwt : w ≤ t := hw.trans hv
  have wX : condition w ≤ A x.val g ⊓ ReadKey U g k := (condition_mono hw).trans hg
  have wY : condition w ≤ A y.val h ⊓ ReadKey U h k := hh
  have hInter : S g ∩ S h = U := by
    ext z
    have hp := (le_inf (condition_mono hwq) ((condition_mono hwt).trans htH)).trans
      (hMeet x.val y.val y.property z)
    have hX := (wX.trans inf_le_left).trans (finitelySupportedNames_read S A hUni x.val z g)
    have hY := (wY.trans inf_le_left).trans (finitelySupportedNames_read S A hUni y.val z h)
    have bad {d : B} (hd : condition w ≤ d) (hn : condition w ≤ dᶜ) : False :=
      roSet_bot w ((condition_le_iff _ _).1 ((le_inf hd hn).trans (inf_compl_eq_bot).le))
    change (z ∈ S g ∧ z ∈ S h) ↔ z ∈ U
    constructor
    · rintro ⟨h1,h2⟩
      by_contra h0
      rw [ite_eq_right h0] at hp
      rw [ite_eq_left h1] at hX
      rw [ite_eq_left h2] at hY
      exact bad (le_inf hX hY) hp
    · intro h0
      rw [ite_eq_left h0] at hp
      constructor
      · by_contra h1
        rw [ite_eq_right h1] at hX
        exact bad (hp.trans inf_le_left) hX
      · by_contra h2
        rw [ite_eq_right h2] at hY
        exact bad (hp.trans inf_le_right) hY
  exact ⟨w,hwq.trans hq,x.val,y.val,y.property,g,h,U,k,hU,hInter,
    le_inf (le_inf (wX.trans inf_le_left) (wY.trans inf_le_left))
      (le_inf (wX.trans inf_le_right) (wY.trans inf_le_right))⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order
variable {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν

noncomputable def printedInverseWindowSlot (z : V) : Iio z ↪ K :=
  Classical.choice ((Cardinal.le_def _ _).1 ((lt_succ_iff.1
    (DeltaCount.stage_initial_small z)).trans_eq (mk_ord_toType ν).symm))

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows T G : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "X" => (T ⊕ (V ⊕ V))

/-- Visible fields of literal D¹ candidates. Raw order consistency
and all recorded addresses are specified independently of the
actual name of the allowed station window. -/
structure DTwoFields (StageIndex Candidate : Type u) (κ : Cardinal.{u}) where
  host : Candidate → FirstGraph (DeltaCount.Stage (succ κ)) κ
  moves : Candidate → StageIndex → Set ((DeltaCount.Stage (succ κ)) × (DeltaCount.Stage (succ κ)))
  excluded : Candidate → StageIndex → Set (DeltaCount.Stage (succ κ))
  ticket : Candidate → Set (StageIndex ⊕ (DeltaCount.Stage (succ κ) ⊕ DeltaCount.Stage (succ κ)))
  small : ∀ g, #(ticket g) < κ
  source : ∀ {g t x z}, (x,z) ∈ moves g t → Sum.inl t ∈ ticket g ∧ Sum.inr (Sum.inl x) ∈ ticket g
  target : ∀ {g t x z}, (x,z) ∈ moves g t → Sum.inr (Sum.inr z) ∈ ticket g
  ban : ∀ {g t z}, z ∈ excluded g t → Sum.inl t ∈ ticket g ∧ Sum.inr (Sum.inr z) ∈ ticket g
  vertex : ∀ {g z}, z ∈ (host g).vertices → Sum.inr (Sum.inr z) ∈ ticket g
  functional : ∀ {g t x y z}, (x,y) ∈ moves g t → (x,z) ∈ moves g t → y = z
  injective : ∀ {g t x y z}, (x,z) ∈ moves g t → (y,z) ∈ moves g t → x = y
  ordered : ∀ {g t x z}, (x,z) ∈ moves g t → x < z
  nonExcluded : ∀ {g t x z}, (x,z) ∈ moves g t → z ∉ excluded g t

abbrev RootStage (U : Set X) := {t : T // Sum.inl t ∈ U}
abbrev RootSource (U : Set X) := {x : V // Sum.inr (Sum.inl x) ∈ U}
abbrev RootTarget (U : Set X) := {x : V // Sum.inr (Sum.inr x) ∈ U}
abbrev RootField (U : Set X) :=
  (RootStage U × RootSource U) ⊕ ((RootStage U × RootTarget U) ⊕
    ((RootStage U × RootTarget U) ⊕ (RootTarget U × RootTarget U)))
abbrev RootColour (U : Set X) := RootField U → K


set_option maxHeartbeats 300000 in
theorem rootField_small (hν : ν.IsRegular) {U : Set X} (hU : #U < ν) :
    #(RootField U) < ν := by
  let eT (t : RootStage U) : U := ⟨Sum.inl t.val,t.property⟩
  let eS (x : RootSource U) : U := ⟨Sum.inr (Sum.inl x.val),x.property⟩
  let eR (x : RootTarget U) : U := ⟨Sum.inr (Sum.inr x.val),x.property⟩
  have hT : #(RootStage U) < ν := (mk_le_of_injective (f := eT)
    (fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))).trans_lt hU
  have hS : #(RootSource U) < ν := (mk_le_of_injective (f := eS)
    (fun a b h => Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))).trans_lt hU
  have hR : #(RootTarget U) < ν := (mk_le_of_injective (f := eR)
    (fun a b h => Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))))).trans_lt hU
  simp only [RootField,mk_sum,mk_prod,Cardinal.lift_id]
  exact add_lt_of_lt hν.aleph0_le (mul_lt_of_lt hν.aleph0_le hT hS)
    (add_lt_of_lt hν.aleph0_le (mul_lt_of_lt hν.aleph0_le hT hR)
    (add_lt_of_lt hν.aleph0_le (mul_lt_of_lt hν.aleph0_le hT hR)
      (mul_lt_of_lt hν.aleph0_le hR hR)))


set_option maxHeartbeats 300000 in
theorem rootColour_card (hν : ν.IsRegular) (hPow : ν ^< ν ≤ ν) {U : Set X} (hU : #U < ν) :
    #(RootColour U) ≤ ν := by
  simp only [RootColour,mk_arrow,Cardinal.lift_id,mk_ord_toType]
  exact (le_powerlt ν (rootField_small hν hU)).trans hPow

noncomputable def rootSignKey (hν : ν.IsRegular) : ULift.{u} Bool ↪ K := by
  apply Classical.choice
  apply (Cardinal.le_def _ _).1
  rw [mk_ord_toType,mk_uLift,Cardinal.mk_fintype,show Fintype.card Bool = 2 from rfl,Cardinal.lift_natCast]
  exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hν.aleph0_le

noncomputable def rootSign (hν : ν.IsRegular) (p : Prop) : K := by
  classical
  exact rootSignKey hν (ULift.up (decide p))

theorem rootSign_correct (hν : ν.IsRegular) {p q : Prop} (h : rootSign hν p = rootSign hν q) : p ↔ q := by
  classical
  have e := congrArg ULift.down ((rootSignKey hν).injective h)
  change decide p = decide q at e
  exact ⟨fun hp => of_decide_eq_true (e.symm.trans (decide_eq_true hp)),
    fun hq => of_decide_eq_true (e.trans (decide_eq_true hq))⟩


set_option maxHeartbeats 400000 in
noncomputable def sourceKeyRead (hν : ℵ₀ ≤ ν) {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (g : G) (t : T) (x : V) (k : K) : B :=
  ⨅ z : {z : V // (x,z) ∈ D.moves g t}, printedWindowKey hν (M t) x (check (L z.val)) k


set_option maxHeartbeats 400000 in
noncomputable def inverseKeyRead (D : DTwoFields T G ν) (g : G) (t : T) (z : V) (k : K) : B :=
  ⨅ x : {x : V // (x,z) ∈ D.moves g t},
    (by classical exact if printedInverseWindowSlot z ⟨x.val,D.ordered x.property⟩ = k then ⊤ else ⊥)


set_option maxHeartbeats 500000 in
noncomputable def rootFieldRead (hν : ν.IsRegular)
    {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (g : G) (U : Set X) : RootField U → K → B := by
  classical
  rintro (f | f) k
  · exact sourceKeyRead hν.aleph0_le M D g f.1.val f.2.val k
  · rcases f with f | f
    · exact inverseKeyRead D g f.1.val f.2.val k
    · rcases f with f | f
      · exact if rootSign hν (f.2.val ∈ D.excluded g f.1.val) = k then ⊤ else ⊥
      · exact if rootSign hν ((D.host g).edge f.1.val f.2.val) = k then ⊤ else ⊥


noncomputable def actualRootRead (hν : ν.IsRegular)
    {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (U : Set X) (g : G) (k : RootColour U) : B :=
  ⨅ f : RootField U, rootFieldRead hν M D g U f (k f)

end LockedRows

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows T G : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "X" => (T ⊕ (V ⊕ V))

set_option maxHeartbeats 500000 in
theorem rootField_covers (hν : ν.IsRegular) {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (g : G) (U : Set X) (c : B)
    (hLegal : ∀ t x z, (x,z) ∈ D.moves g t → c ≤ printedAllowedValue (M t) x (check (L z))) :
    ∀ f : RootField U, c ≤ ⨆ k, rootFieldRead hν M D g U f k := by
  classical
  have hK : Nonempty K := Ordinal.nonempty_toType_iff.2
    (Cardinal.ord_pos.2 (aleph0_pos.trans_le hν.aleph0_le)).ne'
  let d : K := Classical.choice hK
  rintro (f | f)
  · let t := f.1.val
    let x := f.2.val
    change c ≤ ⨆ k, sourceKeyRead hν.aleph0_le M D g t x k
    by_cases hg : ∃ z, (x,z) ∈ D.moves g t
    · obtain ⟨z,hz⟩ := hg
      have h := hLegal t x z hz
      rw [← printedWindowKey_all hν.aleph0_le] at h
      apply h.trans
      apply iSup_le
      intro k
      apply le_iSup_of_le k
      apply le_iInf
      intro u
      have eq := D.functional hz u.property
      rw [← eq]
    · apply le_iSup_of_le d
      apply le_iInf
      intro u
      exact (hg ⟨u.val,u.property⟩).elim
  · rcases f with f | f
    · let t := f.1.val
      let z := f.2.val
      change c ≤ ⨆ k, inverseKeyRead D g t z k
      by_cases hg : ∃ x, (x,z) ∈ D.moves g t
      · obtain ⟨x,hx⟩ := hg
        let k := printedInverseWindowSlot z ⟨x,D.ordered hx⟩
        apply le_iSup_of_le k
        apply le_iInf
        intro a
        have eq := D.injective a.property hx
        have eq' : (⟨a.val,D.ordered a.property⟩ : Iio z) = ⟨x,D.ordered hx⟩ := Subtype.ext eq
        rw [eq',show printedInverseWindowSlot z ⟨x,D.ordered hx⟩ = k from rfl,ite_eq_left rfl]
        exact le_top
      · apply le_iSup_of_le d
        apply le_iInf
        intro u
        exact (hg ⟨u.val,u.property⟩).elim
    · rcases f with f | f
      · apply le_iSup_of_le (rootSign hν (f.2.val ∈ D.excluded g f.1.val))
        change c ≤ if rootSign hν (f.2.val ∈ D.excluded g f.1.val) =
          rootSign hν (f.2.val ∈ D.excluded g f.1.val) then ⊤ else ⊥
        rw [ite_eq_left rfl]
        exact le_top
      · apply le_iSup_of_le (rootSign hν ((D.host g).edge f.1.val f.2.val))
        change c ≤ if rootSign hν ((D.host g).edge f.1.val f.2.val) =
          rootSign hν ((D.host g).edge f.1.val f.2.val) then ⊤ else ⊥
        rw [ite_eq_left rfl]
        exact le_top


set_option maxHeartbeats 400000 in
theorem actualRootRead_covers (hν : ν.IsRegular) {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (g : G) (U : Set X) (hU : #U < ν) (c : B)
    (hLegal : ∀ t x z, (x,z) ∈ D.moves g t → c ≤ printedAllowedValue (M t) x (check (L z))) :
    c ≤ ⨆ k, actualRootRead hν M D U g k := by
  apply le_of_positive_dense
  intro p hp
  have h := (condition_le_iff _ _).2 hp
  obtain ⟨q,hq,k,hk⟩ := ro_decide_short ν (coherent_rows_closed_short hν) (rootField_small hν hU)
    (rootFieldRead hν M D g U) p (fun f => h.trans (rootField_covers hν M D g U c hLegal f))
  exact ⟨q,hq,(condition_le_iff _ _).1 (le_iSup_of_le k (le_iInf hk))⟩


/-- Only the syntactic D¹ constraints, prior to actual signed
adjacency decisions. -/
structure RawCrossValid (D : DTwoFields T G ν) (g h : G) : Prop where
  srcAgree : ∀ t x y z, (x,y) ∈ D.moves g t → (x,z) ∈ D.moves h t → y = z
  tgtAgree : ∀ t x y z, (x,z) ∈ D.moves g t → (y,z) ∈ D.moves h t → x = y
  leftBan : ∀ t x z, (x,z) ∈ D.moves g t → z ∉ D.excluded h t
  rightBan : ∀ t x z, (x,z) ∈ D.moves h t → z ∉ D.excluded g t
  edgeAgree : ∀ x ∈ (D.host g).vertices ∩ (D.host h).vertices,
      ∀ y ∈ (D.host g).vertices ∩ (D.host h).vertices,
        ((D.host g).edge x y ↔ (D.host h).edge x y)

set_option maxHeartbeats 950000 in
theorem actualRootRead_sound (hν : ν.IsRegular) {H : T → N} (M : ∀ t : T, V → ActualStation (H t))
    (D : DTwoFields T G ν) (g h : G) (U : Set X) (p : Q) (k : RootColour U)
    (hRoot : D.ticket g ∩ D.ticket h = U)
    (hCopy : condition p ≤ actualRootRead hν M D U g k ⊓ actualRootRead hν M D U h k) :
    RawCrossValid D g h := by
  classical
  have bad (h : condition p ≤ ⊥) : False := roSet_bot p ((condition_le_iff _ _).1 h)
  have r (f : RootField U) :
      condition p ≤ rootFieldRead hν M D g U f (k f) ⊓ rootFieldRead hν M D h U f (k f) :=
    hCopy.trans (inf_le_inf (iInf_le _ f) (iInf_le _ f))
  have root {x : X} (hg : x ∈ D.ticket g) (hh : x ∈ D.ticket h) : x ∈ U :=
    hRoot ▸ ⟨hg,hh⟩
  have markEq {a : K} {b : K} (ha : condition p ≤ if a = b then ⊤ else ⊥) : a = b := by
    by_contra hn
    rw [ite_eq_right hn] at ha
    exact bad ha
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t x y z hg hh
    let a : RootStage U := ⟨t,root (D.source hg).1 (D.source hh).1⟩
    let b : RootSource U := ⟨x,root (D.source hg).2 (D.source hh).2⟩
    let f : RootField U := Sum.inl (a,b)
    have rr := r f
    change condition p ≤ sourceKeyRead hν.aleph0_le M D g t x (k f) ⊓
      sourceKeyRead hν.aleph0_le M D h t x (k f) at rr
    have ha : condition p ≤ printedWindowKey hν.aleph0_le (M t) x (check (L y)) (k f) :=
      (rr.trans inf_le_left).trans (iInf_le (fun u : {u : V // (x,u) ∈ D.moves g t} =>
        printedWindowKey hν.aleph0_le (M t) x (check (L u.val)) (k f)) ⟨y,hg⟩)
    have hb : condition p ≤ printedWindowKey hν.aleph0_le (M t) x (check (L z)) (k f) :=
      (rr.trans inf_le_right).trans (iInf_le (fun u : {u : V // (x,u) ∈ D.moves h t} =>
        printedWindowKey hν.aleph0_le (M t) x (check (L u.val)) (k f)) ⟨z,hh⟩)
    have he := (le_inf ha hb).trans (printedWindowKey_recovers hν.aleph0_le (M t) x _ _ (k f))
    rw [check_beq] at he
    by_contra hne
    exact bad (he.trans (ite_eq_right (fun hc => hne (ordLabel_inj _ _ _ hc))).le)
  · intro t x y z hg hh
    let a : RootStage U := ⟨t,root (D.source hg).1 (D.source hh).1⟩
    let b : RootTarget U := ⟨z,root (D.target hg) (D.target hh)⟩
    let f : RootField U := Sum.inr (Sum.inl (a,b))
    have rr := r f
    change condition p ≤ inverseKeyRead D g t z (k f) ⊓ inverseKeyRead D h t z (k f) at rr
    have ha : condition p ≤ if printedInverseWindowSlot z ⟨x,D.ordered hg⟩ = k f then ⊤ else ⊥ :=
      (rr.trans inf_le_left).trans (iInf_le (fun u : {u : V // (u,z) ∈ D.moves g t} =>
        if printedInverseWindowSlot z ⟨u.val,D.ordered u.property⟩ = k f then ⊤ else ⊥) ⟨x,hg⟩)
    have hb : condition p ≤ if printedInverseWindowSlot z ⟨y,D.ordered hh⟩ = k f then ⊤ else ⊥ :=
      (rr.trans inf_le_right).trans (iInf_le (fun u : {u : V // (u,z) ∈ D.moves h t} =>
        if printedInverseWindowSlot z ⟨u.val,D.ordered u.property⟩ = k f then ⊤ else ⊥) ⟨y,hh⟩)
    exact congrArg Subtype.val ((printedInverseWindowSlot z).injective ((markEq ha).trans (markEq hb).symm))
  · intro t x z hg hx
    let a : RootStage U := ⟨t,root (D.source hg).1 (D.ban hx).1⟩
    let b : RootTarget U := ⟨z,root (D.target hg) (D.ban hx).2⟩
    let f : RootField U := Sum.inr (Sum.inr (Sum.inl (a,b)))
    have ha : condition p ≤ if rootSign hν (z ∈ D.excluded g t) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_left
    have hb : condition p ≤ if rootSign hν (z ∈ D.excluded h t) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_right
    exact D.nonExcluded hg ((rootSign_correct hν ((markEq ha).trans (markEq hb).symm)).2 hx)
  · intro t x z hh hx
    let a : RootStage U := ⟨t,root (D.ban hx).1 (D.source hh).1⟩
    let b : RootTarget U := ⟨z,root (D.ban hx).2 (D.target hh)⟩
    let f : RootField U := Sum.inr (Sum.inr (Sum.inl (a,b)))
    have ha : condition p ≤ if rootSign hν (z ∈ D.excluded g t) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_left
    have hb : condition p ≤ if rootSign hν (z ∈ D.excluded h t) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_right
    exact D.nonExcluded hh ((rootSign_correct hν ((markEq ha).trans (markEq hb).symm)).1 hx)
  · intro x hx y hy
    let a : RootTarget U := ⟨x,root (D.vertex hx.1) (D.vertex hx.2)⟩
    let b : RootTarget U := ⟨y,root (D.vertex hy.1) (D.vertex hy.2)⟩
    let f : RootField U := Sum.inr (Sum.inr (Sum.inr (a,b)))
    have ha : condition p ≤ if rootSign hν ((D.host g).edge x y) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_left
    have hb : condition p ≤ if rootSign hν ((D.host h).edge x y) = k f then ⊤ else ⊥ :=
      (r f).trans inf_le_right
    exact rootSign_correct hν ((markEq ha).trans (markEq hb).symm)


set_option maxHeartbeats 500000 in
theorem coherent_actual_named_DOne_pair (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    {H : T → N} (M : ∀ t : T, V → ActualStation (H t)) (D : DTwoFields T G ν)
    (A : V → G → B) (hTot : ∀ i, (⨆ g, A i g) = ⊤)
    (hUni : ∀ i g h, g ≠ h → Disjoint (A i g) (A i h))
    (hLegal : ∀ i g t x z, (x,z) ∈ D.moves g t → A i g ≤ printedAllowedValue (M t) x (check (L z)))
    (r : Rows) (base : V) (p : Q) :
    ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ g h : G, RawCrossValid D g h ∧ condition q ≤ A i g ⊓ A j h := by
  have hPow := (DeltaCount.regular_small_power_of_local_gch hν hGCH).le
  obtain ⟨q,hq,i,j,hij,g,h,U,k,hU,hRoot,hRead⟩ :=
    coherent_actual_keyed_support_pair hν hων hGCH D.ticket D.small A hTot hUni RootColour
      (fun _ h => rootColour_card hν hPow h) (fun U g k => actualRootRead hν M D U g k)
      (fun U hU i g => actualRootRead_covers hν M D g U hU (A i g) (hLegal i g)) r base p
  exact ⟨q,hq,i,j,hij,g,h,actualRootRead_sound hν M D g h U q k hRoot (hRead.trans inf_le_right),
    hRead.trans inf_le_left⟩

end LockedRows



namespace LockedRows
open Set Cardinal Ordinal Order EastonGround ShelahActual
variable {Rows T G : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "X" => (T ⊕ (V ⊕ V))

theorem rawDOne_pair_union_valid (hν : ν.IsRegular) (D : DTwoFields T G ν)
    (g h : G) (v : RawCrossValid D g h) :
    SparseNames.Compatible (D.host g) (D.host h) ∧
    ∀ t, (∀ x y z, (x,y) ∈ D.moves g t ∪ D.moves h t →
           (x,z) ∈ D.moves g t ∪ D.moves h t → y = z) ∧
      (∀ x y z, (x,z) ∈ D.moves g t ∪ D.moves h t →
           (y,z) ∈ D.moves g t ∪ D.moves h t → x = y) ∧
      ∀ x z, (x,z) ∈ D.moves g t ∪ D.moves h t →
           z ∉ D.excluded g t ∪ D.excluded h t := by
  refine ⟨firstGraphMerge_compatible hν _ _ v.edgeAgree,fun t => ⟨?_,?_,?_⟩⟩
  · rintro x y z (hg|hh) (hg'|hh')
    · exact D.functional hg hg'
    · exact v.srcAgree t x y z hg hh'
    · exact (v.srcAgree t x z y hg' hh).symm
    · exact D.functional hh hh'
  · rintro x y z (hg|hh) (hg'|hh')
    · exact D.injective hg hg'
    · exact v.tgtAgree t x y z hg hh'
    · exact (v.tgtAgree t y x z hg' hh).symm
    · exact D.injective hh hh'
  · rintro x z (hg|hh) (he|he)
    · exact D.nonExcluded hg he
    · exact v.leftBan t x z hg he
    · exact v.rightBan t x z hh he
    · exact D.nonExcluded hh he

theorem rawDOne_stage_moves_small (D : DTwoFields T G ν) (g : G) (t : T) :
    #(D.moves g t) < ν := by
  let f (x : D.moves g t) : D.ticket g :=
    ⟨Sum.inr (Sum.inl x.val.1),(D.source x.property).2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have eq := Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
    exact Prod.ext eq (D.functional x.property (congrArg (fun z => (z,y.val.2)) eq.symm ▸ y.property))
  exact (mk_le_of_injective hf).trans_lt (D.small g)

theorem rawDOne_stage_exclusions_small (D : DTwoFields T G ν) (g : G) (t : T) :
    #(D.excluded g t) < ν :=
  (mk_le_of_injective (f := fun z : D.excluded g t => (⟨Sum.inr (Sum.inr z.val),(D.ban z.property).2⟩ :
    D.ticket g)) (fun _ _ h => Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))))).trans_lt
    (D.small g)

theorem rawDOne_stage_union_small (hν : ν.IsRegular) (D : DTwoFields T G ν) (g h : G) (t : T) :
    #↥(D.moves g t ∪ D.moves h t) < ν ∧ #↥(D.excluded g t ∪ D.excluded h t) < ν := by
  exact ⟨(mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le
    (rawDOne_stage_moves_small D g t) (rawDOne_stage_moves_small D h t)),
    (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le
    (rawDOne_stage_exclusions_small D g t) (rawDOne_stage_exclusions_small D h t))⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem lockedRow_pairWord_meet_forbidden {r : Q} {a b : Rows} (ha : a ∈ r.val.2.dom)
    (hb : b ∈ r.val.2.dom) (hne : a ≠ b) (z : V)
    (hz : z ∉ r.val.2.value a ∩ r.val.2.value b) :
    condition r ⊓ (pairWord a z ⊓ pairWord b z) ≤ ⊥ := by
  intro s hs
  have hR := (roSet_inf _ _ _).1 hs
  have hAB := (roSet_inf _ _ _).1 hR.2
  have hQ := (lower_mem_double (principalDown Q r) s).1 hR.1
  obtain ⟨u,hu,hur⟩ := hQ s le_rfl
  have hA := ((pairWord a z : B) : LowerSet Q).lower hu hAB.1
  have hn : ∀ q ≤ u, z ∉ q.val.2.value a :=
    fun h ht he => by
      have hB := ((pairWord b z : B) : LowerSet Q).lower (ht.trans hu) hAB.2
      exact pairWord_neg b z h (fun t htf htz => by
        have lut : t ≤ r := htf.trans (ht.trans hur)
        have hI := lock lut.2 ha hb hne
        exact hz (hI ▸ ⟨value_mono htf.2 a he,htz⟩)) hB
  exact (pairWord_neg a z u hn hA).elim

noncomputable def ownerOverlapTruth (a b : Rows) (z : V) : B :=
  mem (check (L z)) (stationaryRowName a) ⊓ mem (check (L z)) (stationaryRowName b)

noncomputable def ownerOverlapCode (a b : Rows) (U : Set V) : B :=
  ⨅ z : V, (by classical exact if z ∈ U then ownerOverlapTruth a b z else (ownerOverlapTruth a b z)ᶜ)

theorem lockedOwner_exact_named_intersection (hν : ν.IsRegular) (a b : Rows) (hne : a ≠ b) (p : Q) :
    ∃ r ≤ p, ∃ U : Set V, #U < ν ∧ condition r ≤ ownerOverlapCode a b U := by
  classical
  let D : Set Rows := insert a (insert b p.val.2.dom)
  have hd : p.val.2.dom ⊆ D := fun _ h => mem_insert_of_mem _ (mem_insert_of_mem _ h)
  let l := insertDomain p.val.2 hd
    (insert_card_lt hν.aleph0_le (insert_card_lt hν.aleph0_le p.val.2.dom_small b) a)
  let r : Q := ⟨(p.val.1,l),p.property⟩
  have hr : r ≤ p := ⟨le_rfl,insertDomain_le p.val.2 hd
    (insert_card_lt hν.aleph0_le (insert_card_lt hν.aleph0_le p.val.2.dom_small b) a)⟩
  let U : Set V := (l.value a ∩ l.value b) ∩ {z | Order.cof (Iio z) = ν}
  refine ⟨r,hr,U,(mk_le_mk_of_subset
    (t := l.value a) (inter_subset_left.trans inter_subset_left)).trans_lt (l.value_small a),?_⟩
  apply le_iInf
  intro z
  by_cases hU : z ∈ U
  · rw [ite_eq_left hU]
    have hz : Order.cof (Iio z) = ν := hU.2
    unfold ownerOverlapTruth
    rw [stationaryRowName_at,stationaryRowName_at,ite_eq_left hz,ite_eq_left hz]
    exact le_inf ((condition_le_iff _ _).2 (pairWord_pos a z r hU.1.1))
      ((condition_le_iff _ _).2 (pairWord_pos b z r hU.1.2))
  · rw [ite_eq_right hU]
    by_cases hz : Order.cof (Iio z) = ν
    · unfold ownerOverlapTruth
      rw [stationaryRowName_at,stationaryRowName_at,ite_eq_left hz,ite_eq_left hz]
      apply le_compl_iff_disjoint_right.2
      apply disjoint_iff_inf_le.2
      exact lockedRow_pairWord_meet_forbidden (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
        hne z (fun he => hU ⟨he,hz⟩)
    · unfold ownerOverlapTruth
      rw [stationaryRowName_at,ite_eq_right hz,bot_inf_eq,compl_bot]
      exact le_top

noncomputable def printedSuccessorRoster (hν : ℵ₀ ≤ ν) {H : N}
    (M : V → ActualStation H) : N :=
  .sup V (fun g => (M (printedBlockNext hν g)).top) (fun _ => ⊤)

theorem printedSuccessorRoster_owned (hν : ℵ₀ ≤ ν) {H : N} {I : Type u} {params : I → N}
    {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H params a i (fun j => M j.val) (M i)) :
    sub (printedSuccessorRoster hν M) (stationaryRowName a) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro g
  change ⊤ ≤ (⊤ : B) ⇨ mem (M (printedBlockNext hν g)).top (stationaryRowName a)
  rw [top_himp,((good (printedBlockNext hν g)).atNonlimit (printedBlockNext_nonlimit hν g)).1]

/-- Point (c), one pair: the two genuine successor-station rows have
their entire intersection in a literal small old ground mark bank
below a real preparatory strengthening. -/
theorem printed_stationary_owner_pair_marks (hν : ν.IsRegular) {H₀ H₁ : N}
    {I₀ I₁ : Type u} {P₀ : I₀ → N} {P₁ : I₁ → N} {a b : Rows} (hne : a ≠ b)
    (M₀ : V → ActualStation H₀) (M₁ : V → ActualStation H₁)
    (h₀ : ∀ i, ActualStationExtension H₀ P₀ a i (fun j => M₀ j.val) (M₀ i))
    (h₁ : ∀ i, ActualStationExtension H₁ P₁ b i (fun j => M₁ j.val) (M₁ i)) (p : Q) :
    ∃ r ≤ p, ∃ U : Set V, #U < ν ∧
      ∀ z, z ∉ U → condition r ≤
        (mem (check (L z)) (printedSuccessorRoster hν.aleph0_le M₀) ⊓
          mem (check (L z)) (printedSuccessorRoster hν.aleph0_le M₁))ᶜ := by
  classical
  obtain ⟨r,hr,U,hU,hOverlap⟩ := lockedOwner_exact_named_intersection hν a b hne p
  refine ⟨r,hr,U,hU,?_⟩
  intro z hz
  have hx := hOverlap.trans (iInf_le _ z)
  change condition r ≤ (if z ∈ U then ownerOverlapTruth a b z else (ownerOverlapTruth a b z)ᶜ) at hx
  rw [ite_eq_right hz] at hx
  have h0 := mem_congr_set (z := check (L z)) (le_of_eq (printedSuccessorRoster_owned hν.aleph0_le M₀ h₀).symm)
  have h1 := mem_congr_set (z := check (L z)) (le_of_eq (printedSuccessorRoster_owned hν.aleph0_le M₁ h₁).symm)
  rw [top_inf_eq] at h0 h1
  exact hx.trans (compl_le_compl (inf_le_inf h0 h1))

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows T : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Whole short active-stage bank in §1.16(c), with actual named
original owners and the actual prepared lower-row locks. -/
theorem printed_active_owner_marks (hν : ν.IsRegular) (K : Set T) (hK : #K < ν)
    (owner : K ↪ Rows) (S : K → N)
    (hSub : ∀ a, sub (S a) (stationaryRowName (owner a)) = ⊤) (p : Q) :
    ∃ q ≤ p, ∃ U : Set V, #U < ν ∧
      ∀ a b : K, a ≠ b → ∀ z, z ∉ U →
        condition q ≤ (mem (check (L z)) (S a) ⊓ mem (check (L z)) (S b))ᶜ := by
  classical
  let I := {d : K × K // d.1 ≠ d.2}
  let UBank := {U : Set V // #U < ν}
  let F (i : I) (U : UBank) := ownerOverlapCode (owner i.val.1) (owner i.val.2) U.val
  have hI : #I < ν := by
    refine (mk_subtype_le _).trans_lt ?_
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le hK hK
  have hF (i : I) : (⨆ U : UBank, F i U) = ⊤ := by
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).2
    intro w hw
    obtain ⟨s,hs,A,hA,hRep⟩ := lockedOwner_exact_named_intersection hν (owner i.val.1) (owner i.val.2)
      (fun he => i.property (owner.injective he)) w
    exact ⟨s,hs,⟨A,hA⟩,(condition_le_iff _ _).1 hRep⟩
  obtain ⟨q,hq,g,hg⟩ := ro_decide_short ν (coherent_rows_closed_short hν) hI F p
    (fun i => (hF i).symm ▸ le_top)
  let U := ⋃ i : I, (g i).val
  have hU : #U < ν := (card_iUnion_lt_iff_forall_of_isRegular hν hI).2 (fun a => (g a).property)
  refine ⟨q,hq,U,hU,?_⟩
  intro a b hne z hz
  let i : I := ⟨(a,b),hne⟩
  have hNeg : z ∉ (g i).val := fun h => hz (mem_iUnion.2 ⟨i,h⟩)
  have hT := (hg i).trans (iInf_le _ z)
  change condition q ≤ (if z ∈ (g i).val then ownerOverlapTruth (owner a) (owner b) z else
    (ownerOverlapTruth (owner a) (owner b) z)ᶜ) at hT
  rw [ite_eq_right hNeg] at hT
  have h0 := mem_congr_set (z := check (L z)) (le_of_eq (hSub a).symm)
  have h1 := mem_congr_set (z := check (L z)) (le_of_eq (hSub b).symm)
  rw [top_inf_eq] at h0 h1
  exact hT.trans (compl_le_compl (inf_le_inf h0 h1))

end LockedRows


namespace EastonGround
open Set Cardinal Order EastonBV EastonBV.Name
variable {P G I : Type u} [Preorder P] [Preorder G]
local notation "B" => PosetRO P
local notation "N" => Name B

noncomputable def actualDecisionGate (D : PosetRO (P × G)) (g : G) : B :=
  productGate D g ⊔ productGate Dᶜ g

/-- The named deciding set is genuinely internally dense in the
actual original second order. This is NOT a ground density premise:
the chosen graph condition and its sign may depend on preparation. -/
theorem actualDecisionGate_dense (D : PosetRO (P × G)) (g : G) :
    (⨆ h : Iic g, actualDecisionGate D h.val) = ⊤ := by
  apply eq_top_of_all_roSet
  intro p
  apply (roSet_iSup _ _).2
  intro q hq
  have hAll : condition (q,g) ≤ ⨆ b : ULift.{u} Bool, if b.down = true then D else Dᶜ := by
    classical
    apply le_top.trans
    have hD : D ≤ ⨆ b : ULift.{u} Bool, if b.down = true then D else Dᶜ :=
      le_iSup_of_le (ULift.up true) (by simp)
    have hN : Dᶜ ≤ ⨆ b : ULift.{u} Bool, if b.down = true then D else Dᶜ :=
      le_iSup_of_le (ULift.up false) (by simp)
    exact sup_compl_eq_top.symm.trans_le (sup_le hD hN)
  obtain ⟨r,hr,s,hs⟩ := condition_choose hAll
  refine ⟨r.1,hr.1,⟨r.2,hr.2⟩,(condition_le_iff _ _).1 ?_⟩
  by_cases h : s.down = true
  · rw [ite_eq_left h] at hs
    exact (productGate_pos D ((condition_le_iff _ _).1 hs)).trans le_sup_left
  · rw [ite_eq_right h] at hs
    exact (productGate_pos Dᶜ ((condition_le_iff _ _).1 hs)).trans le_sup_right

theorem actualDecisionGate_unique (D : PosetRO (P × G)) (g h : G)
    (hC : SparseNames.Compatible g h) :
    Disjoint (productGate D g) (productGate Dᶜ h) :=
  productGates_compat_disjoint disjoint_compl_right hC

noncomputable def actualEarlierDecisionBank (D : I → PosetRO (P × G))
    (q : I × G → PSet.{u}) : N :=
  .sup (I × G) (fun x => check (q x)) (fun x => actualDecisionGate (D x.1) x.2)

theorem actualEarlierDecisionBank_read (D : I → PosetRO (P × G)) (L : I → PSet.{u}) (F : G → PSet.{u})
    (hL : ∀ i j, PSet.Equiv (L i) (L j) → i = j)
    (hF : ∀ g h, PSet.Equiv (F g) (F h) → g = h) (i : I) (g : G) :
    mem (pair (check (L i)) (check (F g)))
       (actualEarlierDecisionBank D (fun q => groundPair (L q.1) (F q.2))) =
       actualDecisionGate (D i) g := by
  classical
  rw [← check_groundPair]
  have h : ∀ x y : I × G, PSet.Equiv (groundPair (L x.1) (F x.2)) (groundPair (L y.1) (F y.2)) → x = y := by
    intro x y eq
    have H := groundPair_inj eq
    exact Prod.ext (hL _ _ H.1) (hF _ _ H.2)
  exact ground_indicator_read (fun q : I × G => groundPair (L q.1) (F q.2)) h
    (fun q => actualDecisionGate (D q.1) q.2) (i,g)

end EastonGround



namespace EastonBV.Name
open Order
variable {B : Type u} [CompleteBooleanAlgebra B]

def doubleton (x y : Name B) : Name B := insertTop x (insertTop y empty)

theorem mem_empty_read (w : Name B) : mem w empty = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro i
  exact PEmpty.elim i

theorem mem_doubleton_read (w x y : Name B) :
    mem w (doubleton x y) = beq w x ⊔ beq w y := by
  rw [doubleton,mem_insertTop,mem_insertTop,mem_empty_read,sup_bot_eq]

theorem mem_singleton_read (w x : Name B) : mem w (insertTop x empty) = beq w x := by
  rw [mem_insertTop,mem_empty_read,sup_bot_eq]

def doubletonSign (x y z : Name B) : B :=
  (mem x z ⊓ mem y z) ⊓
    (⨅ w : Name B, mem w z ⇨ (beq w x ⊔ beq w y))

/-- Exact bounded test that z is the unordered two-element set,
including the collapsed singleton case x=y. -/
theorem doubletonSign_read (x y z : Name B) : doubletonSign x y z = beq z (doubleton x y) := by
  apply le_antisymm
  · apply ext_le
    · intro w
      rw [mem_doubleton_read]
      exact (le_inf (inf_le_left.trans (inf_le_right.trans
        (iInf_le (fun w : Name B => mem w z ⇨ (beq w x ⊔ beq w y)) w))) inf_le_right).trans himp_inf_le
    · intro w
      rw [mem_doubleton_read,inf_sup_left]
      apply sup_le
      · exact (le_inf (inf_le_right.trans_eq (beq_symm w x))
          (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans (mem_congr_item x w z)
      · exact (le_inf (inf_le_right.trans_eq (beq_symm w y))
          (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans (mem_congr_item y w z)
  · have hs : beq z (doubleton x y) ≤ sub z (doubleton x y) := by rw [beq_iff]; exact inf_le_left
    have ht : beq z (doubleton x y) ≤ sub (doubleton x y) z := by rw [beq_iff]; exact inf_le_right
    have hOne (a : Name B) (ha : mem a (doubleton x y) = ⊤) :
        beq z (doubleton x y) ≤ mem a z := by
      have h := mem_congr_set (z := a) ht
      rwa [ha,inf_top_eq] at h
    apply le_inf
    · exact le_inf (hOne x (by rw [mem_doubleton_read,beq_refl,top_sup_eq]))
        (hOne y (by rw [mem_doubleton_read,beq_refl,sup_top_eq]))
    · apply le_iInf
      intro w
      apply le_himp_iff.2
      rw [← mem_doubleton_read]
      exact mem_congr_set hs

theorem doubleton_self_name (x : Name B) :
    beq (doubleton x x) (insertTop x empty) = ⊤ := by
  apply top_unique
  apply ext_le <;> intro w <;>
    rw [top_inf_eq,mem_doubleton_read,mem_singleton_read,sup_idem]

theorem pair_eq_doubletons (x y : Name B) :
    beq (pair x y) (doubleton (doubleton x x) (doubleton x y)) = ⊤ := by
  apply top_unique
  change (⊤ : B) ≤ beq (insertTop (insertTop x empty) (insertTop (doubleton x y) empty))
    (insertTop (doubleton x x) (insertTop (doubleton x y) empty))
  apply insertTop_congr
  · have h := doubleton_self_name x
    rw [beq_symm] at h
    exact h.symm.le
  · rw [beq_refl]

def orderedPairSign (x y z : Name B) : B :=
  ⨆ a : Name B, mem a z ⊓
    (⨆ b : Name B, mem b z ⊓
      ((doubletonSign x x a ⊓ doubletonSign x y b) ⊓ doubletonSign a b z))

theorem orderedPairSign_read (x y z : Name B) :
    orderedPairSign x y z = beq z (pair x y) := by
  let X := doubleton x x
  let Y := doubleton x y
  let R := doubleton X Y
  have hPR : beq R (pair x y) = ⊤ := by rw [beq_symm,pair_eq_doubletons]
  have hRP : (⊤ : B) ≤ beq (pair x y) R := (pair_eq_doubletons x y).symm.le
  have hEq : beq z (pair x y) = beq z R := by
    apply le_antisymm
    · exact (le_inf le_rfl (le_top.trans hRP)).trans (beq_trans z (pair x y) R)
    · exact (le_inf le_rfl (le_top.trans hPR.symm.le)).trans (beq_trans z R (pair x y))
  rw [hEq]
  apply le_antisymm
  · apply iSup_le
    intro a
    rw [inf_iSup_eq]
    apply iSup_le
    intro b
    let D := mem a z ⊓ (mem b z ⊓
      ((beq a X ⊓ beq b Y) ⊓ beq z (doubleton a b)))
    simp only [doubletonSign_read]
    change D ≤ beq z R
    have hA : D ≤ beq a X := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hB : D ≤ beq b Y := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hZ : D ≤ beq z (doubleton a b) := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hDbl : D ≤ beq (doubleton a b) R := by
      unfold R doubleton
      apply insertTop_congr hA (insertTop_congr hB _)
      rw [beq_refl]
      exact le_top
    exact (le_inf hZ hDbl).trans (beq_trans _ _ _)
  · apply le_iSup_of_le X
    rw [inf_iSup_eq]
    apply le_iSup_of_le Y
    have memBoth : beq z R ≤ mem X z ⊓ mem Y z := by
      have hs : beq z R ≤ sub R z := by rw [beq_iff]; exact inf_le_right
      have hp (c : Name B) (hc : mem c R = ⊤) : beq z R ≤ mem c z := by
        have h := mem_congr_set (z := c) hs
        rwa [hc,inf_top_eq] at h
      exact le_inf (hp X (by rw [show R = doubleton X Y from rfl,mem_doubleton_read,beq_refl,top_sup_eq]))
        (hp Y (by rw [show R = doubleton X Y from rfl,mem_doubleton_read,beq_refl,sup_top_eq]))
    simp only [doubletonSign_read,show doubleton x x = X from rfl,
      show doubleton x y = Y from rfl,show doubleton X Y = R from rfl,beq_refl,top_inf_eq]
    exact le_inf (memBoth.trans inf_le_left) (le_inf (memBoth.trans inf_le_right) le_rfl)

end EastonBV.Name

namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def boolAnd {n : ℕ} (f g : SetFormula n) : SetFormula n := neg (.impl f (neg g))
def boolOr {n : ℕ} (f g : SetFormula n) : SetFormula n := .impl (neg f) g
def boundedAll {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) : SetFormula n :=
  .all (.impl (.member 0 i.succ) f)
def boundedSome {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) : SetFormula n :=
  neg (boundedAll i (neg f))

theorem eval_boolAnd {n : ℕ} (f g : SetFormula n) (x : Fin n → Name B) :
    eval (boolAnd f g) x = eval f x ⊓ eval g x := by
  simp only [boolAnd,eval_neg,eval,compl_himp,_root_.sdiff_eq,compl_compl]

theorem eval_boolOr {n : ℕ} (f g : SetFormula n) (x : Fin n → Name B) :
    eval (boolOr f g) x = eval f x ⊔ eval g x := by
  simp only [boolOr,eval,eval_neg,himp_eq,compl_compl]
  exact sup_comm _ _

theorem eval_boundedAll {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) (x : Fin n → Name B) :
    eval (boundedAll i f) x = ⨅ w : Name B, mem w (x i) ⇨ eval f (Fin.cons w x) := by
  simp only [boundedAll,eval,Fin.cons_zero,Fin.cons_succ]

theorem eval_boundedSome {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) (x : Fin n → Name B) :
    eval (boundedSome i f) x = ⨆ w : Name B, mem w (x i) ⊓ eval f (Fin.cons w x) := by
  simp only [boundedSome,eval_neg,eval_boundedAll,compl_iInf,compl_himp,_root_.sdiff_eq,compl_compl]

def exactDoubleton {n : ℕ} (i j k : Fin n) : SetFormula n :=
  boolAnd (boolAnd (.member i k) (.member j k))
    (boundedAll k (boolOr (.equal 0 i.succ) (.equal 0 j.succ)))

theorem exactDoubleton_read {n : ℕ} (i j k : Fin n) (x : Fin n → Name B) :
    eval (exactDoubleton i j k) x = doubletonSign (x i) (x j) (x k) := by
  simp only [exactDoubleton,eval_boolAnd,eval_boolOr,eval_boundedAll,eval,Fin.cons_zero,
    Fin.cons_succ,doubletonSign]

/-- First-order relation z=<x,y> using only actual set membership and
equality, with every introduced quantifier bounded by the present set. -/
def exactOrderedPair {n : ℕ} (i j k : Fin n) : SetFormula n :=
  boundedSome k (boundedSome k.succ
    (boolAnd
      (boolAnd
        (exactDoubleton i.succ.succ i.succ.succ ((0 : Fin (n+1)).succ))
        (exactDoubleton i.succ.succ j.succ.succ 0))
      (exactDoubleton ((0 : Fin (n+1)).succ) 0 k.succ.succ)))

theorem exactOrderedPair_read {n : ℕ} (i j k : Fin n) (x : Fin n → Name B) :
    eval (exactOrderedPair i j k) x = beq (x k) (pair (x i) (x j)) := by
  rw [← orderedPairSign_read]
  simp only [exactOrderedPair,eval_boundedSome,eval_boolAnd,exactDoubleton_read,
    Fin.cons_zero,Fin.cons_succ,orderedPairSign]

def hasNamedPair {n : ℕ} (i j k : Fin n) : SetFormula n :=
  boundedSome k (exactOrderedPair i.succ j.succ 0)

theorem hasNamedPair_read {n : ℕ} (i j k : Fin n) (x : Fin n → Name B) :
    eval (hasNamedPair i j k) x = mem (pair (x i) (x j)) (x k) := by
  rw [hasNamedPair,eval_boundedSome]
  simp only [exactOrderedPair_read,Fin.cons_zero,Fin.cons_succ]
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [inf_comm]
    exact mem_congr_item w (pair (x i) (x j)) (x k)
  · apply le_iSup_of_le (pair (x i) (x j))
    rw [beq_refl,inf_top_eq]

end EastonBV.SetFormula


namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def fixed3 (A D O : Name B) : Fin 3 → Name B :=
  Fin.cons A (Fin.cons D (Fin.cons O Fin.elim0))

/-- Slots are proposed deciding antichain, named proper-prefix
condition domain, and literal named order. The positivity range for
a decision may be separately imposed by subset of a named dense set. -/
def priorPredense : SetFormula 3 :=
  boundedAll 1 (boundedSome 1 (boundedSome 3
    (boolAnd (hasNamedPair 0 2 5) (hasNamedPair 0 1 5))))

theorem priorPredense_value (A D O : Name B) :
    eval priorPredense (fixed3 A D O) =
      ⨅ p : Name B, mem p D ⇨ ⨆ a : Name B, mem a A ⊓
        ⨆ r : Name B, mem r D ⊓ (mem (pair r p) O ⊓ mem (pair r a) O) := by
  unfold priorPredense
  simp only [eval_boundedAll,eval_boundedSome,eval_boolAnd,hasNamedPair_read,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl,
    show (4 : Fin 5) = (3 : Fin 4).succ from rfl,
    show (1 : Fin 6) = (0 : Fin 5).succ from rfl,
    show (2 : Fin 6) = (1 : Fin 5).succ from rfl,
    show (5 : Fin 6) = (4 : Fin 5).succ from rfl]

def priorAntichain : SetFormula 3 :=
  boundedAll 0 (boundedAll 1 (.impl (neg (.equal 0 1)) (neg (boundedSome 3
    (boolAnd (hasNamedPair 0 2 5) (hasNamedPair 0 1 5))))))

theorem priorAntichain_value (A D O : Name B) :
    eval priorAntichain (fixed3 A D O) =
      ⨅ a : Name B, mem a A ⇨ ⨅ b : Name B, mem b A ⇨ (beq b a)ᶜ ⇨
        (⨆ r : Name B, mem r D ⊓ (mem (pair r a) O ⊓ mem (pair r b) O))ᶜ := by
  unfold priorAntichain
  simp only [eval_boundedAll,eval_boundedSome,eval_boolAnd,eval_neg,eval,hasNamedPair_read,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl,
    show (4 : Fin 5) = (3 : Fin 4).succ from rfl,
    show (1 : Fin 6) = (0 : Fin 5).succ from rfl,
    show (2 : Fin 6) = (1 : Fin 5).succ from rfl,
    show (5 : Fin 6) = (4 : Fin 5).succ from rfl]

end EastonBV.SetFormula



namespace EastonBV.Name
open Order
variable {B : Type u} [CompleteBooleanAlgebra B]
def NamedTransitive (H : Name B) : Prop :=
  ∀ y z : Name B, mem y H ⊓ mem z y ≤ mem z H
end EastonBV.Name
namespace EastonBV
open Set Order Name SetFormula
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Exact Δ0 membership syntax. The bound variable in an `allIn`
ranges over the entries of one already given set parameter. -/
inductive BoundedFormula : ℕ → Type
  | equal {n : ℕ} : Fin n → Fin n → BoundedFormula n
  | member {n : ℕ} : Fin n → Fin n → BoundedFormula n
  | bottom {n : ℕ} : BoundedFormula n
  | impl {n : ℕ} : BoundedFormula n → BoundedFormula n → BoundedFormula n
  | allIn {n : ℕ} : Fin n → BoundedFormula (n+1) → BoundedFormula n

namespace BoundedFormula

def toFormula : {n : ℕ} → BoundedFormula n → SetFormula n
  | _, .equal i j => .equal i j
  | _, .member i j => .member i j
  | _, .bottom => .bottom
  | _, .impl f g => .impl (toFormula f) (toFormula g)
  | _, .allIn i g => .all (.impl (.member 0 i.succ) (toFormula g))

private theorem compl_context {D a b : B} (h : D ⊓ a = D ⊓ b) :
    D ⊓ aᶜ = D ⊓ bᶜ := by
  have e := congrArg (fun x : B => D ⊓ xᶜ) h
  simpa only [compl_inf,inf_sup_left,inf_compl_self,bot_sup_eq] using e

private theorem bounded_eval_global {n : ℕ} (f : BoundedFormula (n+1))
    (i : Fin n) (x : Fin n → Name B) :
    SetFormula.eval (toFormula (.allIn i f)) x =
      (⨆ w : Name B, mem w (x i) ⊓ (SetFormula.eval (toFormula f) (Fin.cons w x))ᶜ)ᶜ := by
  apply compl_injective
  simp only [toFormula,SetFormula.eval,Fin.cons_zero,Fin.cons_succ,compl_iInf,compl_himp,
    _root_.sdiff_eq,compl_compl]

private theorem bounded_eval_local (H : Name B) {n : ℕ} (f : BoundedFormula (n+1))
    (i : Fin n) (x : Fin n → Name B) :
    evalIn H (toFormula (.allIn i f)) x =
      (⨆ w : Name B, mem w H ⊓ mem w (x i) ⊓
        (evalIn H (toFormula f) (Fin.cons w x))ᶜ)ᶜ := by
  apply compl_injective
  rw [show toFormula (.allIn i f) = SetFormula.all
    (.impl (.member 0 i.succ) (toFormula f)) from rfl, evalIn_all,compl_iInf,compl_compl]
  apply iSup_congr
  intro y
  change (mem y H ⇨ (evalIn H (.member 0 i.succ) (Fin.cons y x) ⇨
    evalIn H (toFormula f) (Fin.cons y x)))ᶜ = _
  rw [evalIn_mem]
  simp only [Fin.cons_zero,Fin.cons_succ,compl_himp,_root_.sdiff_eq,inf_assoc]

/-- Δ0 absoluteness on every Boolean context for a genuine named
transitive membership structure. This intentionally does not move
unbounded quantification or the forcing relation across ambients. -/
theorem transitive_absolute (H : Name B) (hH : NamedTransitive H)
    {n : ℕ} (f : BoundedFormula n) (x : Fin n → Name B) (D : B)
    (hx : ∀ i, D ≤ mem (x i) H) :
    D ⊓ evalIn H (toFormula f) x = D ⊓ SetFormula.eval (toFormula f) x := by
  induction f generalizing D with
  | equal i j => rw [toFormula,evalIn_eq,SetFormula.eval]
  | member i j => rw [toFormula,evalIn_mem,SetFormula.eval]
  | bottom => rfl
  | impl f g hf hg =>
    change D ⊓ (evalIn H (toFormula f) x ⇨ evalIn H (toFormula g) x) =
      D ⊓ (SetFormula.eval (toFormula f) x ⇨ SetFormula.eval (toFormula g) x)
    simp only [himp_eq,inf_sup_left,hg x D hx,compl_context (hf x D hx)]
  | @allIn n i f hf =>
    rw [bounded_eval_global,bounded_eval_local]
    apply compl_context
    rw [inf_iSup_eq,inf_iSup_eq]
    apply iSup_congr
    intro w
    have hw : D ⊓ mem w (x i) ≤ mem w H :=
      (le_inf (inf_le_left.trans (hx i)) inf_le_right).trans (hH (x i) w)
    have he : (D ⊓ mem w (x i)) ⊓ evalIn H (toFormula f) (Fin.cons w x) =
      (D ⊓ mem w (x i)) ⊓ SetFormula.eval (toFormula f) (Fin.cons w x) := by
      apply hf
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hw
      · exact inf_le_left.trans (hx j)
    have hloc : D ⊓ (mem w H ⊓ mem w (x i)) = D ⊓ mem w (x i) := by
      rw [inf_comm (mem w H) (mem w (x i)),← inf_assoc,inf_eq_left.2 hw]
    have hloc' : (D ⊓ mem w H) ⊓ mem w (x i) = D ⊓ mem w (x i) :=
      (inf_assoc _ _ _).trans hloc
    calc
      D ⊓ (mem w H ⊓ mem w (x i) ⊓ (evalIn H (toFormula f) (Fin.cons w x))ᶜ) =
        ((D ⊓ mem w H) ⊓ mem w (x i)) ⊓ (evalIn H (toFormula f) (Fin.cons w x))ᶜ := by ac_rfl
      _ =
          (D ⊓ mem w (x i)) ⊓ (evalIn H (toFormula f) (Fin.cons w x))ᶜ :=
        congrArg (fun t => t ⊓ (evalIn H (toFormula f) (Fin.cons w x))ᶜ) hloc'
      _ = (D ⊓ mem w (x i)) ⊓ (SetFormula.eval (toFormula f) (Fin.cons w x))ᶜ := compl_context he
      _ = _ := inf_assoc _ _ _

end BoundedFormula
end EastonBV

namespace EastonBV.BoundedFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def oNeg {n : ℕ} (f : BoundedFormula n) : BoundedFormula n := .impl f .bottom
def oAnd {n : ℕ} (f g : BoundedFormula n) : BoundedFormula n := oNeg (.impl f (oNeg g))
def oOr {n : ℕ} (f g : BoundedFormula n) : BoundedFormula n := .impl (oNeg f) g
def oExists {n : ℕ} (i : Fin n) (f : BoundedFormula (n+1)) : BoundedFormula n :=
  oNeg (.allIn i (oNeg f))

def twoSet {n : ℕ} (i j k : Fin n) : BoundedFormula n :=
  oAnd (oAnd (.member i k) (.member j k))
    (.allIn k (oOr (.equal 0 i.succ) (.equal 0 j.succ)))

def orderedTwo {n : ℕ} (i j k : Fin n) : BoundedFormula n :=
  oExists k (oExists k.succ
    (oAnd
      (oAnd (twoSet i.succ.succ i.succ.succ ((0 : Fin (n+1)).succ))
        (twoSet i.succ.succ j.succ.succ 0))
      (twoSet ((0 : Fin (n+1)).succ) 0 k.succ.succ)))

def containsPair {n : ℕ} (i j k : Fin n) : BoundedFormula n :=
  oExists k (orderedTwo i.succ j.succ 0)

def predenseBounded : BoundedFormula 3 :=
  .allIn 1 (oExists 1 (oExists 3 (oAnd (containsPair 0 2 5) (containsPair 0 1 5))))

def antichainBounded : BoundedFormula 3 :=
  .allIn 0 (.allIn 1 (.impl (oNeg (.equal 0 1)) (oNeg (oExists 3
    (oAnd (containsPair 0 2 5) (containsPair 0 1 5))))))

theorem predenseBounded_exact : toFormula predenseBounded = SetFormula.priorPredense := rfl

theorem antichainBounded_exact : toFormula antichainBounded = SetFormula.priorAntichain := rfl

/-- Actual named order predensity tests are absolute to the concrete
transitive ambient containing the three original name parameters. -/
theorem actual_predense_in_transitive_ambient (H : Name B) (h : NamedTransitive H)
    (A D O : Name B) (c : B) (hSlots : ∀ i, c ≤ mem (SetFormula.fixed3 A D O i) H) :
    c ⊓ SetFormula.evalIn H SetFormula.priorPredense (SetFormula.fixed3 A D O) =
      c ⊓ (⨅ p : Name B, mem p D ⇨ ⨆ a : Name B, mem a A ⊓
        ⨆ r : Name B, mem r D ⊓ (mem (pair r p) O ⊓ mem (pair r a) O)) := by
  have he := transitive_absolute H h predenseBounded _ c hSlots
  rw [predenseBounded_exact,SetFormula.priorPredense_value] at he
  exact he

theorem actual_antichain_in_transitive_ambient (H : Name B) (h : NamedTransitive H)
    (A D O : Name B) (c : B) (hSlots : ∀ i, c ≤ mem (SetFormula.fixed3 A D O i) H) :
    c ⊓ SetFormula.evalIn H SetFormula.priorAntichain (SetFormula.fixed3 A D O) =
      c ⊓ (⨅ a : Name B, mem a A ⇨ ⨅ b : Name B, mem b A ⇨ (beq b a)ᶜ ⇨
        (⨆ r : Name B, mem r D ⊓ (mem (pair r a) O ⊓ mem (pair r b) O))ᶜ) := by
  have he := transitive_absolute H h antichainBounded _ c hSlots
  rw [antichainBounded_exact,SetFormula.priorAntichain_value] at he
  exact he

end EastonBV.BoundedFormula


namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Actual witness is selected inside the genuine elementary station,
but still satisfies the formula as evaluated in its named ambient. -/
theorem bvtv_selects_actual_named_witness {A M : N} (hM : BVTV (P := P) A M)
    {n : ℕ} (φ : SetFormula (n+1)) (x : Fin n → N) (c : B)
    (hX : ∀ i, c ≤ mem (x i) M)
    (hA : c ≤ ⨆ y : N, mem y A ⊓ evalIn A φ (Fin.cons y x)) :
    ∃ y : N, c ≤ mem y M ⊓ evalIn A φ (Fin.cons y x) := by
  let F (y : N) := mem y M ⊓ evalIn A φ (Fin.cons y x)
  have hF : ∀ y z, beq y z ⊓ F y ≤ F z := by
    intro y z
    let D := beq y z
    have h := evalIn_context A φ D (Fin.cons y x) (Fin.cons z x) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero,D]
        exact le_rfl
      · simp only [Fin.cons_succ,beq_refl]
        exact le_top)
    apply le_inf
    · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (mem_congr_item y z M)
    · exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (h.trans_le inf_le_right)
  obtain ⟨y,hy⟩ := maximum_name F hF
  have hUpper : c ≤ ⨆ z, F z := (le_inf (le_iInf hX) hA).trans (hM.2 n φ x)
  exact ⟨y, hUpper.trans hy.symm.le⟩

end EastonGround


namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def predenseAt {n : ℕ} (a d o : Fin n) : SetFormula n :=
  boundedAll d (boundedSome a.succ (boundedSome d.succ.succ
    (boolAnd (hasNamedPair 0 ((0 : Fin (n+1)).succ.succ) o.succ.succ.succ)
      (hasNamedPair 0 ((0 : Fin (n+2)).succ) o.succ.succ.succ))))

def antichainAt {n : ℕ} (a d o : Fin n) : SetFormula n :=
  boundedAll a (boundedAll a.succ
    (.impl (neg (.equal 0 ((0 : Fin (n+1)).succ)))
      (neg (boundedSome d.succ.succ
        (boolAnd (hasNamedPair 0 ((0 : Fin (n+1)).succ.succ) o.succ.succ.succ)
          (hasNamedPair 0 ((0 : Fin (n+2)).succ) o.succ.succ.succ))))))

def subsetAt {n : ℕ} (a d : Fin n) : SetFormula n :=
  boundedAll a (.member 0 d.succ)

def predenseTruth (A D O : Name B) : B :=
  ⨅ p : Name B, mem p D ⇨ ⨆ a : Name B, mem a A ⊓
    ⨆ r : Name B, mem r D ⊓ (mem (pair r p) O ⊓ mem (pair r a) O)

def antichainTruth (A D O : Name B) : B :=
  ⨅ a : Name B, mem a A ⇨ ⨅ b : Name B, mem b A ⇨ (beq b a)ᶜ ⇨
    (⨆ r : Name B, mem r D ⊓ (mem (pair r a) O ⊓ mem (pair r b) O))ᶜ

theorem predenseAt_read {n : ℕ} (a d o : Fin n) (x : Fin n → Name B) :
    eval (predenseAt a d o) x = predenseTruth (x a) (x d) (x o) := by
  simp only [predenseAt,predenseTruth,eval_boundedAll,eval_boundedSome,eval_boolAnd,
    hasNamedPair_read,Fin.cons_zero,Fin.cons_succ]

theorem antichainAt_read {n : ℕ} (a d o : Fin n) (x : Fin n → Name B) :
    eval (antichainAt a d o) x = antichainTruth (x a) (x d) (x o) := by
  simp only [antichainAt,antichainTruth,eval_boundedAll,eval_boundedSome,eval_boolAnd,eval_neg,
    eval,hasNamedPair_read,Fin.cons_zero,Fin.cons_succ]

theorem subsetAt_read {n : ℕ} (a d : Fin n) (x : Fin n → Name B) :
    eval (subsetAt a d) x = sub (x a) (x d) := by
  rw [subsetAt,eval_boundedAll]
  simp only [eval,Fin.cons_zero,Fin.cons_succ]
  apply le_antisymm
  · apply le_iInf
    intro i
    apply le_himp_iff.2
    exact (le_inf (inf_le_left.trans (iInf_le
      (fun w : Name B => mem w (x a) ⇨ mem w (x d)) ((x a).item i)))
      (inf_le_right.trans (entry_mem (x a) i))).trans himp_inf_le
  · apply le_iInf
    intro w
    apply le_himp_iff.2
    exact mem_congr_set (le_refl (sub (x a) (x d)))

/-- Slots a,d,o,e; e is the actual named earlier dense set of conditions
that decide the requested finite edge test. -/
def decidesBank : SetFormula 4 :=
  boolAnd (subsetAt 0 3) (boolAnd (predenseAt 0 1 2) (antichainAt 0 1 2))

def bankArgs (A D O E : Name B) : Fin 4 → Name B :=
  Fin.cons A (fixed3 D O E)

theorem decidesBank_read (A D O E : Name B) :
    eval decidesBank (bankArgs A D O E) =
      sub A E ⊓ (predenseTruth A D O ⊓ antichainTruth A D O) := by
  simp only [decidesBank,eval_boolAnd,subsetAt_read,predenseAt_read,antichainAt_read,bankArgs,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl]

end EastonBV.SetFormula

namespace EastonBV.BoundedFormula
open EastonBV.SetFormula

def bPredenseAt {n : ℕ} (a d o : Fin n) : BoundedFormula n :=
  .allIn d (oExists a.succ (oExists d.succ.succ
    (oAnd (containsPair 0 ((0 : Fin (n+1)).succ.succ) o.succ.succ.succ)
      (containsPair 0 ((0 : Fin (n+2)).succ) o.succ.succ.succ))))

def bAntichainAt {n : ℕ} (a d o : Fin n) : BoundedFormula n :=
  .allIn a (.allIn a.succ
    (.impl (oNeg (.equal 0 ((0 : Fin (n+1)).succ)))
      (oNeg (oExists d.succ.succ
        (oAnd (containsPair 0 ((0 : Fin (n+1)).succ.succ) o.succ.succ.succ)
          (containsPair 0 ((0 : Fin (n+2)).succ) o.succ.succ.succ))))))

def bDecidesBank : BoundedFormula 4 :=
  oAnd (.allIn 0 (.member 0 ((3 : Fin 4).succ)))
    (oAnd (bPredenseAt 0 1 2) (bAntichainAt 0 1 2))

theorem bDecidesBank_exact : toFormula bDecidesBank = decidesBank := rfl

end EastonBV.BoundedFormula


namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Capture an actual predense antichain of genuine earlier conditions
in the same elementary station, and preserve inclusion in the actual
named dense set of those satisfying the desired decision. The starting
ambient witness may be an arbitrary well-founded name. -/
theorem actual_station_select_deciding_antichain {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (D O E A : N) (c : B)
    (hD : c ≤ mem D M) (hO : c ≤ mem O M) (hE : c ≤ mem E M)
    (hA : c ≤ mem A H)
    (hActual : c ≤ sub A E ⊓ (predenseTruth A D O ⊓ antichainTruth A D O)) :
    ∃ W : N, c ≤ mem W M ∧ c ≤ sub W E ⊓ (predenseTruth W D O ⊓ antichainTruth W D O) := by
  have hM_H {x : N} (h : c ≤ mem x M) : c ≤ mem x H := by
    have hSub := mem_congr_set (z := x) (le_refl (sub M H))
    rw [hM.1,top_inf_eq] at hSub
    exact h.trans hSub
  have hs : ∀ i, c ≤ mem (fixed3 D O E i) M := by
    intro i
    refine Fin.cases hD (fun j => ?_) i
    refine Fin.cases hO (fun k => ?_) j
    exact Fin.cases hE (fun z => z.elim0) k
  have normal (W : N) (hW : c ≤ mem W H) :
      c ⊓ evalIn H decidesBank (bankArgs W D O E) =
        c ⊓ (sub W E ⊓ (predenseTruth W D O ⊓ antichainTruth W D O)) := by
    have hSlots (i : Fin 4) : c ≤ mem (bankArgs W D O E i) H :=
      Fin.cases hW (fun j => hM_H (hs j)) i
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bDecidesBank _ c hSlots
    rw [BoundedFormula.bDecidesBank_exact,decidesBank_read] at eq
    exact eq
  have hA' : c ≤ evalIn H decidesBank (bankArgs A D O E) := by
    rw [← inf_eq_left.2 hActual,← normal A hA]
    exact inf_le_right
  have hSup : c ≤ ⨆ w : N, mem w H ⊓ evalIn H decidesBank (Fin.cons w (fixed3 D O E)) :=
    (le_inf hA hA').trans (le_iSup_of_le A le_rfl)
  obtain ⟨W,hW⟩ := bvtv_selects_actual_named_witness hM decidesBank (fixed3 D O E) c hs hSup
  have hMem : c ≤ mem W M := hW.trans inf_le_left
  have hPred : c ≤ evalIn H decidesBank (bankArgs W D O E) := hW.trans inf_le_right
  exact ⟨W,hMem,((inf_eq_left.2 hPred).symm.trans (normal W (hM_H hMem))).trans_le inf_le_right⟩

end EastonGround



namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def bankMemberAt {n : ℕ} (a i A G : Fin n) : SetFormula n :=
  boolAnd (.member a A) (hasNamedPair i a G)

def bankMember : SetFormula 4 := bankMemberAt 0 1 2 3

def indexedArgs (a i A G : Name B) : Fin 4 → Name B :=
  Fin.cons a (fixed3 i A G)

theorem bankMember_read (a i A G : Name B) :
    eval bankMember (indexedArgs a i A G) = mem a A ⊓ mem (pair i a) G := by
  simp only [bankMember,bankMemberAt,eval_boolAnd,hasNamedPair_read,eval,indexedArgs,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl]

def bankCoverageTruth (A J G : Name B) : B :=
  ⨅ a : Name B, mem a A ⇨ ⨆ i : Name B, mem i J ⊓ mem (pair i a) G

def bankFunctionTruth (A J G : Name B) : B :=
  ⨅ i : Name B, mem i J ⇨ ⨅ a : Name B, mem a A ⇨ ⨅ b : Name B, mem b A ⇨
    (mem (pair i a) G ⊓ mem (pair i b) G) ⇨ beq a b

end EastonBV.SetFormula

namespace EastonBV.BoundedFormula
open Set Order EastonBV.SetFormula

def bBankMember : BoundedFormula 4 := oAnd (.member 0 2) (containsPair 1 0 3)

theorem bBankMember_exact : toFormula bBankMember = bankMember := rfl

end EastonBV.BoundedFormula

namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem member_ambient_of_station {H M a : N} (hM : BVTV (P := P) H M) {c : B}
    (ha : c ≤ mem a M) : c ≤ mem a H := by
  have hs := mem_congr_set (z := a) (le_refl (sub M H))
  rw [hM.1,top_inf_eq] at hs
  exact ha.trans hs

theorem station_capture_one_actual_indexed_member {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (a i A J G : N) (c : B) (hi : c ≤ mem i M)
    (hA : c ≤ mem A M) (hG : c ≤ mem G M) (hJ : c ≤ mem i J)
    (hRel : c ≤ mem a A ⊓ mem (pair i a) G) (hFun : c ≤ bankFunctionTruth A J G) :
    c ≤ mem a M := by
  have ha : c ≤ mem a H :=
    (le_inf (member_ambient_of_station hM hA) (hRel.trans inf_le_left)).trans (hH A a)
  have hs : ∀ j, c ≤ mem (fixed3 i A G j) M := by
    intro j
    refine Fin.cases hi (fun k => ?_) j
    exact Fin.cases hA (fun l => Fin.cases hG (fun m => m.elim0) l) k
  have normal (b : N) (hb : c ≤ mem b H) :
      c ⊓ evalIn H bankMember (indexedArgs b i A G) =
      c ⊓ (mem b A ⊓ mem (pair i b) G) := by
    have hSlots (j : Fin 4) : c ≤ mem (indexedArgs b i A G j) H :=
      Fin.cases hb (fun k => member_ambient_of_station hM (hs k)) j
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bBankMember _ c hSlots
    rw [BoundedFormula.bBankMember_exact,bankMember_read] at eq
    exact eq
  have hA' : c ≤ evalIn H bankMember (indexedArgs a i A G) :=
    ((inf_eq_left.2 hRel).symm.trans (normal a ha).symm).trans_le inf_le_right
  have hSup : c ≤ ⨆ w : N, mem w H ⊓ evalIn H bankMember (Fin.cons w (fixed3 i A G)) :=
    (le_inf ha hA').trans (le_iSup_of_le a le_rfl)
  obtain ⟨b,hb⟩ := bvtv_selects_actual_named_witness hM bankMember (fixed3 i A G) c hs hSup
  have hbM : c ≤ mem b M := hb.trans inf_le_left
  have hbP : c ≤ evalIn H bankMember (indexedArgs b i A G) := hb.trans inf_le_right
  have hbR : c ≤ mem b A ⊓ mem (pair i b) G :=
    ((inf_eq_left.2 hbP).symm.trans (normal b (member_ambient_of_station hM hbM))).trans_le inf_le_right
  have h1 := hFun.trans (iInf_le _ i)
  have h2 := (le_inf h1 hJ).trans (himp_inf_le (a := mem i J) (b := ⨅ a : N, mem a A ⇨
    ⨅ b : N, mem b A ⇨ (mem (pair i a) G ⊓ mem (pair i b) G) ⇨ beq a b))
  have h3 := (le_inf (h2.trans (iInf_le _ b)) (hbR.trans inf_le_left)).trans himp_inf_le
  have h4 := (le_inf (h3.trans (iInf_le _ a)) (hRel.trans inf_le_left)).trans himp_inf_le
  have eq := (le_inf h4 (le_inf (hbR.trans inf_le_right) (hRel.trans inf_le_right))).trans himp_inf_le
  exact (le_inf eq hbM).trans (mem_congr_item b a M)

/-- Internal enumeration by marks already in the same station brings
the entire named bank into that station; no closure under arbitrary
small subsets is required. -/
theorem station_capture_all_actual_indexed_members {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (A J G : N) (c : B)
    (hA : c ≤ mem A M) (hG : c ≤ mem G M)
    (hJ : ∀ i : N, c ⊓ mem i J ≤ mem i M)
    (hCov : c ≤ bankCoverageTruth A J G) (hFun : c ≤ bankFunctionTruth A J G) :
    ∀ a : N, c ⊓ mem a A ≤ mem a M := by
  intro a
  have hSup : c ⊓ mem a A ≤ ⨆ i : N, mem i J ⊓ mem (pair i a) G :=
    (le_inf (inf_le_left.trans (hCov.trans (iInf_le _ a))) inf_le_right).trans himp_inf_le
  have hJoin : c ⊓ mem a A ≤
      ⨆ i : N, (c ⊓ mem a A) ⊓ (mem i J ⊓ mem (pair i a) G) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hSup
  apply hJoin.trans
  apply iSup_le
  intro i
  let t := (c ⊓ mem a A) ⊓ (mem i J ⊓ mem (pair i a) G)
  have hc : t ≤ c := inf_le_left.trans inf_le_left
  have hm : t ≤ mem i J := inf_le_right.trans inf_le_left
  exact station_capture_one_actual_indexed_member hM hH a i A J G t ((le_inf hc hm).trans (hJ i))
    (hc.trans hA) (hc.trans hG) hm
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) (hc.trans hFun)

end EastonGround


namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def bankCoverageAt {n : ℕ} (a j g : Fin n) : SetFormula n :=
  boundedAll a (boundedSome j.succ
    (hasNamedPair 0 ((0 : Fin (n+1)).succ) g.succ.succ))

def bankFunctionAt {n : ℕ} (a j g : Fin n) : SetFormula n :=
  boundedAll j (boundedAll a.succ (boundedAll a.succ.succ
    (.impl
      (boolAnd
        (hasNamedPair ((0 : Fin (n+1)).succ.succ)
          ((0 : Fin (n+2)).succ) g.succ.succ.succ)
        (hasNamedPair ((0 : Fin (n+1)).succ.succ) 0 g.succ.succ.succ))
      (.equal ((0 : Fin (n+2)).succ) 0))))

theorem bankCoverageAt_read {n : ℕ} (a j g : Fin n) (x : Fin n → Name B) :
    eval (bankCoverageAt a j g) x = bankCoverageTruth (x a) (x j) (x g) := by
  simp only [bankCoverageAt,bankCoverageTruth,eval_boundedAll,eval_boundedSome,
    hasNamedPair_read,Fin.cons_zero,Fin.cons_succ]

theorem bankFunctionAt_read {n : ℕ} (a j g : Fin n) (x : Fin n → Name B) :
    eval (bankFunctionAt a j g) x = bankFunctionTruth (x a) (x j) (x g) := by
  simp only [bankFunctionAt,bankFunctionTruth,eval_boundedAll,eval_boolAnd,
    eval,hasNamedPair_read,Fin.cons_zero,Fin.cons_succ]

def bankEnumeration : SetFormula 3 :=
  boolAnd (bankCoverageAt 1 2 0) (bankFunctionAt 1 2 0)

theorem bankEnumeration_read (G A J : Name B) :
    eval bankEnumeration (fixed3 G A J) = bankCoverageTruth A J G ⊓ bankFunctionTruth A J G := by
  simp only [bankEnumeration,eval_boolAnd,bankCoverageAt_read,bankFunctionAt_read,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl]

end EastonBV.SetFormula

namespace EastonBV.BoundedFormula
open EastonBV.SetFormula

def bCoverageAt {n : ℕ} (a j g : Fin n) : BoundedFormula n :=
  .allIn a (oExists j.succ (containsPair 0 ((0 : Fin (n+1)).succ) g.succ.succ))

def bFunctionAt {n : ℕ} (a j g : Fin n) : BoundedFormula n :=
  .allIn j (.allIn a.succ (.allIn a.succ.succ
    (.impl
      (oAnd
        (containsPair ((0 : Fin (n+1)).succ.succ)
          ((0 : Fin (n+2)).succ) g.succ.succ.succ)
        (containsPair ((0 : Fin (n+1)).succ.succ) 0 g.succ.succ.succ))
      (.equal ((0 : Fin (n+2)).succ) 0))))

def bEnumeration : BoundedFormula 3 := oAnd (bCoverageAt 1 2 0) (bFunctionAt 1 2 0)

theorem bEnumeration_exact : toFormula bEnumeration = bankEnumeration := rfl
end EastonBV.BoundedFormula

namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

def fixed2 (x y : N) : Fin 2 → N :=
  Fin.cons x (Fin.cons y Fin.elim0)

theorem actual_station_select_enumeration {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (A J G : N) (c : B) (hA : c ≤ mem A M)
    (hJ : c ≤ mem J M) (hG : c ≤ mem G H)
    (hCover : c ≤ bankCoverageTruth A J G) (hFun : c ≤ bankFunctionTruth A J G) :
    ∃ T : N, c ≤ mem T M ∧ c ≤ bankCoverageTruth A J T ∧ c ≤ bankFunctionTruth A J T := by
  have hSlots (i : Fin 2) : c ≤ mem (fixed2 (P := P) A J i) M :=
    Fin.cases hA (fun j => Fin.cases hJ (fun k => k.elim0) j) i
  have normal (T : N) (hT : c ≤ mem T H) :
      c ⊓ evalIn H bankEnumeration (fixed3 T A J) =
      c ⊓ (bankCoverageTruth A J T ⊓ bankFunctionTruth A J T) := by
    have ss (i : Fin 3) : c ≤ mem (fixed3 T A J i) H :=
      Fin.cases hT (fun j => member_ambient_of_station hM (hSlots j)) i
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bEnumeration _ c ss
    rwa [BoundedFormula.bEnumeration_exact,bankEnumeration_read] at eq
  have hActual := le_inf hCover hFun
  have hPred : c ≤ evalIn H bankEnumeration (fixed3 G A J) :=
    ((inf_eq_left.2 hActual).symm.trans (normal G hG).symm).trans_le inf_le_right
  have hSup : c ≤ ⨆ w : N, mem w H ⊓ evalIn H bankEnumeration (Fin.cons w (fixed2 (P := P) A J)) :=
    (le_inf hG hPred).trans (le_iSup_of_le G le_rfl)
  obtain ⟨T,hT⟩ := bvtv_selects_actual_named_witness hM bankEnumeration (fixed2 A J) c hSlots hSup
  have hTmem : c ≤ mem T M := hT.trans inf_le_left
  have hTpred : c ≤ evalIn H bankEnumeration (fixed3 T A J) := hT.trans inf_le_right
  have hP := ((inf_eq_left.2 hTpred).symm.trans
    (normal T (member_ambient_of_station hM hTmem))).trans_le inf_le_right
  exact ⟨T,hTmem,hP.trans inf_le_left,hP.trans inf_le_right⟩

/-- This is the elementary-station part of Shelah §1.14. The
hypothesis on earlier-stage size says exactly that every eligible
antichain already has an actual short indexing relation in the
ambient; it is not an assumption that any of its members is
inside the elementary station. -/
theorem actual_station_deciding_bank_inside {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (D O E J A : N) (c : B)
    (hD : c ≤ mem D M) (hO : c ≤ mem O M) (hE : c ≤ mem E M) (hJ : c ≤ mem J M)
    (hJall : ∀ j : N, c ⊓ mem j J ≤ mem j M) (hA : c ≤ mem A H)
    (hActual : c ≤ sub A E ⊓ (predenseTruth A D O ⊓ antichainTruth A D O))
    (hCard : ∀ W : N, c ≤ mem W H →
      c ≤ sub W E ⊓ (predenseTruth W D O ⊓ antichainTruth W D O) →
        ∃ G : N, c ≤ mem G H ∧ c ≤ bankCoverageTruth W J G ∧ c ≤ bankFunctionTruth W J G) :
    ∃ W G : N, (c ≤ mem W M) ∧ (c ≤ mem G M) ∧
      (c ≤ sub W E ⊓ (predenseTruth W D O ⊓ antichainTruth W D O)) ∧
      ∀ a : N, c ⊓ mem a W ≤ mem a M := by
  obtain ⟨W,hWM,hW⟩ := actual_station_select_deciding_antichain hM hH D O E A c hD hO hE hA hActual
  obtain ⟨G,hG,hC,hF⟩ := hCard W (member_ambient_of_station hM hWM) hW
  obtain ⟨T,hT,hTC,hTF⟩ := actual_station_select_enumeration hM hH W J G c hWM hJ hG hC hF
  exact ⟨W,T,hWM,hT,hW,station_capture_all_actual_indexed_members hM hH W J T c hWM hT hJall hTC hTF⟩

end EastonGround



namespace EastonBV.Name
open Set Order
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- One literal actual set section, not an external list of raw
syntax representatives. -/
def namedSection (R D u : Name B) : Name B :=
  indicator D (fun i => D.weight i ⊓ mem (pair u (D.item i)) R)

theorem namedSection_read (R D u v : Name B) :
    mem v (namedSection R D u) = mem v D ⊓ mem (pair u v) R := by
  change (⨆ i, (D.weight i ⊓ mem (pair u (D.item i)) R) ⊓ beq v (D.item i)) =
    (⨆ i, D.weight i ⊓ beq v (D.item i)) ⊓ mem (pair u v) R
  rw [iSup_inf_eq]
  apply iSup_congr
  intro i
  have hEq := pair_congr (x := u) (x' := u) (y := v) (y' := D.item i)
    (show beq v (D.item i) ≤ beq u u by rw [beq_refl]; exact le_top) le_rfl
  let C := beq v (D.item i)
  have h : C ⊓ mem (pair u v) R = C ⊓ mem (pair u (D.item i)) R :=
    (le_inf inf_le_left ((le_inf (inf_le_left.trans hEq) inf_le_right).trans (mem_congr_item _ _ _))).antisymm
      (le_inf inf_le_left ((le_inf (inf_le_left.trans (hEq.trans (beq_symm _ _).le)) inf_le_right).trans
        (mem_congr_item _ _ _)))
  calc
    (D.weight i ⊓ mem (pair u (D.item i)) R) ⊓ beq v (D.item i)
        = D.weight i ⊓ (beq v (D.item i) ⊓ mem (pair u (D.item i)) R) := by ac_rfl
    _ = D.weight i ⊓ (beq v (D.item i) ⊓ mem (pair u v) R) := congrArg (fun w => D.weight i ⊓ w) h.symm
    _ = (D.weight i ⊓ beq v (D.item i)) ⊓ mem (pair u v) R := by ac_rfl

theorem namedSection_sub (R D u : Name B) : sub (namedSection R D u) D = ⊤ := by
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  exact inf_le_right.trans (inf_le_left.trans (entry_mem D i))

end EastonBV.Name

namespace EastonBV.SetFormula
open Set Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def sectionTest : SetFormula 4 :=
  boolAnd (subsetAt 0 1)
    (boundedAll 1 (boolAnd
      (.impl (.member 0 (0 : Fin 4).succ) (hasNamedPair (2 : Fin 4).succ 0 (3 : Fin 4).succ))
      (.impl (hasNamedPair (2 : Fin 4).succ 0 (3 : Fin 4).succ) (.member 0 (0 : Fin 4).succ))))

def sectionTruth (E D u R : Name B) : B :=
  sub E D ⊓ ⨅ v : Name B, mem v D ⇨
    ((mem v E ⇨ mem (pair u v) R) ⊓ (mem (pair u v) R ⇨ mem v E))

theorem sectionTest_read (E D u R : Name B) :
    eval sectionTest (Fin.cons E (fixed3 D u R)) = sectionTruth E D u R := by
  simp only [sectionTest,sectionTruth,subsetAt_read,eval_boundedAll,eval,eval_boolAnd,hasNamedPair_read,
    fixed3,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl]

theorem sectionTruth_proper (D u R : Name B) :
    sectionTruth (namedSection R D u) D u R = ⊤ := by
  rw [sectionTruth,namedSection_sub,top_inf_eq]
  apply top_unique
  apply le_iInf
  intro v
  rw [top_le_iff,himp_eq_top_iff,namedSection_read]
  apply le_inf
  · apply le_himp_iff.2
    exact inf_le_right.trans inf_le_right
  · apply le_himp_iff.2
    exact le_rfl

theorem sectionTruth_exact (E D u R : Name B) {c : B} (h : c ≤ sectionTruth E D u R)
    (v : Name B) : c ⊓ mem v E = c ⊓ (mem v D ⊓ mem (pair u v) R) := by
  have hD := mem_congr_set (z := v) (h.trans inf_le_left)
  have hK := h.trans (inf_le_right.trans (iInf_le _ v))
  have k : c ⊓ mem v D ≤ (mem v E ⇨ mem (pair u v) R) ⊓ (mem (pair u v) R ⇨ mem v E) :=
    (le_inf (inf_le_left.trans hK) inf_le_right).trans himp_inf_le
  apply le_antisymm
  · have hE := (le_inf
      (le_inf inf_le_left hD) inf_le_right).trans ((inf_le_inf_right _ (k.trans inf_le_left)).trans himp_inf_le)
    exact le_inf inf_le_left (le_inf hD hE)
  · refine le_inf inf_le_left ?_
    exact (le_inf
      ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (k.trans inf_le_right))
      (inf_le_right.trans inf_le_right)).trans himp_inf_le

end EastonBV.SetFormula

namespace EastonBV.BoundedFormula
open EastonBV.SetFormula

def bSection : BoundedFormula 4 :=
  oAnd (.allIn 0 (.member 0 (1 : Fin 4).succ))
    (.allIn 1 (oAnd
      (.impl (.member 0 (0 : Fin 4).succ) (containsPair (2 : Fin 4).succ 0 (3 : Fin 4).succ))
      (.impl (containsPair (2 : Fin 4).succ 0 (3 : Fin 4).succ) (.member 0 (0 : Fin 4).succ))))

theorem bSection_exact : toFormula bSection = sectionTest := rfl

end EastonBV.BoundedFormula

namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- One universal decision incidence bank in an actual station yields
all its individually requested dense test sections there, rather
than requiring every dense request as an independent parameter. -/
theorem stationary_named_section {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (D u R : N) (c : B)
    (hD : c ≤ mem D M) (hu : c ≤ mem u M) (hR : c ≤ mem R M)
    (hSec : c ≤ mem (namedSection R D u) H) :
    ∃ S : N, c ≤ mem S M ∧ ∀ v : N,
      c ⊓ mem v S = c ⊓ (mem v D ⊓ mem (pair u v) R) := by
  have hSlots (i : Fin 3) : c ≤ mem (fixed3 D u R i) M := by
    refine Fin.cases hD (fun j => ?_) i
    exact Fin.cases hu (fun k => Fin.cases hR (fun e => e.elim0) k) j
  have normal (S : N) (hS : c ≤ mem S H) :
      c ⊓ evalIn H sectionTest (Fin.cons S (fixed3 D u R)) =
      c ⊓ sectionTruth S D u R := by
    have hArgs (i : Fin 4) : c ≤ mem (Fin.cons (α := fun _ : Fin 4 => N) S (fixed3 D u R) i) H := by
      refine Fin.cases (motive := fun j : Fin 4 => c ≤ mem (Fin.cons (α := fun _ : Fin 4 => N) S (fixed3 D u R) j) H) ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hS
      · simp only [Fin.cons_succ]
        exact member_ambient_of_station hM (hSlots j)
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bSection _ c hArgs
    rwa [BoundedFormula.bSection_exact,sectionTest_read] at eq
  have hReal : c ≤ evalIn H sectionTest (Fin.cons (namedSection R D u) (fixed3 D u R)) := by
    have he := normal (namedSection R D u) hSec
    rw [sectionTruth_proper,inf_top_eq] at he
    exact he.symm.trans_le inf_le_right
  have hSup : c ≤ ⨆ S : N, mem S H ⊓ evalIn H sectionTest (Fin.cons S (fixed3 D u R)) :=
    (le_inf hSec hReal).trans (le_iSup_of_le (namedSection R D u) le_rfl)
  obtain ⟨S,hS⟩ := bvtv_selects_actual_named_witness hM sectionTest (fixed3 D u R) c hSlots hSup
  have hin : c ≤ mem S M := hS.trans inf_le_left
  have hTest := hS.trans inf_le_right
  have hTruth := ((inf_eq_left.2 hTest).symm.trans (normal S (member_ambient_of_station hM hin))).trans_le inf_le_right
  exact ⟨S,hin,sectionTruth_exact S D u R hTruth⟩

end EastonGround


namespace EastonGround
open Set Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- The selected station bank provides an actual stronger
earlier-named condition and an actual deciding member in the same
station. This first-order test is evaluated in the real earlier
condition domain and order, with no assumed fixed ground witness. -/
theorem station_predense_member_actual (D O E W M x : N) (p : P)
    (hx : condition p ≤ mem x D)
    (hS : condition p ≤ sub W E) (hPred : condition p ≤ predenseTruth W D O)
    (hIn : ∀ a : N, condition p ⊓ mem a W ≤ mem a M) :
    ∃ q ≤ p, ∃ a r : N, condition q ≤ mem a M ∧ condition q ≤ mem a E ∧
      condition q ≤ mem r D ∧ condition q ≤ mem (pair r x) O ∧ condition q ≤ mem (pair r a) O := by
  have h1 := hPred.trans (iInf_le _ x)
  have h2 : condition p ≤ ⨆ a : N, mem a W ⊓
      ⨆ r : N, mem r D ⊓ (mem (pair r x) O ⊓ mem (pair r a) O) :=
    (le_inf h1 hx).trans himp_inf_le
  obtain ⟨q,hq,a,ha⟩ := condition_choose h2
  obtain ⟨s,hs,r,hr⟩ := condition_choose (ha.trans inf_le_right)
  have hp := condition_mono (hs.trans hq)
  have haW := (condition_mono hs).trans (ha.trans inf_le_left)
  exact ⟨s,hs.trans hq,a,r,(le_inf hp haW).trans (hIn a),
    (le_inf (hp.trans hS) haW).trans (mem_congr_set (z := a) le_rfl),
      hr.trans inf_le_left,hr.trans (inf_le_right.trans inf_le_left),hr.trans (inf_le_right.trans inf_le_right)⟩

end EastonGround



namespace EastonGround
open Set Order Ordinal EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem station_ordinal_members_below {r : Ordinal.{u}} (M d : N) (c : B)
    (ant : Antitone (fun v : r.ToType => mem (check (ordLabel r v)) M))
    (hd : c ≤ mem d M) (hr : c ≤ mem d (check (ordPreset r))) (i : N) :
    c ⊓ mem i d ≤ mem i M := by
  have cov : c ≤ ⨆ x : r.ToType, beq d (check (ordLabel r x)) := by
    rw [check_ordPreset] at hr
    change c ≤ ⨆ x : r.ToType, (⊤ : B) ⊓ beq d (check (ordLabel r x)) at hr
    simpa only [top_inf_eq] using hr
  have hh : c ⊓ mem i d ≤ ⨆ x : r.ToType, (c ⊓ mem i d) ⊓ beq d (check (ordLabel r x)) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (inf_le_left.trans cov)
  apply hh.trans
  apply iSup_le
  intro x
  let t := (c ⊓ mem i d) ⊓ beq d (check (ordLabel r x))
  have ht : t ≤ c := inf_le_left.trans inf_le_left
  have hEq : t ≤ beq d (check (ordLabel r x)) := inf_le_right
  have hA : t ≤ mem (check (ordLabel r x)) M := (le_inf hEq (ht.trans hd)).trans (mem_congr_item _ _ _)
  have hI : t ≤ mem i (check (ordLabel r x)) :=
    (le_inf hEq (inf_le_left.trans inf_le_right)).trans (mem_congr_set (z := i)
      (by rw [beq_iff]; exact inf_le_left))
  have hjSub : (⊤ : B) ≤ sub (check (ordLabel r x)) (check (ordPreset r)) := (ordinal_label_sub r x).ge
  have hout := mem_congr_set (z := i) hjSub
  rw [top_inf_eq] at hout
  have hJ := hI.trans hout
  rw [check_ordPreset] at hJ
  change t ≤ ⨆ y : r.ToType, (⊤ : B) ⊓ beq i (check (ordLabel r y)) at hJ
  simp only [top_inf_eq] at hJ
  have htCov : t ≤ ⨆ y : r.ToType, t ⊓ beq i (check (ordLabel r y)) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hJ
  apply htCov.trans
  apply iSup_le
  intro y
  have hMxy : t ⊓ beq i (check (ordLabel r y)) ≤ mem (check (ordLabel r y)) (check (ordLabel r x)) :=
    (le_inf inf_le_right (inf_le_left.trans hI)).trans (mem_congr_item _ _ _)
  classical
  rw [check_ordLabel_mem_exact] at hMxy
  by_cases h : y < x
  · exact (le_inf (inf_le_right.trans (beq_symm _ _).le)
      (inf_le_left.trans (hA.trans (ant h.le)))).trans (mem_congr_item _ _ _)
  · rw [ite_eq_right h] at hMxy
    exact hMxy.trans bot_le

end EastonGround


namespace EastonGround
open Set Cardinal Order
variable {V G : Type u} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]

/-- Give every sparse raw condition its own ordinal label strictly
above every physical vertex it mentions.  The construction does not
use a generic or try to code a new graph by a ground label. -/
theorem ordinal_codes_above_support (e : G ↪ V) (S : G → Set V)
    (hHead : ∀ v : V, #(Iio v) < Order.cof V)
    (hSmall : ∀ g, #(S g) < Order.cof V) :
    ∃ an : G ↪ V, ∀ g v, v ∈ S g → v < an g := by
  classical
  have base : ∀ v : V, ∃ q : V, ∀ g, e g = v → ∀ x ∈ S g, x ≤ q := by
    intro v
    by_cases he : ∃ g, e g = v
    · obtain ⟨g,hg⟩ := he
      obtain ⟨b,hb⟩ : BddAbove (S g) :=
        BddAbove.of_not_isCofinal (fun hc => (hSmall g).not_ge (cof_le hc))
      exact ⟨b,fun g' hh x hx => hb (e.injective (hh.trans hg.symm) ▸ hx)⟩
    · exact ⟨v,fun g h => False.elim (he ⟨g,h⟩)⟩
  choose b hb using base
  have up (v : V) (f : ∀ w : V, w < v → V) :
      ∃ q : V, b v < q ∧ ∀ w (hw : w < v), f w hw < q := by
    let I := Iio v
    let L := range (fun i : I => f i.val i.property)
    obtain ⟨a,ha⟩ : BddAbove L :=
      BddAbove.of_not_isCofinal (fun hc => (mk_range_le.trans_lt (hHead v)).not_ge (cof_le hc))
    obtain ⟨q,hq⟩ := exists_gt (max a (b v))
    exact ⟨q,(le_max_right _ _).trans_lt hq,fun w hw =>
      (ha (show f w hw ∈ L from ⟨⟨w,hw⟩,rfl⟩)).trans_lt ((le_max_left _ _).trans_lt hq)⟩
  let f : V → V := wellFounded_lt.fix (fun v F => Classical.choose (up v F))
  have heq (v : V) : f v = Classical.choose (up v (fun w _ => f w)) := WellFounded.fix_eq _ _ _
  have hm (v : V) : b v < f v ∧ ∀ w, w < v → f w < f v := by
    rw [heq v]
    exact Classical.choose_spec (up v (fun w _ => f w))
  let F : V ↪ V := ⟨f,(show StrictMono f from fun _ _ h => (hm _).2 _ h).injective⟩
  exact ⟨e.trans F,fun g x hx => (hb (e g) g rfl x hx).trans_lt ((hm (e g)).1)⟩

end EastonGround

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV ShelahActual
variable {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "G" => FirstGraph V ν

theorem firstGraph_ordinal_codes_above_vertices (hν : ν.IsRegular) (hAt : (2 : Cardinal) ^ ν = succ ν) :
    ∃ an : G ↪ V, ∀ g v, v ∈ g.vertices → v < an g := by
  have hτ := isRegular_succ hν.aleph0_le
  have : Nonempty V := mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (zero_lt_one.trans_le (one_lt_aleph0.trans_le hτ.aleph0_le).le).ne')
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hτ]
    exact one_lt_aleph0.trans_le hτ.aleph0_le))
  have he : #G ≤ #V := (firstGraph_card_le hν hAt).trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 he
  exact ordinal_codes_above_support e (fun g => g.vertices)
    (fun v => (DeltaCount.stage_initial_small v).trans_eq (DeltaCount.stage_cof hτ).symm)
    (fun g => (g.small.trans (lt_succ ν)).trans_eq (DeltaCount.stage_cof hτ).symm)

end LockedRows


namespace EastonGround
open Set Order
variable {P G V : Type u} [Preorder P] [Preorder G] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P

/-- Greedy internal antichain over a well-ordered old alphabet. The
eligibility bits are actual names and may differ from one prep extension
to another; this is not a greedy choice of ground eligibility. -/
noncomputable def greedyEarlierAntichain (code : G → V) (E : G → B) : G → B :=
  (InvImage.wf code wellFounded_lt).fix
    (fun g f => E g ⊓ ⨅ h : {h : G // code h < code g ∧ SparseNames.Compatible h g},
      (f h.val h.property.1)ᶜ)

theorem greedyEarlierAntichain_step (code : G → V) (E : G → B) (g : G) :
    greedyEarlierAntichain code E g = E g ⊓
      ⨅ h : {h : G // code h < code g ∧ SparseNames.Compatible h g},
        (greedyEarlierAntichain code E h.val)ᶜ := by
  unfold greedyEarlierAntichain
  exact WellFounded.fix_eq _ _ _

theorem greedyEarlierAntichain_le (code : G → V) (E : G → B) (g : G) :
    greedyEarlierAntichain code E g ≤ E g :=
  (greedyEarlierAntichain_step code E g).le.trans inf_le_left

theorem earlierCompat_symm {a b : G} (h : SparseNames.Compatible a b) :
    SparseNames.Compatible b a := by
  obtain ⟨c,ha,hb⟩ := h
  exact ⟨c,hb,ha⟩

theorem greedyEarlierAntichain_disjoint (code : G ↪ V) (E : G → B)
    {g h : G} (hne : g ≠ h) (hC : SparseNames.Compatible g h) :
    Disjoint (greedyEarlierAntichain code E g) (greedyEarlierAntichain code E h) := by
  let A : G → B := greedyEarlierAntichain code E
  change Disjoint (A g) (A h)
  have early {x y : G} (hlt : code x < code y) (hC' : SparseNames.Compatible x y) :
      A y ≤ (A x)ᶜ := by
    let I := {k : G // code k < code y ∧ SparseNames.Compatible k y}
    let i : I := ⟨x,hlt,hC'⟩
    have hh : A y = E y ⊓ ⨅ k : I, (A k.val)ᶜ := greedyEarlierAntichain_step code E y
    rw [hh]
    exact inf_le_right.trans (iInf_le (fun k : I => (A k.val)ᶜ) i)
  rcases lt_or_gt_of_ne (fun eq => hne (code.injective eq)) with hh | hh
  · exact (le_compl_iff_disjoint_right.1 (early hh hC)).symm
  · exact le_compl_iff_disjoint_right.1 (early hh (earlierCompat_symm hC))

theorem greedyEarlierAntichain_cover_eligible (code : G → V) (E : G → B) (g : G) :
    E g ≤ ⨆ h : {h : G // SparseNames.Compatible h g}, greedyEarlierAntichain code E h.val := by
  let I := {h : G // code h < code g ∧ SparseNames.Compatible h g}
  let A := greedyEarlierAntichain code E
  let C : B := ⨅ h : I, (A h.val)ᶜ
  have he : E g = (E g ⊓ C) ⊔ (E g ⊓ Cᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  have hg : E g ⊓ C = A g := (greedyEarlierAntichain_step code E g).symm
  rw [he,hg]
  apply sup_le
  · exact le_iSup_of_le (⟨g,⟨g,le_rfl,le_rfl⟩⟩ : {h : G // SparseNames.Compatible h g}) le_rfl
  · apply inf_le_right.trans
    unfold C
    rw [compl_iInf]
    simp only [compl_compl]
    apply iSup_le
    intro h
    exact le_iSup_of_le (⟨h.val,h.property.2⟩ : {h : G // SparseNames.Compatible h g}) le_rfl

theorem greedyEarlierAntichain_predense (code : G → V) (E : G → B)
    (hD : ∀ g : G, (⨆ h : {h : G // h ≤ g}, E h.val) = ⊤) (g : G) :
    (⨆ h : {h : G // SparseNames.Compatible h g}, greedyEarlierAntichain code E h.val) = ⊤ := by
  apply top_unique
  rw [← hD g]
  apply iSup_le
  intro h
  apply (greedyEarlierAntichain_cover_eligible code E h.val).trans
  apply iSup_le
  intro k
  obtain ⟨z,hz,hz'⟩ := k.property
  exact le_iSup_of_le (⟨k.val,⟨z,hz,hz'.trans h.property⟩⟩ : {k : G // SparseNames.Compatible k g}) le_rfl

end EastonGround


namespace EastonBV.SetFormula
open Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem eval_context_cons {n : ℕ} (f : SetFormula (n+1)) (x : Fin n → Name B) (v w : Name B) :
    beq v w ⊓ eval f (Fin.cons v x) = beq v w ⊓ eval f (Fin.cons w x) := by
  apply eval_context
  intro i
  refine Fin.cases (motive := fun i : Fin (n+1) =>
    beq v w ≤ beq (Fin.cons (α := fun _ : Fin (n+1) => Name B) v x i)
      (Fin.cons (α := fun _ : Fin (n+1) => Name B) w x i)) ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (le_refl (beq v w))
  · simp only [Fin.cons_succ,beq_refl,le_top]

/-- A bounded semantic quantifier over a proper name can be checked
on its own weighted entries, with their exact weights. This is not
an external unweighted enumeration of the interpreted set. -/
theorem eval_boundedAll_entries {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) (x : Fin n → Name B) :
    eval (boundedAll i f) x =
      ⨅ j : (x i).idx, (x i).weight j ⇨ eval f (Fin.cons ((x i).item j) x) := by
  rw [eval_boundedAll]
  apply le_antisymm
  · apply le_iInf
    intro j
    apply le_himp_iff.2
    exact (le_inf (inf_le_left.trans (iInf_le _ ((x i).item j))) (inf_le_right.trans (entry_mem _ j))).trans
      himp_inf_le
  · apply le_iInf
    intro v
    apply le_himp_iff.2
    change (_ ⊓ ⨆ j : (x i).idx, (x i).weight j ⊓ beq v ((x i).item j)) ≤ eval f (Fin.cons v x)
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    let T := (⨅ j : (x i).idx, (x i).weight j ⇨ eval f (Fin.cons ((x i).item j) x)) ⊓
      ((x i).weight j ⊓ beq v ((x i).item j))
    have ht : T ≤ eval f (Fin.cons ((x i).item j) x) :=
      (le_inf (inf_le_left.trans (iInf_le _ j)) (inf_le_right.trans inf_le_left)).trans himp_inf_le
    exact (le_inf (inf_le_right.trans inf_le_right) ht).trans
      ((eval_context_cons f x v ((x i).item j)).symm.trans_le inf_le_right)

theorem eval_boundedSome_entries {n : ℕ} (i : Fin n) (f : SetFormula (n+1)) (x : Fin n → Name B) :
    eval (boundedSome i f) x =
      ⨆ j : (x i).idx, (x i).weight j ⊓ eval f (Fin.cons ((x i).item j) x) := by
  rw [eval_boundedSome]
  apply le_antisymm
  · apply iSup_le
    intro v
    change ((⨆ j : (x i).idx, (x i).weight j ⊓ beq v ((x i).item j)) ⊓ _) ≤ _
    rw [iSup_inf_eq]
    apply iSup_le
    intro j
    apply le_iSup_of_le j
    apply le_inf (inf_le_left.trans inf_le_left)
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      ((eval_context_cons f x v ((x i).item j)).trans_le inf_le_right)
  · apply iSup_le
    intro j
    apply le_iSup_of_le ((x i).item j)
    exact inf_le_inf_right _ (entry_mem _ j)

end EastonBV.SetFormula


namespace EastonBV.SetFormula
open Order EastonBV.Name
variable {B : Type u} [CompleteBooleanAlgebra B]

def ordinalSubsetLookup : SetFormula 3 := boolAnd (.member 0 2) (subsetAt 1 0)

theorem ordinalSubsetLookup_read (b A J : Name B) :
    eval ordinalSubsetLookup (fixed3 b A J) = mem b J ⊓ sub A b := by
  simp only [ordinalSubsetLookup,eval_boolAnd,eval,subsetAt_read,fixed3,
    Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl]

end EastonBV.SetFormula

namespace EastonBV.BoundedFormula
open EastonBV.SetFormula

def bOrdinalSubsetLookup : BoundedFormula 3 := oAnd (.member 0 2) (.allIn 1 (.member 0 (0 : Fin 3).succ))

theorem bOrdinalSubsetLookup_exact :
    toFormula bOrdinalSubsetLookup = ordinalSubsetLookup := rfl

end EastonBV.BoundedFormula

namespace EastonGround
open Set Order Ordinal EastonBV EastonBV.Name EastonBV.SetFormula
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Once the actual bank is named by its ordinal codes, no separate
internal short-enumeration selection is necessary. The existence
of an ordinal bound itself transfers by the two-parameter bounded
formula. -/
theorem station_capture_bounded_ordinal_bank {H M : N} (hM : BVTV (P := P) H M)
    (hH : NamedTransitive H) (r : Ordinal.{u}) (A : N) (c : B)
    (hA : c ≤ mem A M) (hJ : c ≤ mem (check (ordPreset r)) M)
    (ant : Antitone (fun v : r.ToType => mem (check (ordLabel r v)) M))
    (b : r.ToType) (hb : c ≤ sub A (check (ordLabel r b))) :
    ∀ a : N, c ⊓ mem a A ≤ mem a M := by
  let J : N := check (ordPreset r)
  have hSlots : ∀ i : Fin 2, c ≤ mem (fixed2 (P := P) A J i) M := by
    intro i
    refine Fin.cases (motive := fun j : Fin 2 => c ≤ mem (fixed2 (P := P) A J j) M)
      ?_ (fun j => ?_) i
    · exact hA
    · refine Fin.cases (motive := fun j : Fin 1 => c ≤ mem (fixed2 (P := P) A J j.succ) M)
        ?_ (fun j => j.elim0) j
      exact hJ
  have normal (d : N) (hd : c ≤ mem d H) :
      c ⊓ evalIn H ordinalSubsetLookup (Fin.cons d (fixed2 (P := P) A J)) =
        c ⊓ (mem d J ⊓ sub A d) := by
    have hArgs (i : Fin 3) : c ≤ mem (Fin.cons (α := fun _ : Fin 3 => N) d (fixed2 (P := P) A J) i) H := by
      refine Fin.cases (motive := fun j : Fin 3 => c ≤ mem (Fin.cons (α := fun _ : Fin 3 => N) d (fixed2 (P := P) A J) j) H)
        ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hd
      · simp only [Fin.cons_succ]
        exact member_ambient_of_station hM (hSlots j)
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bOrdinalSubsetLookup _ c hArgs
    rw [BoundedFormula.bOrdinalSubsetLookup_exact] at eq
    change _ = c ⊓ eval ordinalSubsetLookup (fixed3 d A J) at eq
    rwa [ordinalSubsetLookup_read] at eq
  have hbJ : c ≤ mem (check (ordLabel r b) : N) J := by
    change c ≤ mem (check (ordLabel r b) : N) (check (ordPreset r))
    have hm : ordLabel r b ∈ ordPreset r := ordPreset_mem_of_lt b.toOrd.property
    rw [check_mem_exact,ite_eq_left hm]
    exact le_top
  have hbH : c ≤ mem (check (ordLabel r b) : N) H :=
    (le_inf (member_ambient_of_station hM hJ) hbJ).trans (hH J (check (ordLabel r b)))
  have hB := normal (check (ordLabel r b)) hbH
  rw [inf_eq_left.2 (le_inf hbJ hb)] at hB
  have hE := hB.ge.trans inf_le_right
  have hSup : c ≤ ⨆ d : N, mem d H ⊓ evalIn H ordinalSubsetLookup (Fin.cons d (fixed2 (P := P) A J)) :=
    (le_inf hbH hE).trans (le_iSup_of_le (check (ordLabel r b)) le_rfl)
  obtain ⟨d,hd⟩ := bvtv_selects_actual_named_witness hM ordinalSubsetLookup (fixed2 (P := P) A J) c hSlots hSup
  have hdM := hd.trans inf_le_left
  have hTest := hd.trans inf_le_right
  have hRead := ((inf_eq_left.2 hTest).symm.trans (normal d (member_ambient_of_station hM hdM))).trans_le inf_le_right
  intro a
  exact (le_inf inf_le_left (mem_congr_set (z := a) (hRead.trans inf_le_right))).trans
    (station_ordinal_members_below M d c ant hdM (hRead.trans inf_le_left) a)

end EastonGround



namespace EastonGround
open Set Order Ordinal EastonBV EastonBV.Name EastonBV.SetFormula
variable {P G V : Type u} [Preorder P] [Preorder G] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P
local notation "N" => Name B

def checkedEarlierDomain (F : G → PSet.{u}) : N :=
  .sup G (fun g => check (F g)) (fun _ => ⊤)

def earlierMaskName (F : G → PSet.{u}) (A : G → B) : N :=
  .sup G (fun g => check (F g)) A

noncomputable def checkedEarlierOrder (F : G → PSet.{u}) : N :=
  graphMatrix F (fun a b => by classical exact if a ≤ b then ⊤ else ⊥)

omit [Preorder G] in
theorem earlierMaskName_read (F : G → PSet.{u})
    (hF : ∀ a b, PSet.Equiv (F a) (F b) → a = b) (A : G → B) (a : G) :
    mem (check (F a)) (earlierMaskName F A) = A a :=
  ground_indicator_read F hF A a

end EastonGround

namespace EastonGround
open Order
variable {P G : Type u} [Preorder P] [Preorder G]

theorem productGate_complete (D : PosetRO (P × G)) {p : P} {g : G}
    (h : condition p ≤ productGate D g) : (p,g) ∈ roSet D := by
  apply (regularize_roSet D (p,g)).1
  intro u hu
  obtain ⟨r,hr,hD⟩ := (productGate_exact D g p).1 h u.1 hu.1
  exact ⟨(r,u.2),⟨hr,le_rfl⟩,(D : LowerSet (P × G)).lower (show (r,u.2) ≤ (r,g) from ⟨le_rfl,hu.2⟩) hD⟩

theorem actualDecisionGate_predenseValues (D : PosetRO (P × G)) (g : G) :
    (⨆ h : {h : G // h ≤ g}, actualDecisionGate D h.val) = ⊤ := actualDecisionGate_dense D g

theorem choose_actual_gate_sign (D : PosetRO (P × G)) (g : G) (p : P)
    (h : condition p ≤ productGate D g ⊔ productGate Dᶜ g) :
    ∃ q ≤ p, condition q ≤ productGate D g ∨ condition q ≤ productGate Dᶜ g := by
  classical
  let K (t : ULift.{u} Bool) : PosetRO P := if t.down = true then productGate D g else productGate Dᶜ g
  have hh : condition p ≤ ⨆ t : ULift.{u} Bool, K t := h.trans (sup_le
    (le_iSup_of_le (ULift.up true) (by simp [K]))
    (le_iSup_of_le (ULift.up false) (by simp [K])))
  obtain ⟨q,hq,t,ht⟩ := condition_choose hh
  refine ⟨q,hq,?_⟩
  by_cases b : t.down = true
  · exact Or.inl (by simpa only [K,ite_eq_left b] using ht)
  · exact Or.inr (by simpa only [K,ite_eq_right b] using ht)

end EastonGround

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem firstGraphMerge_both (hν : ν.IsRegular) (g h : G)
    (hAgree : ∀ x ∈ g.vertices ∩ h.vertices, ∀ y ∈ g.vertices ∩ h.vertices,
      (g.edge x y ↔ h.edge x y)) :
    firstGraphMerge hν g h ≤ g ∧ firstGraphMerge hν g h ≤ h := by
  refine ⟨⟨fun _ e => Or.inl e,?_⟩,⟨fun _ e => Or.inr e,?_⟩⟩
  · intro x hx y hy
    constructor
    · rintro (e | e)
      · exact e
      · exact (hAgree x ⟨hx,(h.supported e).1⟩ y ⟨hy,(h.supported e).2⟩).2 e
    · exact Or.inl
  · intro x hx y hy
    constructor
    · rintro (e | e)
      · exact (hAgree x ⟨(g.supported e).1,hx⟩ y ⟨(g.supported e).2,hy⟩).1 e
      · exact e
    · exact Or.inr

noncomputable def firstGraphDecidingAntichain (R : PosetRO (Q × G)) (code : G ↪ V) : N :=
  earlierMaskName (L ∘ code) (greedyEarlierAntichain code (actualDecisionGate R))

/-- The first earlier graph forcing permits a genuine pure step at
the original elementary-station height. The actual weighted bank
name may be included as one station parameter, or read there from
a uniform name of many such banks. No fake ground sign is used. -/
theorem firstGraph_pure_named_decision_at_station (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (owner : Rows) (base : V)
    {H : N} (hH : NamedTransitive H) (M : ActualStation H) (δ : V)
    (code : G ↪ V) (hc : ∀ g v, v ∈ g.vertices → v < code g)
    (R : PosetRO (Q × G)) (p : Q) (g : G)
    (hg : ∀ v ∈ g.vertices, v < δ)
    (hδ : condition p ≤ beq M.top (check (L δ)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) M.hull)
    (hA : condition p ≤ mem (firstGraphDecidingAntichain R code) M.hull) :
    ∃ q ≤ p, ∃ h ≤ g, (∀ v ∈ h.vertices, v < δ) ∧
      ((q,h) ∈ roSet R ∨ (q,h) ∈ roSet Rᶜ) := by
  classical
  let E := actualDecisionGate R
  let A := greedyEarlierAntichain code E
  let W := firstGraphDecidingAntichain R code
  have hν' := isRegular_succ hν.aleph0_le
  have : Nonempty V := ⟨base⟩
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hν']
    exact one_lt_aleph0.trans_le hν'.aleph0_le))
  have hProtect : Protects Q V ν := coherent_preparation_middle_protection_gch hν hGCH
  obtain ⟨q,hq,b,hb⟩ := named_antichain_bounded_by_alphabet hProtect
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i))
    (coherent_firstGraph_named_compare hν hων hGCH owner base) code code.injective A p base
    (fun a b hab hComp =>
      ((inf_le_right : condition p ⊓ (A a ⊓ A b) ≤ A a ⊓ A b)).trans
        (disjoint_iff_inf_le.1 (greedyEarlierAntichain_disjoint code E hab hComp)))
  obtain ⟨c,hc'⟩ := exists_gt b
  have hqA := (condition_mono hq).trans hA
  have hqJ := (condition_mono hq).trans hJ
  have hSub : condition q ≤ sub W (check (L c)) := by
    apply le_iInf
    intro k
    apply le_himp_iff.2
    change condition q ⊓ A k ≤ mem (check (L (code k)) : N) (check (L c))
    rw [check_ordLabel_mem_exact]
    by_cases hlt : code k < c
    · rw [ite_eq_left hlt]
      exact le_top
    · rw [ite_eq_right hlt]
      exact (le_inf (inf_le_right : condition q ⊓ A k ≤ A k)
        (inf_le_left.trans (hb k (hc'.trans_le (le_of_not_gt hlt))))).trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  have hAnt : Antitone (fun j : V => mem (check (L j)) M.hull) := by
    intro x y hxy
    change ordinalTrace L M.hull y ≤ ordinalTrace L M.hull x
    rw [← M.trace x,← M.trace y]
    exact ordinal_name_antitone (succ ν).ord M.top M.ordinal hxy
  have hCap := station_capture_bounded_ordinal_bank M.elementary hH (succ ν).ord W (condition q)
    hqA hqJ hAnt c hSub
  have pred := greedyEarlierAntichain_predense code E (actualDecisionGate_predenseValues R) g
  obtain ⟨s,hs,a,ha⟩ := condition_choose (D := fun a : {a : G // SparseNames.Compatible a g} => A a.val)
    (pred.symm ▸ (le_top : condition q ≤ ⊤))
  have hsA : condition s ≤ mem (check (L (code a.val))) W := by
    change condition s ≤ mem (check ((L ∘ code) a.val)) (earlierMaskName (L ∘ code) A)
    exact ha.trans (earlierMaskName_read (P := Q) (L ∘ code)
      (fun i j eq => code.injective (ordLabel_inj _ _ _ eq)) A a.val).ge
  have hsM : condition s ≤ mem (check (L (code a.val))) M.hull :=
    (le_inf (condition_mono hs) hsA).trans (hCap _)
  have hsδ := (condition_mono (hs.trans hq)).trans hδ
  have hslt : code a.val < δ := by
    by_contra! hn
    have hSub' : condition s ≤ sub M.top (check (L δ)) :=
      hsδ.trans (by rw [beq_iff]; exact inf_le_left)
    have hh := (le_inf (le_refl (condition s)) (hsM.trans (M.trace (code a.val)).ge)).trans
      (mem_congr_set (z := check (L (code a.val))) hSub')
    rw [check_ordLabel_mem_exact,ite_eq_right (not_lt_of_ge hn)] at hh
    exact roSet_bot s ((condition_le_iff _ _).1 hh)
  have hAv : ∀ v ∈ a.val.vertices, v < δ := fun v hv => (hc _ v hv).trans hslt
  let h := firstGraphMerge hν a.val g
  obtain ⟨t,hta,htg⟩ := a.property
  have hAgree : ∀ x ∈ a.val.vertices ∩ g.vertices, ∀ y ∈ a.val.vertices ∩ g.vertices,
      (a.val.edge x y ↔ g.edge x y) := fun x hx y hy =>
    (graph_edge_iff hta hx.1 hy.1).symm.trans (graph_edge_iff htg hx.2 hy.2)
  obtain ⟨hmA,hmG⟩ : h ≤ a.val ∧ h ≤ g := by
    change firstGraphMerge hν a.val g ≤ a.val ∧ firstGraphMerge hν a.val g ≤ g
    exact firstGraphMerge_both hν a.val g hAgree
  have hh : ∀ v ∈ h.vertices, v < δ := by
    intro v hv
    rcases (show v ∈ a.val.vertices ∪ g.vertices from hv) with ha' | hg'
    · exact hAv v ha'
    · exact hg v hg'
  have hsE : condition s ≤ productGate R a.val ⊔ productGate Rᶜ a.val :=
    ha.trans (greedyEarlierAntichain_le code E a.val)
  obtain ⟨s',hs',hj⟩ := choose_actual_gate_sign R a.val s hsE
  refine ⟨s',hs'.trans (hs.trans hq),h,hmG,hh,?_⟩
  rcases hj with hp | hn
  · exact Or.inl ((R : LowerSet (Q × G)).lower (show (s',h) ≤ (s',a.val) from ⟨le_rfl,hmA⟩)
      (productGate_complete R hp))
  · exact Or.inr (((Rᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower
      (show (s',h) ≤ (s',a.val) from ⟨le_rfl,hmA⟩) (productGate_complete Rᶜ hn))

end LockedRows



namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

abbrev PureFirstGraph (δ : V) := {g : G // ∀ v ∈ g.vertices, v < δ}

theorem pureFirstGraph_closed (hν : ν.IsRegular) (δ : V) :
    SparseSpectrum.ClosedBelow ν (PureFirstGraph δ) := by
  intro o ho p hp
  have hI : #(o.ToType) < ν := (mk_toType o).trans_lt ho
  let F (i : o.ToType) := (p i).val
  let g := graphUnion hν hI F
  have hg : ∀ v ∈ g.vertices, v < δ := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.1 (show v ∈ ⋃ i, (F i).vertices from hv)
    exact (p i).property v hi
  refine ⟨⟨g,hg⟩,fun i => graphUnion_stronger hν hI F (fun j k => ?_) i⟩
  exact ⟨max j k,hp (le_max_left j k),hp (le_max_right j k)⟩

theorem actualPureFirstProduct_closed (hν : ν.IsRegular) (δ : V) :
    SparseSpectrum.ClosedBelow ν (Q × PureFirstGraph δ) := by
  intro o ho p hp
  obtain ⟨q,hq⟩ := coherent_rows_closed_short hν o ho (fun i => (p i).1) (fun _ _ h => (hp h).1)
  obtain ⟨g,hg⟩ := pureFirstGraph_closed hν δ o ho (fun i => (p i).2) (fun _ _ h => (hp h).2)
  exact ⟨(q,g),fun i => ⟨hq i,hg i⟩⟩

theorem firstGraph_pure_short_named_decisions_at_station {I : Type u}
    (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (owner : Rows) (base : V)
    {H : N} (hH : NamedTransitive H) (M : ActualStation H) (δ : V)
    (code : G ↪ V) (hc : ∀ g v, v ∈ g.vertices → v < code g)
    (R : I → PosetRO (Q × G)) (hI : #I < ν) (p : Q) (g : G)
    (hg : ∀ v ∈ g.vertices, v < δ)
    (hδ : condition p ≤ beq M.top (check (L δ)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) M.hull)
    (hA : ∀ i, condition p ≤ mem (firstGraphDecidingAntichain (R i) code) M.hull) :
    ∃ q ≤ p, ∃ h ≤ g, (∀ v ∈ h.vertices, v < δ) ∧
      ∀ i, ((q,h) ∈ roSet (R i) ∨ (q,h) ∈ roSet (R i)ᶜ) := by
  let z₀ : Q × PureFirstGraph δ := (p,⟨g,hg⟩)
  let T := Iic z₀
  let D (i : I) (t : T) : Prop :=
    (t.val.1,t.val.2.val) ∈ roSet (R i) ∨ (t.val.1,t.val.2.val) ∈ roSet (R i)ᶜ
  have hClosed := ShelahDensity.below_closed (actualPureFirstProduct_closed (Rows := Rows) hν δ) z₀
  have hd (i : I) (t : T) : ∃ u ≤ t, D i u := by
    have ht := condition_mono t.property.1
    obtain ⟨q,hq,h,hh,hPure,hS⟩ :=
      firstGraph_pure_named_decision_at_station hν hων hGCH owner base hH M δ code hc (R i)
        t.val.1 t.val.2.val t.val.2.property (ht.trans hδ) (ht.trans hJ) (ht.trans (hA i))
    have hLower : (q,(⟨h,hPure⟩ : PureFirstGraph δ)) ≤ t.val := ⟨hq,hh⟩
    exact ⟨⟨(q,⟨h,hPure⟩),hLower.trans t.property⟩,hLower,hS⟩
  have hop : ∀ i {t u : T}, u ≤ t → D i t → D i u := by
    intro i t u h
    have h' : (u.val.1,u.val.2.val) ≤ (t.val.1,t.val.2.val) := ⟨h.1,h.2⟩
    rintro (hR | hR)
    · exact Or.inl (((R i) : LowerSet (Q × G)).lower h' hR)
    · exact Or.inr ((((R i)ᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower h' hR)
  obtain ⟨z,hz,hD⟩ := meet_small_dense hClosed hI D hd hop (⟨z₀,(by change z₀ ≤ z₀; exact le_rfl)⟩ : T)
  exact ⟨z.val.1,z.property.1,z.val.2.val,z.property.2,z.val.2.property,hD⟩

end LockedRows


namespace EastonGround
open Order
variable {P G I : Type u} [Preorder P] [Preorder G]

noncomputable def actualPartitionGate (D : I → PosetRO (P × G)) (g : G) : PosetRO P :=
  ⨆ i, productGate (D i) g

theorem actualPartitionGate_dense (D : I → PosetRO (P × G))
    (hD : (⨆ i, D i) = ⊤) (g : G) :
    (⨆ h : {h : G // h ≤ g}, actualPartitionGate D h.val) = ⊤ := by
  apply eq_top_of_all_roSet
  intro p
  apply (roSet_iSup _ _).2
  intro q hq
  have hh : condition (q,g) ≤ ⨆ i, D i := hD.symm ▸ le_top
  obtain ⟨s,hs,i,hi⟩ := condition_choose hh
  have h := productGate_pos (D i) ((condition_le_iff _ _).1 hi)
  have hsF := h.trans (le_iSup (fun i => productGate (D i) s.2) i)
  exact ⟨s.1,hs.1,⟨s.2,hs.2⟩,(condition_le_iff _ _).1 hsF⟩

end EastonGround

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

variable {I : Type u}

noncomputable def firstGraphPartitionAntichain (R : I → PosetRO (Q × G)) (code : G ↪ V) : N :=
  earlierMaskName (L ∘ code) (greedyEarlierAntichain code (actualPartitionGate R))

/-- The first earlier graph forcing permits a genuine pure step at
the original elementary-station height. The actual weighted bank
name may be included as one station parameter, or read there from
a uniform name of many such banks. No fake ground sign is used. -/
theorem firstGraph_pure_named_partition_at_station (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (owner : Rows) (base : V)
    {H : N} (hH : NamedTransitive H) (M : ActualStation H) (δ : V)
    (code : G ↪ V) (hc : ∀ g v, v ∈ g.vertices → v < code g)
    (R : I → PosetRO (Q × G)) (hR : (⨆ i, R i) = ⊤) (p : Q) (g : G)
    (hg : ∀ v ∈ g.vertices, v < δ)
    (hδ : condition p ≤ beq M.top (check (L δ)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) M.hull)
    (hA : condition p ≤ mem (firstGraphPartitionAntichain R code) M.hull) :
    ∃ q ≤ p, ∃ h ≤ g, (∀ v ∈ h.vertices, v < δ) ∧
      ∃ i, (q,h) ∈ roSet (R i) := by
  classical
  let E := actualPartitionGate R
  let A := greedyEarlierAntichain code E
  let W := firstGraphPartitionAntichain R code
  have hν' := isRegular_succ hν.aleph0_le
  have : Nonempty V := ⟨base⟩
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hν']
    exact one_lt_aleph0.trans_le hν'.aleph0_le))
  have hProtect : Protects Q V ν := coherent_preparation_middle_protection_gch hν hGCH
  obtain ⟨q,hq,b,hb⟩ := named_antichain_bounded_by_alphabet hProtect
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i))
    (coherent_firstGraph_named_compare hν hων hGCH owner base) code code.injective A p base
    (fun a b hab hComp =>
      ((inf_le_right : condition p ⊓ (A a ⊓ A b) ≤ A a ⊓ A b)).trans
        (disjoint_iff_inf_le.1 (greedyEarlierAntichain_disjoint code E hab hComp)))
  obtain ⟨c,hc'⟩ := exists_gt b
  have hqA := (condition_mono hq).trans hA
  have hqJ := (condition_mono hq).trans hJ
  have hSub : condition q ≤ sub W (check (L c)) := by
    apply le_iInf
    intro k
    apply le_himp_iff.2
    change condition q ⊓ A k ≤ mem (check (L (code k)) : N) (check (L c))
    rw [check_ordLabel_mem_exact]
    by_cases hlt : code k < c
    · rw [ite_eq_left hlt]
      exact le_top
    · rw [ite_eq_right hlt]
      exact (le_inf (inf_le_right : condition q ⊓ A k ≤ A k)
        (inf_le_left.trans (hb k (hc'.trans_le (le_of_not_gt hlt))))).trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  have hAnt : Antitone (fun j : V => mem (check (L j)) M.hull) := by
    intro x y hxy
    change ordinalTrace L M.hull y ≤ ordinalTrace L M.hull x
    rw [← M.trace x,← M.trace y]
    exact ordinal_name_antitone (succ ν).ord M.top M.ordinal hxy
  have hCap := station_capture_bounded_ordinal_bank M.elementary hH (succ ν).ord W (condition q)
    hqA hqJ hAnt c hSub
  have pred := greedyEarlierAntichain_predense code E (actualPartitionGate_dense R hR) g
  obtain ⟨s,hs,a,ha⟩ := condition_choose (D := fun a : {a : G // SparseNames.Compatible a g} => A a.val)
    (pred.symm ▸ (le_top : condition q ≤ ⊤))
  have hsA : condition s ≤ mem (check (L (code a.val))) W := by
    change condition s ≤ mem (check ((L ∘ code) a.val)) (earlierMaskName (L ∘ code) A)
    exact ha.trans (earlierMaskName_read (P := Q) (L ∘ code)
      (fun i j eq => code.injective (ordLabel_inj _ _ _ eq)) A a.val).ge
  have hsM : condition s ≤ mem (check (L (code a.val))) M.hull :=
    (le_inf (condition_mono hs) hsA).trans (hCap _)
  have hsδ := (condition_mono (hs.trans hq)).trans hδ
  have hslt : code a.val < δ := by
    by_contra! hn
    have hSub' : condition s ≤ sub M.top (check (L δ)) :=
      hsδ.trans (by rw [beq_iff]; exact inf_le_left)
    have hh := (le_inf (le_refl (condition s)) (hsM.trans (M.trace (code a.val)).ge)).trans
      (mem_congr_set (z := check (L (code a.val))) hSub')
    rw [check_ordLabel_mem_exact,ite_eq_right (not_lt_of_ge hn)] at hh
    exact roSet_bot s ((condition_le_iff _ _).1 hh)
  have hAv : ∀ v ∈ a.val.vertices, v < δ := fun v hv => (hc _ v hv).trans hslt
  let h := firstGraphMerge hν a.val g
  obtain ⟨t,hta,htg⟩ := a.property
  have hAgree : ∀ x ∈ a.val.vertices ∩ g.vertices, ∀ y ∈ a.val.vertices ∩ g.vertices,
      (a.val.edge x y ↔ g.edge x y) := fun x hx y hy =>
    (graph_edge_iff hta hx.1 hy.1).symm.trans (graph_edge_iff htg hx.2 hy.2)
  obtain ⟨hmA,hmG⟩ : h ≤ a.val ∧ h ≤ g := by
    change firstGraphMerge hν a.val g ≤ a.val ∧ firstGraphMerge hν a.val g ≤ g
    exact firstGraphMerge_both hν a.val g hAgree
  have hh : ∀ v ∈ h.vertices, v < δ := by
    intro v hv
    rcases (show v ∈ a.val.vertices ∪ g.vertices from hv) with ha' | hg'
    · exact hAv v ha'
    · exact hg v hg'
  have hsE : condition s ≤ ⨆ i, productGate (R i) a.val :=
    ha.trans (greedyEarlierAntichain_le code E a.val)
  obtain ⟨s',hs',i,hi⟩ := condition_choose hsE
  refine ⟨s',hs'.trans (hs.trans hq),h,hmG,hh,i,?_⟩
  exact (R i : LowerSet (Q × G)).lower (show (s',h) ≤ (s',a.val) from ⟨le_rfl,hmA⟩)
    (productGate_complete (R i) hi)

end LockedRows


namespace EastonBV.Name
open Order
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem beq_top_of_equal_membership (x y : Name B) (h : ∀ v, mem v x = mem v y) :
    beq x y = ⊤ := by
  rw [beq_iff]
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro i
    apply le_himp_iff.2
    rw [top_inf_eq,← h]
    exact entry_mem _ _
  · apply le_iInf
    intro i
    apply le_himp_iff.2
    rw [top_inf_eq,h]
    exact entry_mem _ _

theorem canonicalPair_is_namedPair (a b : Name B) :
    beq (pair a b) (namedPair a b) = ⊤ := by
  have h (x y : Name B) : beq (doubleton x y) (twin x y) = ⊤ :=
    beq_top_of_equal_membership _ _ (fun v => (mem_doubleton_read v x y).trans (twin_mem v x y).symm)
  have h' : beq (doubleton (doubleton a a) (doubleton a b)) (namedPair a b) = ⊤ := by
    apply top_unique
    have ht : (⊤ : B) ≤ beq (twin (doubleton a a) (doubleton a b)) (namedPair a b) :=
      twin_congr (h a a).ge (h a b).ge
    exact (le_inf (h (doubleton a a) (doubleton a b)).ge ht).trans (beq_trans _ _ _)
  apply top_unique
  exact (le_inf (pair_eq_doubletons a b).ge h'.ge).trans (beq_trans _ _ _)

theorem canonicalPair_beq_eq (a b c d : Name B) :
    beq (pair a b) (pair c d) = beq a c ⊓ beq b d := by
  rw [← pair_eq]
  have h₀ := canonicalPair_is_namedPair a b
  have h₁ := canonicalPair_is_namedPair c d
  apply le_antisymm
  · let k := beq (pair a b) (pair c d)
    have hk₀ : k ≤ beq (namedPair a b) (pair a b) :=
      le_top.trans (h₀.ge.trans (beq_symm _ _).le)
    have hk₁ : k ≤ beq (pair c d) (namedPair c d) := le_top.trans h₁.ge
    exact (le_inf ((le_inf hk₀ le_rfl).trans (beq_trans _ _ _)) hk₁).trans (beq_trans _ _ _)
  · let k := beq (namedPair a b) (namedPair c d)
    have hk₀ : k ≤ beq (pair a b) (namedPair a b) := le_top.trans h₀.ge
    have hk₁ : k ≤ beq (namedPair c d) (pair c d) :=
      le_top.trans (h₁.ge.trans (beq_symm _ _).le)
    exact (le_inf ((le_inf hk₀ le_rfl).trans (beq_trans _ _ _)) hk₁).trans (beq_trans _ _ _)

def namedFamilyGraph {I : Type u} (L : I → PSet.{u}) (A : I → Name B) : Name B :=
  .sup I (fun i => pair (check (L i)) (A i)) (fun _ => ⊤)

def namedFamilyValues {I : Type u} (A : I → Name B) : Name B :=
  .sup I A (fun _ => ⊤)

theorem namedFamilyGraph_read {I : Type u} (L : I → PSet.{u}) (A : I → Name B)
    (hL : ∀ i j, PSet.Equiv (L i) (L j) → i = j) (i : I) (a : Name B) :
    mem (pair (check (L i)) a) (namedFamilyGraph L A) = beq a (A i) := by
  change (⨆ j : I, (⊤ : B) ⊓ beq (pair (check (L i)) a) (pair (check (L j)) (A j))) = _
  simp only [top_inf_eq,canonicalPair_beq_eq]
  apply le_antisymm
  · apply iSup_le
    intro j
    rcases eq_or_ne i j with rfl | h
    · exact inf_le_right
    · rw [check_beq,ite_eq_right (fun e => h (hL _ _ e)),bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le i (by rw [beq_refl,top_inf_eq])

end EastonBV.Name

namespace EastonGround
open Order EastonBV EastonBV.Name EastonBV.SetFormula
variable {P I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- The whole actual name-valued family is a single lookup parameter.
No external simultaneous choice of station members is assumed. -/
theorem station_lookup_namedFamily {H M : N} (hM : BVTV (P := P) H M) (hH : NamedTransitive H)
    (L : I → PSet.{u}) (A : I → N)
    (hL : ∀ i j, PSet.Equiv (L i) (L j) → i = j) (i : I) (c : B)
    (hi : c ≤ mem (check (L i)) M)
    (hA : c ≤ mem (namedFamilyValues A) M) (hF : c ≤ mem (namedFamilyGraph L A) M) :
    c ≤ mem (A i) M := by
  let T : N := namedFamilyValues A
  let F : N := namedFamilyGraph L A
  let j : N := check (L i)
  have hs : ∀ k, c ≤ mem (fixed3 j T F k) M := by
    intro k
    refine Fin.cases (motive := fun k : Fin 3 => c ≤ mem (fixed3 j T F k) M) hi (fun l => ?_) k
    exact Fin.cases hA (fun m => Fin.cases hF (fun e => e.elim0) m) l
  have normal (b : N) (hb : c ≤ mem b H) :
      c ⊓ evalIn H bankMember (indexedArgs b j T F) =
      c ⊓ (mem b T ⊓ mem (pair j b) F) := by
    have hSlots (k : Fin 4) : c ≤ mem (indexedArgs b j T F k) H :=
      Fin.cases hb (fun l => member_ambient_of_station hM (hs l)) k
    have eq := BoundedFormula.transitive_absolute H hH BoundedFormula.bBankMember _ c hSlots
    rw [BoundedFormula.bBankMember_exact,bankMember_read] at eq
    exact eq
  have hEntry : mem (A i) T = ⊤ := top_unique (entry_mem T i)
  have hxH : c ≤ mem (A i) H :=
    (le_inf (member_ambient_of_station hM hA) (by rw [hEntry]; exact le_top)).trans (hH T (A i))
  have hh : c ≤ evalIn H bankMember (indexedArgs (A i) j T F) := by
    have k := normal (A i) hxH
    have hk : mem (pair j (A i)) F = ⊤ := by
      change mem (pair (check (L i)) (A i)) (namedFamilyGraph L A) = ⊤
      rw [namedFamilyGraph_read L A hL i _,beq_refl]
    rw [hEntry,hk,inf_top_eq,inf_top_eq] at k
    exact k.ge.trans inf_le_right
  have hSup : c ≤ ⨆ a : N, mem a H ⊓ evalIn H bankMember (Fin.cons a (fixed3 j T F)) :=
    (le_inf hxH hh).trans (le_iSup_of_le (A i) le_rfl)
  obtain ⟨a,ha⟩ := bvtv_selects_actual_named_witness hM bankMember (fixed3 j T F) c hs hSup
  have haM := ha.trans inf_le_left
  have haT := ha.trans inf_le_right
  have hRead := ((inf_eq_left.2 haT).symm.trans (normal a (member_ambient_of_station hM haM))).trans_le inf_le_right
  have he := hRead.trans inf_le_right
  change c ≤ mem (pair (check (L i)) a) (namedFamilyGraph L A) at he
  rw [namedFamilyGraph_read L A hL] at he
  exact (le_inf he haM).trans (mem_congr_item _ _ _)

end EastonGround


namespace EastonBV.Name
open Order
variable {B : Type u} [CompleteBooleanAlgebra B]

def seedDescendants {I : Type u} (A : I → Name B) : ℕ → Σ J : Type u, J → Name B
  | 0 => ⟨I,A⟩
  | n+1 =>
    let D := seedDescendants A n
    ⟨Σ i : D.1, (D.2 i).idx, fun i => (D.2 i.1).item i.2⟩

def seedDescAt {I : Type u} (A : I → Name B) : (Σ n, (seedDescendants A n).1) → Name B :=
  fun i => (seedDescendants A i.1).2 i.2

def actualTransitiveSeedHull {I : Type u} (A : I → Name B) : Name B :=
  .sup (Σ n, (seedDescendants A n).1) (seedDescAt A) (fun _ => ⊤)

theorem actualTransitiveSeedHull_contains {I : Type u} (A : I → Name B) (i : I) :
    mem (A i) (actualTransitiveSeedHull A) = ⊤ := by
  apply top_unique
  exact entry_mem (actualTransitiveSeedHull A) ⟨0,i⟩

theorem actualTransitiveSeedHull_nodes {I : Type u} (A : I → Name B)
    (i : Σ n, (seedDescendants A n).1) (y : Name B) :
    mem y (seedDescAt A i) ≤ mem y (actualTransitiveSeedHull A) := by
  change (⨆ j : (seedDescAt A i).idx, (seedDescAt A i).weight j ⊓ beq y ((seedDescAt A i).item j)) ≤ _
  apply iSup_le
  intro j
  let k : Σ n, (seedDescendants A n).1 := ⟨i.1 + 1,⟨i.2,j⟩⟩
  have hk : seedDescAt A k = (seedDescAt A i).item j := rfl
  change _ ≤ ⨆ l : Σ n, (seedDescendants A n).1, (⊤ : B) ⊓ beq y (seedDescAt A l)
  apply le_iSup_of_le k
  rw [hk,top_inf_eq]
  exact inf_le_right

theorem actualTransitiveSeedHull_transitive {I : Type u} (A : I → Name B) :
    NamedTransitive (actualTransitiveSeedHull A) := by
  intro x y
  change ((⨆ j : Σ n, (seedDescendants A n).1, (⊤ : B) ⊓ beq x (seedDescAt A j)) ⊓ mem y x) ≤ _
  simp only [top_inf_eq,iSup_inf_eq]
  apply iSup_le
  intro j
  have h : beq x (seedDescAt A j) ≤ sub x (seedDescAt A j) := by
    rw [beq_iff]
    exact inf_le_left
  exact ((le_inf (inf_le_left.trans h) inf_le_right).trans (mem_congr_set (z := y) le_rfl)).trans
    (actualTransitiveSeedHull_nodes A j y)

end EastonBV.Name



namespace EastonGround
open Set Order
variable {P V U : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V]
  [LinearOrder U] [WellFoundedLT U]
local notation "B" => PosetRO P

def preferredSeen (i : V) (E : ∀ j : V, j < i → U → B) (u : U) : B :=
  ⨆ j : Iio i, E j.val j.property u

noncomputable def preferredEnumeration (A : U → B) : V → U → B :=
  wellFounded_lt.fix (fun i E u => leastRead (fun v => A v ⊓ (preferredSeen i E v)ᶜ) u)

omit [WellFoundedLT U] in
theorem preferredEnumeration_step (A : U → B) (i : V) (u : U) :
    preferredEnumeration A i u = leastRead
      (fun v => A v ⊓ (preferredSeen i (fun j _ => preferredEnumeration A j) v)ᶜ) u := by
  unfold preferredEnumeration
  exact congrFun (WellFounded.fix_eq _ _ _) u

omit [WellFoundedLT U] in
theorem preferredEnumeration_le (A : U → B) (i : V) (u : U) :
    preferredEnumeration A i u ≤ A u :=
  (preferredEnumeration_step A i u).le.trans (inf_le_left.trans inf_le_left)

omit [WellFoundedLT U] in
theorem preferredEnumeration_functional (A : U → B) (i : V) {u v : U} (hne : u ≠ v) :
    Disjoint (preferredEnumeration A i u) (preferredEnumeration A i v) := by
  rw [preferredEnumeration_step A i u,preferredEnumeration_step A i v]
  exact leastRead_disjoint _ hne

omit [WellFoundedLT U] in
theorem preferredEnumeration_distinct (A : U → B) {i j : V} (hij : i < j) (u : U) :
    Disjoint (preferredEnumeration A i u) (preferredEnumeration A j u) := by
  let seen := preferredSeen j (fun k _ => preferredEnumeration A k) u
  have hi : preferredEnumeration A i u ≤ seen := le_iSup_of_le (⟨i,hij⟩ : Iio j) le_rfl
  have hj : preferredEnumeration A j u ≤ seenᶜ :=
    (preferredEnumeration_step A j u).le.trans (inf_le_left.trans inf_le_right)
  exact disjoint_compl_right.mono hi hj

theorem preferredEnumeration_full_or_seen (A : U → B) (i : V) (u : U) :
    A u ⊓ (⨆ v, preferredEnumeration A i v)ᶜ ≤ ⨆ j : Iio i, preferredEnumeration A j.val u := by
  let seen := preferredSeen i (fun j _ => preferredEnumeration A j) u
  have h : A u ⊓ seenᶜ ≤ ⨆ v, preferredEnumeration A i v := by
    simp_rw [preferredEnumeration_step A i]
    rw [leastRead_cover]
    exact le_iSup_of_le u le_rfl
  have hk : Disjoint (A u ⊓ (⨆ v, preferredEnumeration A i v)ᶜ) seenᶜ := by
    apply disjoint_iff_inf_le.2
    have he : (A u ⊓ (⨆ v, preferredEnumeration A i v)ᶜ) ⊓ seenᶜ ≤
        (⨆ v, preferredEnumeration A i v) ⊓ (⨆ v, preferredEnumeration A i v)ᶜ :=
      le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h)
        (inf_le_left.trans inf_le_right)
    exact he.trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  change _ ≤ seen
  have H := le_compl_iff_disjoint_right.2 hk
  simpa only [compl_compl] using H

/-- Turn the actual internal no-long-injection conclusion
into a bounded-index enumeration of the actual named set, with
no bound on the cardinality of the ambient condition alphabet. -/
theorem named_bank_enumerates_below_first_hole (A : U → B)
    (hNo : ∀ (F : V → U → B) (p : P),
      (∀ i, condition p ≤ ⨆ u, F i u) →
      (∀ i u, F i u ≤ A u) →
      (∀ i u v, u ≠ v → Disjoint (F i u) (F i v)) →
      (∀ i j, i < j → ∀ u, Disjoint (F i u) (F j u)) → False)
    (p : P) :
    ∃ q ≤ p, ∃ i : V, ∀ u, condition q ⊓ A u ≤ ⨆ j : Iio i, preferredEnumeration A j.val u := by
  let F : V → U → B := preferredEnumeration A
  have hn : (⨅ i, ⨆ u, F i u) = ⊥ := by
    apply bot_unique
    intro r hr
    have hh : condition r ≤ (⨅ i, ⨆ u, F i u) := (condition_le_iff _ _).2 hr
    exact (hNo F r (fun i => hh.trans (iInf_le _ i))
      (preferredEnumeration_le A)
      (fun i u v h => preferredEnumeration_functional A i h)
      (fun _ _ h u => preferredEnumeration_distinct A h u)).elim
  have ht : (⨆ i, (⨆ u, F i u)ᶜ) = ⊤ := by
    rw [← compl_iInf,hn,compl_bot]
  obtain ⟨q,hq,i,hi⟩ := condition_choose (D := fun i : V => (⨆ u, F i u)ᶜ) (ht.symm ▸ le_top)
  exact ⟨q,hq,i,fun u => (le_inf inf_le_right (inf_le_left.trans hi)).trans
      (preferredEnumeration_full_or_seen A i u)⟩

end EastonGround


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem actual_firstGraph_station_with_full_named_family (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (F : V → N) (a : Rows) (b : V) :
    ∃ H : N, ∃ M : ActualStation H,
      NamedTransitive H ∧ mem M.top (stationaryRowName a) = ⊤ ∧
      mem (check (ordPreset (succ ν).ord)) M.hull = ⊤ ∧
      (∀ i, ordinalTrace L M.hull i ≤ mem (F i) M.hull) ∧
      ∀ i ≤ b, mem (check (L i)) M.top = ⊤ := by
  classical
  let R : N := namedFamilyValues F
  let O : N := namedFamilyGraph L F
  let J : N := check (ordPreset (succ ν).ord)
  let I := ULift.{u} (Fin 3)
  let params (i : I) : N := if i.down = 0 then J else if i.down = 1 then R else O
  let init : V ⊕ I → N := Sum.elim (fun v => check (L v)) params
  let H := actualTransitiveSeedHull init
  have hHO (i : I) : mem (params i) H = ⊤ := actualTransitiveSeedHull_contains init (Sum.inr i)
  have hHV (v : V) : mem (check (L v)) H = ⊤ := actualTransitiveSeedHull_contains init (Sum.inl v)
  have hI : #I ≤ ν := by
    change #(ULift.{u} (Fin 3)) ≤ ν
    simp only [mk_uLift,mk_fin,Cardinal.lift_natCast]
    exact (natCast_lt_aleph0 (n := 3)).le.trans hν.aleph0_le
  obtain ⟨M,hM,hPar,hBound⟩ := actualStation_successor hν hGCH H hHV params hI a b
  have hh (i : I) : mem (params i) M.hull = ⊤ := top_unique ((hHO i).ge.trans (hPar i))
  have hJ : mem (check (ordPreset (succ ν).ord)) M.hull = ⊤ := by
    simpa only [params,ULift.up_down,ite_true] using hh (ULift.up 0)
  have hR : mem R M.hull = ⊤ := by
    simpa only [params,ULift.up_down,show ((1 : Fin 3) = 0) = False from propext (iff_false_intro (by decide)),
      ite_false,ite_true] using hh (ULift.up 1)
  have hO : mem O M.hull = ⊤ := by
    simpa only [params,ULift.up_down,show ((2 : Fin 3) = 0) = False from propext (iff_false_intro (by decide)),
      show ((2 : Fin 3) = 1) = False from propext (iff_false_intro (by decide)),
      ite_false] using hh (ULift.up 2)
  exact ⟨H,M,actualTransitiveSeedHull_transitive init,hM,hJ,
    fun i => station_lookup_namedFamily M.elementary (actualTransitiveSeedHull_transitive init)
      L F (ordLabel_inj _) i _ le_rfl (le_top.trans hR.ge) (le_top.trans hO.ge),hBound⟩

end LockedRows



namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem firstGraph_pure_short_named_partitions_at_station {I : Type u} (K : I → Type u)
    (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (owner : Rows) (base : V)
    {H : N} (hH : NamedTransitive H) (M : ActualStation H) (δ : V)
    (code : G ↪ V) (hc : ∀ g v, v ∈ g.vertices → v < code g)
    (R : (i : I) → K i → PosetRO (Q × G)) (hR : ∀ i, (⨆ k, R i k) = ⊤) (hI : #I < ν) (p : Q) (g : G)
    (hg : ∀ v ∈ g.vertices, v < δ)
    (hδ : condition p ≤ beq M.top (check (L δ)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) M.hull)
    (hA : ∀ i, condition p ≤ mem (firstGraphPartitionAntichain (R i) code) M.hull) :
    ∃ q ≤ p, ∃ h ≤ g, (∀ v ∈ h.vertices, v < δ) ∧
      ∀ i, ∃ k, (q,h) ∈ roSet (R i k) := by
  let z₀ : Q × PureFirstGraph δ := (p,⟨g,hg⟩)
  let T := Iic z₀
  let D (i : I) (t : T) : Prop :=
    ∃ k, (t.val.1,t.val.2.val) ∈ roSet (R i k)
  have hClosed := ShelahDensity.below_closed (actualPureFirstProduct_closed (Rows := Rows) hν δ) z₀
  have hd (i : I) (t : T) : ∃ u ≤ t, D i u := by
    have ht := condition_mono t.property.1
    obtain ⟨q,hq,h,hh,hPure,hS⟩ :=
      firstGraph_pure_named_partition_at_station hν hων hGCH owner base hH M δ code hc (R i) (hR i)
        t.val.1 t.val.2.val t.val.2.property (ht.trans hδ) (ht.trans hJ) (ht.trans (hA i))
    have hLower : (q,(⟨h,hPure⟩ : PureFirstGraph δ)) ≤ t.val := ⟨hq,hh⟩
    exact ⟨⟨(q,⟨h,hPure⟩),hLower.trans t.property⟩,hLower,hS⟩
  have hop : ∀ i {t u : T}, u ≤ t → D i t → D i u := by
    intro i t u h
    have h' : (u.val.1,u.val.2.val) ≤ (t.val.1,t.val.2.val) := ⟨h.1,h.2⟩
    rintro ⟨k,hk⟩
    exact ⟨k,((R i k) : LowerSet (Q × G)).lower h' hk⟩
  obtain ⟨z,hz,hD⟩ := meet_small_dense hClosed hI D hd hop (⟨z₀,(by change z₀ ≤ z₀; exact le_rfl)⟩ : T)
  exact ⟨z.val.1,z.property.1,z.val.2.val,z.property.2,z.val.2.property,hD⟩

end LockedRows

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- No separate bank-entry assumption: choose one actual fresh
station with all required lookup parameters for every vertex-indexed
name in the family. A short collection indexed below its actual
height can be decided by the first graph prefix without changing
this height or adding any vertex at or above it. -/
theorem firstGraph_actual_station_family_pure_partition
    (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V)
    (K : V → Type u) (R : (i : V) → K i → PosetRO (Q × G))
    (hR : ∀ i, (⨆ k, R i k) = ⊤) :
    ∃ H : N, ∃ M : ActualStation H,
      NamedTransitive H ∧ mem M.top (stationaryRowName owner) = ⊤ ∧
      (∀ i ≤ base, mem (check (L i)) M.top = ⊤) ∧
      ∀ (p : Q) (g : G) (δ : V),
        (∀ x ∈ g.vertices, x < δ) → condition p ≤ beq M.top (check (L δ)) →
        ∀ (T : Set V), #T < ν → (∀ i ∈ T, i < δ) →
          ∃ q ≤ p, ∃ h ≤ g, (∀ x ∈ h.vertices, x < δ) ∧
            ∀ i ∈ T, ∃ k, (q,h) ∈ roSet (R i k) := by
  obtain ⟨code,hc⟩ := firstGraph_ordinal_codes_above_vertices hν hAt
  let F (i : V) : N := firstGraphPartitionAntichain (R i) code
  obtain ⟨H,M,hH,hStat,hJ,hBank,hBase⟩ := actual_firstGraph_station_with_full_named_family hν hGCH F owner base
  refine ⟨H,M,hH,hStat,hBase,?_⟩
  intro p g δ hg hδ T hT ht
  have hs : condition p ≤ sub (check (L δ)) M.top := hδ.trans (by rw [beq_iff]; exact inf_le_right)
  have hm (i : T) : condition p ≤ mem (F i.val) M.hull := by
    have hj : mem (check (L i.val) : N) (check (L δ)) = ⊤ := by
      classical
      rw [check_ordLabel_mem_exact,ite_eq_left (ht i.val i.property)]
    have hk := mem_congr_set (z := check (L i.val)) hs
    rw [hj,inf_top_eq] at hk
    exact (hk.trans (M.trace i.val).le).trans (hBank i.val)
  obtain ⟨q,hq,h,hh,hPure,hDec⟩ :=
    firstGraph_pure_short_named_partitions_at_station (fun i : T => K i.val)
      hν hων hGCH owner base hH M δ code hc (fun i : T => R i.val) (fun i => hR i.val) hT p g hg hδ
      (le_top.trans hJ.ge) hm
  exact ⟨q,hq,h,hh,hPure,fun i hi => hDec ⟨i,hi⟩⟩

end LockedRows



namespace EastonBV.Name
open Set Order Cardinal
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Short syntactic support over a fixed earlier roster. Choose one
raw slot per exact Boolean value of the membership test, rather than
one slot for each contact or a generic representative. This bound
requires no Boolean chain condition. -/
theorem anchored_subname_cardinal_support (A H : Name B) (hAH : sub A H = ⊤) :
    ∃ (I : Type u) (f : I → H.idx) (w : I → B),
      #I ≤ #(A.idx) * #B ∧ beq A (.sup I (H.item ∘ f) w) = ⊤ := by
  classical
  let F (i : A.idx) (k : H.idx) := H.weight k ⊓ beq (A.item i) (H.item k)
  let I := Σ i : A.idx, range (F i)
  let f (g : I) : H.idx := Classical.choose g.2.property
  have hf (g : I) : F g.1 (f g) = g.2.val := Classical.choose_spec g.2.property
  let w (g : I) := A.weight g.1 ⊓ g.2.val
  let M : Name B := .sup I (H.item ∘ f) w
  have hI' : (Cardinal.mk I) ≤ #(A.idx × B) := by
    apply mk_le_of_injective (f := fun g : I => (g.1,g.2.val))
    intro g j eq
    cases g with
    | mk p q =>
      cases j with
      | mk r s =>
        obtain h : p = r := congrArg Prod.fst eq
        subst r
        exact congrArg (Sigma.mk p) (Subtype.ext (congrArg Prod.snd eq))
  have hI : (Cardinal.mk I) ≤ #(A.idx) * #B := by simpa only [mk_prod,lift_id] using hI'
  refine ⟨I,f,w,hI,beq_top_of_equal_membership A M ?_⟩
  intro y
  have Achoice (i : A.idx) : A.weight i ≤ ⨆ k, F i k := by
    have h := sub_apply (i := i) (x := A) (y := H) hAH.ge
    rwa [top_inf_eq] at h
  change (⨆ i : A.idx, A.weight i ⊓ beq y (A.item i)) =
    ⨆ g : I, w g ⊓ beq y (H.item (f g))
  apply le_antisymm
  · apply iSup_le
    intro i
    have h : A.weight i ⊓ beq y (A.item i) ≤
        ⨆ k, (A.weight i ⊓ beq y (A.item i)) ⊓ F i k := by
      rw [← inf_iSup_eq]
      exact le_inf le_rfl (inf_le_left.trans (Achoice i))
    apply h.trans
    apply iSup_le
    intro k
    let g : I := ⟨i,⟨F i k,⟨k,rfl⟩⟩⟩
    apply le_iSup_of_le g
    have hk : F i k ≤ beq (A.item i) (H.item (f g)) := by
      rw [← show F i (f g) = F i k from hf g]
      exact inf_le_right
    exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hk)).trans (beq_trans _ _ _))
  · apply iSup_le
    intro g
    apply le_iSup_of_le g.1
    have hg : g.2.val ≤ beq (H.item (f g)) (A.item g.1) := by
      rw [← hf g,beq_symm]
      exact inf_le_right
    exact le_inf (inf_le_left.trans inf_le_left)
      ((le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans hg))).trans (beq_trans _ _ _))

theorem indexedGraph_congr_values {I : Type u} (L : I → PSet.{u}) (A C : I → Name B)
    (m : I → B) (h : ∀ i, beq (A i) (C i) = ⊤) :
    beq (indexedGraph L A m) (indexedGraph L C m) = ⊤ := by
  apply beq_top_of_equal_membership
  intro v
  change (⨆ i : I, m i ⊓ beq v (namedPair (check (L i)) (A i))) =
    (⨆ i : I, m i ⊓ beq v (namedPair (check (L i)) (C i)))
  apply iSup_congr
  intro i
  have hEq : beq (namedPair (check (L i)) (A i)) (namedPair (check (L i)) (C i)) = ⊤ := by
    rw [pair_eq,h,beq_refl,top_inf_eq]
  have hv : beq v (namedPair (check (L i)) (A i)) = beq v (namedPair (check (L i)) (C i)) := by
    apply le_antisymm
    · exact (le_inf le_rfl (le_top.trans hEq.ge)).trans (beq_trans _ _ _)
    · exact (le_inf le_rfl (le_top.trans (hEq.ge.trans (beq_symm _ _).le))).trans (beq_trans _ _ _)
  rw [hv]

end EastonBV.Name



namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name
variable {P V U I D : Type u} [Preorder P] [LinearOrder V] [LinearOrder D] [WellFoundedLT D]
local notation "B" => PosetRO P
local notation "N" => Name B

abbrev GroundRosterTemplate (H : N) (U : Type u) := U → Option H.idx × B

def groundRosterTemplateName (H : N) (U : Type u)
    (f : GroundRosterTemplate H U) : N :=
  .sup U (fun i => (f i).1.elim Name.empty H.item) (fun i => (f i).2)

def templateHistoryName (L : V → PSet.{u}) (H : N) (U : Type u)
    (j : V) (f : Iio j → GroundRosterTemplate H U) : N :=
  indexedGraph (fun v : Iio j => L v.val) (fun i => groundRosterTemplateName H U (f i)) (fun _ => ⊤)

def historyLayer (L : V → PSet.{u}) (seed : I → N) (U : Type u)
    (d : D) (past : ∀ x : D, x < d → N) : N :=
  let H := namedUnion (fun i : Iio d => past i.val i.property)
  actualTransitiveSeedHull (fun i : I ⊕ (Σ j : V, Iio j → GroundRosterTemplate H U) =>
    i.elim seed (fun k => templateHistoryName L H U k.1 k.2))

noncomputable def historyLayers (L : V → PSet.{u}) (seed : I → N) (U : Type u) : D → N :=
  wellFounded_lt.fix (historyLayer L seed U)

theorem historyLayers_step (L : V → PSet.{u}) (seed : I → N) (U : Type u) (d : D) :
    historyLayers L seed U d =
    historyLayer L seed U d (fun j _ => historyLayers L seed U j) := by
  unfold historyLayers
  exact WellFounded.fix_eq _ _ d

noncomputable def historyEarlierLayers (L : V → PSet.{u}) (seed : I → N) (U : Type u) (d : D) : N :=
  namedUnion (fun i : Iio d => historyLayers L seed U i.val)

noncomputable def actualHistoryAmbient (L : V → PSet.{u}) (seed : I → N) (U D : Type u)
    [LinearOrder D] [WellFoundedLT D] : N :=
  namedUnion (historyLayers (D := D) L seed U)

theorem historyLayers_seed (L : V → PSet.{u}) (seed : I → N) (U : Type u) (d : D) (i : I) :
    mem (seed i) (historyLayers L seed U d) = ⊤ := by
  rw [historyLayers_step]
  exact actualTransitiveSeedHull_contains _ (Sum.inl i)

theorem historyLayers_history (L : V → PSet.{u}) (seed : I → N) (U : Type u) (d : D)
    (j : V) (hist : Iio j → GroundRosterTemplate (historyEarlierLayers L seed U d) U) :
    mem (templateHistoryName L _ U j hist) (historyLayers L seed U d) = ⊤ := by
  let old := historyEarlierLayers L seed U d
  let K := I ⊕ (Σ j : V, Iio j → GroundRosterTemplate old U)
  let W (k : K) := k.elim seed (fun a => templateHistoryName L old U a.1 a.2)
  have he := historyLayers_step L seed U d
  change historyLayers L seed U d = actualTransitiveSeedHull W at he
  rw [he]
  exact actualTransitiveSeedHull_contains W (Sum.inr ⟨j,hist⟩)

theorem actualHistoryAmbient_seed (L : V → PSet.{u}) (seed : I → N) (U : Type u)
    (d : D) (i : I) : mem (seed i) (actualHistoryAmbient L seed U D) = ⊤ := by
  unfold actualHistoryAmbient
  rw [namedUnion_mem]
  exact top_unique (le_iSup_of_le d (historyLayers_seed L seed U d i).ge)

theorem actualHistoryAmbient_transitive (L : V → PSet.{u}) (seed : I → N) (U D : Type u)
    [LinearOrder D] [WellFoundedLT D] : NamedTransitive (actualHistoryAmbient L seed U D) := by
  intro x y
  unfold actualHistoryAmbient
  rw [namedUnion_mem,namedUnion_mem,iSup_inf_eq]
  apply iSup_le
  intro d
  have h : NamedTransitive (historyLayers L seed U d) := by
    rw [historyLayers_step]
    exact actualTransitiveSeedHull_transitive _
  exact (h x y).trans (le_iSup (fun i : D => mem y (historyLayers L seed U i)) d)

theorem actualHistoryAmbient_history (L : V → PSet.{u}) (seed : I → N) (U : Type u) (d : D)
    (j : V) (hist : Iio j → GroundRosterTemplate (historyEarlierLayers L seed U d) U) :
    mem (templateHistoryName L _ U j hist) (actualHistoryAmbient L seed U D) = ⊤ := by
  unfold actualHistoryAmbient
  rw [namedUnion_mem]
  exact top_unique (le_iSup_of_le d (historyLayers_history L seed U d j hist).ge)

end EastonGround


namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name
variable {P V I S U : Type u} [Preorder P] [LinearOrder V]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem groundRosterTemplate_pack (H : N) (f : S → H.idx) (w : S → B) (h : #S ≤ #U) :
    ∃ t : GroundRosterTemplate H U, beq (.sup S (H.item ∘ f) w) (groundRosterTemplateName H U t) = ⊤ := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h
  let T (j : U) : Option H.idx × B :=
    (if h' : ∃ k, e k = j then some (f h'.choose) else none,
      if h' : ∃ k, e k = j then w h'.choose else ⊥)
  refine ⟨T,beq_top_of_equal_membership _ _ ?_⟩
  intro y
  change (⨆ i : S, w i ⊓ beq y (H.item (f i))) =
    ⨆ j : U, (T j).2 ⊓ beq y ((T j).1.elim Name.empty H.item)
  apply le_antisymm
  · apply iSup_le
    intro i
    apply le_iSup_of_le (e i)
    have hp : ∃ k : S, e k = e i := ⟨i,rfl⟩
    have hi : hp.choose = i := e.injective hp.choose_spec
    simp [T]
  · apply iSup_le
    intro j
    by_cases hp : ∃ k : S, e k = j
    · apply le_iSup_of_le hp.choose
      simp [T,hp]
    · simp [T,hp]

/-- A concrete set-sized named transitive ambient closed under all
small actual history graphs. It is not an assumed model of set
theory: the stated closure is what the station recursion uses. -/
theorem exists_actual_history_ambient (L : V → PSet.{u}) (seed : I → N)
    (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν)
    (hV : ∀ j : V, #(Iio j) ≤ ν) :
    ∃ H : N, NamedTransitive H ∧ (∀ i, mem (seed i) H = ⊤) ∧
      ∀ (j : V) (past : Iio j → N), (∀ i, #((past i).idx) ≤ ν ∧ sub (past i) H = ⊤) →
        mem (namedHistory L j past) H = ⊤ := by
  classical
  let κ := max ν (#B)
  have hνκ : ν ≤ κ := le_max_left _ _
  have hBκ : #B ≤ κ := le_max_right _ _
  have hk : ℵ₀ ≤ κ := hν.trans hνκ
  have hσ := isRegular_succ hk
  let U := DeltaCount.Stage κ
  let D := DeltaCount.Stage (succ κ)
  have hU : #U = κ := mk_ord_toType _
  have hD : #D ≠ 0 := by
    rw [show #D = succ κ from mk_ord_toType _]
    exact (zero_lt_one.trans_le (one_lt_aleph0.trans_le hσ.aleph0_le).le).ne'
  let : Nonempty D := mk_ne_zero_iff.1 hD
  let : NoMaxOrder D := (noTopOrder_iff_noMaxOrder D).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hσ]
    exact one_lt_aleph0.trans_le hσ.aleph0_le))
  obtain ⟨d₀⟩ : Nonempty D := ‹Nonempty D›
  let H : N := actualHistoryAmbient L seed U D
  refine ⟨H,actualHistoryAmbient_transitive L seed U D,actualHistoryAmbient_seed L seed U d₀,?_⟩
  intro j past hPast
  choose S f w hS heq using fun i => anchored_subname_cardinal_support (past i) H (hPast i).2
  have hS' (i : Iio j) : #(S i) ≤ κ :=
    (hS i).trans ((mul_le_mul' ((hPast i).1.trans hνκ) hBκ).trans
      ((Cardinal.mul_eq_max hk hk).trans (max_self κ)).le)
  let e (i : Iio j) : S i ↪ U := Classical.choice ((Cardinal.le_def _ _).1 ((hS' i).trans_eq hU.symm))
  let emb : (Σ i : Iio j, S i) ↪ (Iio j × U) :=
    ⟨fun g => (g.1,e g.1 g.2),by
      intro g g' hg
      cases g with
      | mk x y =>
        cases g' with
        | mk z w =>
          have hx : x = z := congrArg Prod.fst hg
          subst z
          exact congrArg (Sigma.mk x) ((e x).injective (congrArg Prod.snd hg))⟩
  have hTot : #(Σ i : Iio j, S i) ≤ κ := (mk_le_of_injective emb.injective).trans (by
    simp only [mk_prod,Cardinal.lift_id,hU]
    exact (mul_le_mul' ((hV j).trans hνκ) le_rfl).trans
      ((Cardinal.mul_eq_max hk hk).trans (max_self κ)).le)
  let depth (s : Σ i : Iio j, S i) : D := (f s.1 s.2).1
  obtain ⟨d,hd⟩ : BddAbove (range depth) :=
    BddAbove.of_not_isCofinal (fun hc =>
      ((mk_range_le.trans hTot).trans_lt ((lt_succ κ).trans_eq (DeltaCount.stage_cof hσ).symm)).not_ge
        (Order.cof_le hc))
  obtain ⟨d',hdd'⟩ := exists_gt d
  let old : N := historyEarlierLayers L seed U d'
  let f' (i : Iio j) (k : S i) : old.idx :=
    ⟨⟨depth ⟨i,k⟩,(hd (show depth ⟨i,k⟩ ∈ range depth from ⟨⟨i,k⟩,rfl⟩)).trans_lt hdd'⟩,
      (f i k).2⟩
  have hOrig (i : Iio j) : beq (past i) (.sup (S i) (old.item ∘ f' i) (w i)) = ⊤ := heq i
  choose T hT using fun i => groundRosterTemplate_pack old (f' i) (w i) ((hS' i).trans_eq hU.symm)
  have hrow (i : Iio j) : beq (past i) (groundRosterTemplateName old U (T i)) = ⊤ := by
    apply top_unique
    exact (le_inf (hOrig i).ge (hT i).ge).trans (beq_trans _ _ _)
  have hPair : beq (namedHistory L j past) (templateHistoryName L old U j T) = ⊤ :=
    indexedGraph_congr_values _ _ _ _ hrow
  apply top_unique
  have hIn : mem (templateHistoryName L old U j T) H = ⊤ := actualHistoryAmbient_history L seed U d' j T
  exact (le_inf (hPair.ge.trans (beq_symm _ _).le) hIn.ge).trans (mem_congr_item _ _ _)

end EastonGround


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- The entire literal sequence of elementary stations, with a
constructed transitive history-closed ambient. Seed names are
arbitrary earlier names and are not required to be ground-valued. -/
theorem actual_full_station_sequence_constructed_ambient (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    {I : Type u} (params : I → N) (hI : #I ≤ ν) (a : Rows) (b : V) :
    ∃ H : N, ∃ M : V → ActualStation H,
      NamedTransitive H ∧ StationHistoryClosed H ∧
      (∀ k, mem (params k) H = ⊤) ∧
      ∀ i : V, ActualStationExtension H params a i (fun j => M j.val) (M i) := by
  let seed : V ⊕ I → N := Sum.elim (fun v => check (L v)) params
  obtain ⟨H,hH,hSeed,hHist⟩ := exists_actual_history_ambient L seed ν hν.aleph0_le
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i))
  obtain ⟨M,hM⟩ := coherent_full_named_station_sequence hν hGCH H (fun v => hSeed (Sum.inl v))
    hHist params hI a b
  exact ⟨H,M,hH,hHist,fun k => hSeed (Sum.inr k),hM⟩

end LockedRows



namespace ShelahActual
open Set Cardinal Order
variable {V : Type u} [LinearOrder V] {ν : Cardinal.{u}}

def firstGraphRestrict (g : FirstGraph V ν) (d : V) : FirstGraph V ν where
  vertices := g.vertices ∩ Iio d
  small := (mk_le_mk_of_subset inter_subset_left).trans_lt g.small
  edge x y := x < d ∧ y < d ∧ g.edge x y
  supported := fun h => ⟨⟨(g.supported h.2.2).1,h.1⟩,⟨(g.supported h.2.2).2,h.2.1⟩⟩
  symmetric := fun h => ⟨h.2.1,h.1,g.symmetric h.2.2⟩
  reflexive := fun h => ⟨h.2,h.2,g.reflexive h.1⟩

theorem firstGraphRestrict_mono {g h : FirstGraph V ν} (d : V) (hx : h ≤ g) :
    firstGraphRestrict h d ≤ firstGraphRestrict g d := by
  refine ⟨fun p hp => ⟨hx.1 hp.1,hp.2⟩,fun x hx' y hy' => ?_⟩
  change (x < d ∧ y < d ∧ h.edge x y) ↔ (x < d ∧ y < d ∧ g.edge x y)
  rw [graph_edge_iff hx hx'.1 hy'.1]

theorem firstGraphRestrict_pure (g : FirstGraph V ν) (d : V) :
    ∀ v ∈ (firstGraphRestrict g d).vertices, v < d := fun _ h => h.2

theorem firstGraphRestrict_weaker (g : FirstGraph V ν) (d : V) :
    g ≤ firstGraphRestrict g d := by
  refine ⟨inter_subset_left,fun _ hx _ hy => ?_⟩
  exact ⟨fun e => ⟨hx.2,hy.2,e⟩,fun e => e.2.2⟩

theorem firstGraphRestrict_nested (g : FirstGraph V ν) {a b : V} (h : a ≤ b) :
    firstGraphRestrict g b ≤ firstGraphRestrict g a := by
  refine ⟨fun _ hx => ⟨hx.1,hx.2.trans_le h⟩,fun _ hx _ hy => ?_⟩
  exact ⟨fun e => ⟨hx.2,hy.2,e.2.2⟩,fun e => ⟨e.1.trans_le h,e.2.1.trans_le h,e.2.2⟩⟩

omit [LinearOrder V] in
theorem firstGraph_ext_edge {g h : FirstGraph V ν} (e : g.edge = h.edge) : g = h := by
  have ev : g.vertices = h.vertices := by
    ext x
    exact ⟨fun hx => (h.supported (e ▸ g.reflexive hx)).1,
      fun hx => (g.supported (e.symm ▸ h.reflexive hx)).1⟩
  cases g
  cases h
  cases e
  cases ev
  rfl

end ShelahActual

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem firstGraph_lift_pure_restriction (hν : ν.IsRegular) (d : V) (g h : G)
    (hg : h ≤ firstGraphRestrict g d) (hh : ∀ v ∈ h.vertices, v < d) :
    ∃ r ≤ g, firstGraphRestrict r d = h := by
  let r := firstGraphMerge hν g h
  have hAgree : ∀ x ∈ g.vertices ∩ h.vertices, ∀ y ∈ g.vertices ∩ h.vertices,
      (g.edge x y ↔ h.edge x y) := by
    intro x hx y hy
    have hX : x ∈ (firstGraphRestrict g d).vertices := ⟨hx.1,hh x hx.2⟩
    have hY : y ∈ (firstGraphRestrict g d).vertices := ⟨hy.1,hh y hy.2⟩
    have he := graph_edge_iff hg hX hY
    change h.edge x y ↔ (x < d ∧ y < d ∧ g.edge x y) at he
    exact ⟨fun e => he.2 ⟨hX.2,hY.2,e⟩,fun e => (he.1 e).2.2⟩
  refine ⟨r,(firstGraphMerge_both hν g h hAgree).1,firstGraph_ext_edge ?_⟩
  funext x y
  apply propext
  change (x < d ∧ y < d ∧ (g.edge x y ∨ h.edge x y)) ↔ h.edge x y
  constructor
  · rintro ⟨hx,hy,he | he⟩
    · exact (graph_edge_iff hg ⟨(g.supported he).1,hx⟩ ⟨(g.supported he).2,hy⟩).2 ⟨hx,hy,he⟩
    · exact he
  · intro he
    exact ⟨hh _ (h.supported he).1,hh _ (h.supported he).2,Or.inr he⟩

theorem firstGraph_all_cut_short_partitions {J : Type u} (T : J → Type u)
    (K : (j : J) → T j → Type u)
    (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (owner : Rows) (base : V)
    (H : J → N) (hH : ∀ j, NamedTransitive (H j)) (M : (j : J) → ActualStation (H j))
    (δ : J → V) (code : G ↪ V) (hc : ∀ g v, v ∈ g.vertices → v < code g)
    (R : (j : J) → (i : T j) → K j i → PosetRO (Q × G))
    (hR : ∀ j i, (⨆ k, R j i k) = ⊤) (hJ : #J < ν) (hT : ∀ j, #(T j) < ν)
    (p : Q) (g : G)
    (hδ : ∀ j, condition p ≤ beq (M j).top (check (L (δ j))))
    (hO : ∀ j, condition p ≤ mem (check (ordPreset (succ ν).ord)) (M j).hull)
    (hA : ∀ j i, condition p ≤ mem (firstGraphPartitionAntichain (R j i) code) (M j).hull) :
    ∃ q ≤ p, ∃ h ≤ g,
      ∀ j i, ∃ k, (q,firstGraphRestrict h (δ j)) ∈ roSet (R j i k) := by
  let start : Q × G := (p,g)
  let D := Iic start
  let P (j : J) (r : D) : Prop := ∀ i : T j, ∃ k,
    (r.val.1,firstGraphRestrict r.val.2 (δ j)) ∈ roSet (R j i k)
  have hProduct : SparseSpectrum.ClosedBelow ν (Q × G) :=
    prep_firstGraph_closed hν (coherent_rows_closed_short hν)
  have hC := ShelahDensity.below_closed hProduct start
  have hd (j : J) (r : D) : ∃ r' ≤ r, P j r' := by
    have hp : condition r.val.1 ≤ condition p := condition_mono r.property.1
    let pre := firstGraphRestrict r.val.2 (δ j)
    obtain ⟨q,hq,h,hh,hPure,hTest⟩ := firstGraph_pure_short_named_partitions_at_station (K j)
      hν hων hGCH owner base (hH j) (M j) (δ j) code hc (R j) (hR j) (hT j)
      r.val.1 pre (firstGraphRestrict_pure r.val.2 (δ j))
      (hp.trans (hδ j)) (hp.trans (hO j)) (fun i => hp.trans (hA j i))
    obtain ⟨h',hh',he⟩ := firstGraph_lift_pure_restriction hν (δ j) r.val.2 h hh hPure
    let out : Q × G := (q,h')
    have hl : out ≤ r.val := ⟨hq,hh'⟩
    refine ⟨⟨out,hl.trans r.property⟩,hl,?_⟩
    intro i
    change ∃ k, (q,firstGraphRestrict h' (δ j)) ∈ roSet (R j i k)
    rw [he]
    exact hTest i
  have hm : ∀ j {r r' : D}, r' ≤ r → P j r → P j r' := by
    intro j r r' h ht i
    obtain ⟨k,hk⟩ := ht i
    have hle : (r'.val.1,firstGraphRestrict r'.val.2 (δ j)) ≤
        (r.val.1,firstGraphRestrict r.val.2 (δ j)) := ⟨h.1,firstGraphRestrict_mono (δ j) h.2⟩
    exact ⟨k,((R j i k) : LowerSet (Q × G)).lower hle hk⟩
  obtain ⟨r,hr,hP⟩ := meet_small_dense hC hJ P hd hm
    (⟨start,(by change start ≤ start; exact le_rfl)⟩ : D)
  exact ⟨r.val.1,r.property.1,r.val.2,r.property.2,hP⟩

end LockedRows



namespace EastonGround
open Set Order Cardinal
variable {P V E K : Type u} [Preorder P] [LinearOrder V]
local notation "B" => PosetRO P

def strictNamedStationCut (H : E → V → B) (x d : V) : B :=
  ⨆ z : {z : V // x < z ∧ z < d}, ⨆ e, H e z.val

noncomputable def namedCrossingHeight (H : E → V → B) (x z : V) : B := by
  classical
  exact if x < z then ⨆ e, H e z else ⊥

theorem strictNamedStationCut_witness (H : E → V → B) (e : E) (x z d : V)
    (h : x < z) (hd : z < d) : H e z ≤ strictNamedStationCut H x d :=
  le_iSup_of_le ⟨z,h,hd⟩ (le_iSup (fun t : E => H t z) e)

theorem strictNamedStationCut_read (H : E → V → B) (p : P) (x d z : V) (e : E)
    (hx : x < z) (hr : condition p ≤ leastRead (namedCrossingHeight H x) z ⊓ H e z) :
    condition p ⊓ strictNamedStationCut H x d =
      (by classical exact if z < d then condition p else ⊥) := by
  classical
  by_cases hd : z < d
  · rw [ite_eq_left hd]
    exact inf_eq_left.2 (hr.trans (inf_le_right.trans (strictNamedStationCut_witness H e x z d hx hd)))
  · rw [ite_eq_right hd]
    apply bot_unique
    unfold strictNamedStationCut
    rw [inf_iSup_eq]
    apply iSup_le
    intro a
    let Y := ⨆ t : Iio z, namedCrossingHeight H x t.val
    have hLt : a.val < z := a.property.2.trans_le (le_of_not_gt hd)
    have ha : (⨆ t, H t a.val) ≤ Y := by
      apply le_iSup_of_le (⟨a.val,hLt⟩ : Iio z)
      change _ ≤ namedCrossingHeight H x a.val
      rw [namedCrossingHeight,ite_eq_left a.property.1]
    have hp : condition p ≤ Yᶜ := hr.trans (inf_le_left.trans inf_le_right)
    exact (le_inf (inf_le_right.trans ha) (inf_le_left.trans hp)).trans
      (disjoint_iff_inf_le.1 disjoint_compl_right)

/-- Select the least actual height, not a particular representation of
the station order. Exact strict cutoff is then determined all at once. -/
theorem strictNamedStationCut_short_table [WellFoundedLT V] {ν : Cardinal.{u}}
    (hClosed : SparseSpectrum.ClosedBelow ν P) (hK : #K < ν)
    (H : E → V → B) (x : K → V) (p : P)
    (hTot : ∀ k, (⨆ z, namedCrossingHeight H (x k) z) = ⊤) :
    ∃ q ≤ p, ∃ e : K → E, ∃ z : K → V,
      (∀ k, x k < z k ∧ condition q ≤ H (e k) (z k)) ∧
      ∀ k d, condition q ⊓ strictNamedStationCut H (x k) d =
        (by classical exact if z k < d then condition q else ⊥) := by
  classical
  let C (k : K) (z : V) := namedCrossingHeight H (x k) z
  let F (k : K) (t : V × E) := leastRead (C k) t.1 ⊓ H t.2 t.1
  have ht (k : K) : (⨆ t, F k t) = ⊤ := by
    unfold F
    rw [iSup_prod]
    simp_rw [← inf_iSup_eq]
    have h (z : V) : leastRead (C k) z ⊓ (⨆ t, H t z) = leastRead (C k) z := by
      apply inf_eq_left.2
      apply (show leastRead (C k) z ≤ C k z from inf_le_left).trans
      change namedCrossingHeight H (x k) z ≤ _
      by_cases hd : x k < z
      · simpa only [namedCrossingHeight,ite_eq_left hd] using (le_refl (⨆ t, H t z))
      · rw [namedCrossingHeight,ite_eq_right hd]
        exact bot_le
    simp_rw [h]
    rw [leastRead_cover]
    exact hTot k
  obtain ⟨q,hq,f,hf⟩ := ro_decide_short ν hClosed hK F p (fun k => (ht k).symm ▸ le_top)
  have hx (k : K) : x k < (f k).1 := by
    by_contra h
    have hC : C k (f k).1 = ⊥ := by
      change namedCrossingHeight H (x k) (f k).1 = ⊥
      rw [namedCrossingHeight,ite_eq_right h]
    exact roSet_bot q ((condition_le_iff _ _).1
      ((hf k).trans (inf_le_left.trans ((show leastRead (C k) (f k).1 ≤ C k (f k).1 from inf_le_left).trans hC.le))))
  exact ⟨q,hq,fun k => (f k).2,fun k => (f k).1,fun k => ⟨hx k,(hf k).trans inf_le_right⟩,
    fun k d => strictNamedStationCut_read H q (x k) d (f k).1 (f k).2 (hx k) (hf k)⟩

end EastonGround

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

noncomputable def printedHeightTest {H : N} (M : V → ActualStation H) (e z : V) : B :=
  beq (M e).top (check (L z))

theorem printedBlockNext_gt (hν : ℵ₀ ≤ ν) (d : V) : d < printedBlockNext hν d := by
  change d.toOrd.val < (printedBlockNext hν d).toOrd.val
  rw [printedBlockNext_ord,← Order.succ_eq_add_one]
  exact Order.lt_succ_iff.2 le_rfl

theorem printedBlockNext_lt_iff (hν : ℵ₀ ≤ ν) (d e : V) :
    e < printedBlockNext hν d ↔ e ≤ d := by
  change (e.toOrd.val < (printedBlockNext hν d).toOrd.val) ↔ (e.toOrd.val ≤ d.toOrd.val)
  rw [printedBlockNext_ord,Order.lt_add_one_iff]

theorem printedHeightTest_cofinal (hν : ν.IsRegular) {H : N} {I : Type u}
    {params : I → N} {a : Rows} (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params a i (fun j => M j.val) (M i)) (x : V) :
    (⨆ z, namedCrossingHeight (printedHeightTest M) x z) = ⊤ := by
  classical
  let e := printedBlockNext hν.aleph0_le x
  have hx := ((hM e).atNonlimit (printedBlockNext_nonlimit hν.aleph0_le x)).2.2 x
    (printedBlockNext_gt hν.aleph0_le x).le
  have hCover : (⨆ y : V, printedHeightTest M e y) = ⊤ :=
    ordinal_name_cover (succ ν).ord (M e).top (M e).ordinal
  have hRead : mem (check (L x) : N) (M e).top =
      ⨆ y : V, printedHeightTest M e y ⊓ mem (check (L x) : N) (check (L y)) := by
    calc
      _ = (⨆ y : V, printedHeightTest M e y) ⊓ mem (check (L x)) (M e).top := by
        rw [hCover,top_inf_eq]
      _ = _ := by
        rw [iSup_inf_eq]
        apply iSup_congr
        intro y
        exact name_mem_context (show printedHeightTest M e y ≤ beq (M e).top (check (L y)) from le_rfl)
          (check (L x))
  rw [hRead] at hx
  apply top_unique
  apply hx.ge.trans
  apply iSup_le
  intro y
  rw [check_ordLabel_mem_exact]
  by_cases hxy : x < y
  · rw [ite_eq_left hxy,inf_top_eq]
    apply le_iSup_of_le y
    rw [namedCrossingHeight,ite_eq_left hxy]
    exact le_iSup (fun t : V => printedHeightTest M t y) e
  · rw [ite_eq_right hxy,inf_bot_eq]
    exact bot_le

theorem printed_strict_cut_small_table {K : Type u} (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {a : Rows} (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params a i (fun j => M j.val) (M i))
    (x : K → V) (hK : #K < ν) (p : Q) :
    ∃ q ≤ p, ∃ e : K → V, ∃ δ : K → V,
      (∀ k, x k < δ k ∧ condition q ≤ beq (M (e k)).top (check (L (δ k)))) ∧
      ∀ k d, condition q ⊓ strictNamedStationCut (printedHeightTest M) (x k) d =
        (by classical exact if δ k < d then condition q else ⊥) :=
  strictNamedStationCut_short_table (coherent_rows_closed_short hν) hK (printedHeightTest M) x p
    (fun k => printedHeightTest_cofinal hν M hM (x k))

end LockedRows


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Use two successive ordinary ordinal lookups. No designated
positive image tag or entire source-pair roster is required to
belong to each small station. -/
theorem actual_full_stations_with_source_pair_family (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (F : V × V → N) (a : Rows) (b : V) :
    ∃ H : N, ∃ M : V → ActualStation H,
      NamedTransitive H ∧
      (∀ e, mem (check (ordPreset (succ ν).ord)) (M e).hull = ⊤) ∧
      (∀ e x y, ordinalTrace L (M e).hull x ⊓ ordinalTrace L (M e).hull y ≤ mem (F (x,y)) (M e).hull) ∧
      ∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params a i (fun j => M j.val) (M i) := by
  let A (x : V) := namedFamilyValues (fun y => F (x,y))
  let D (x : V) := namedFamilyGraph L (fun y => F (x,y))
  let J : N := check (ordPreset (succ ν).ord)
  let I := ULift.{u} (Fin 5)
  let params (i : I) : N := match i.down.val with
    | 0 => J
    | 1 => namedFamilyValues A
    | 2 => namedFamilyGraph L A
    | 3 => namedFamilyValues D
    | _ => namedFamilyGraph L D
  have hI : #I ≤ ν := by
    change #(ULift.{u} (Fin 5)) ≤ ν
    simp only [mk_uLift,mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans hν.aleph0_le
  obtain ⟨H,M,hT,hHist,hSeed,hM⟩ := actual_full_station_sequence_constructed_ambient hν hGCH params hI a b
  have hh (e : V) (i : I) : mem (params i) (M e).hull = ⊤ :=
    top_unique ((hSeed i).ge.trans ((hM e).original i))
  refine ⟨H,M,hT,fun e => hh e (ULift.up 0),?_,I,params,hM⟩
  intro e x y
  let c := ordinalTrace L (M e).hull x ⊓ ordinalTrace L (M e).hull y
  have hA : c ≤ mem (A x) (M e).hull :=
    station_lookup_namedFamily (M e).elementary hT L A (ordLabel_inj _) x c inf_le_left
      (le_top.trans (hh e (ULift.up 1)).ge) (le_top.trans (hh e (ULift.up 2)).ge)
  have hD : c ≤ mem (D x) (M e).hull :=
    station_lookup_namedFamily (M e).elementary hT L D (ordLabel_inj _) x c inf_le_left
      (le_top.trans (hh e (ULift.up 3)).ge) (le_top.trans (hh e (ULift.up 4)).ge)
  exact station_lookup_namedFamily (M e).elementary hT L (fun z => F (x,z)) (ordLabel_inj _) y c
    inf_le_right hA hD

theorem firstGraph_all_source_pair_partitions (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V) (K : V × V → Type u)
    (R : (t : V × V) → K t → PosetRO (Q × G)) (hR : ∀ t, (⨆ k, R t k) = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H,
      NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ (T : Set (V × V)), #T < ν → ∀ (p : Q) (g : G),
        ∃ q ≤ p, ∃ h ≤ g,
          ∀ t ∈ T, ∀ (e d : V) (s : Q), s ≤ q →
            condition s ≤ printedHeightTest M e d → t.1 < d → t.2 < d →
              ∃ k : K t, (s,firstGraphRestrict h d) ∈ roSet (R t k) := by
  classical
  obtain ⟨code,hC⟩ := firstGraph_ordinal_codes_above_vertices hν hAt
  let F (t : V × V) := firstGraphPartitionAntichain (R t) code
  obtain ⟨H,M,hH,hJ,hF,I,params,hM⟩ := actual_full_stations_with_source_pair_family hν hGCH F owner base
  refine ⟨H,M,hH,⟨I,params,hM⟩,?_⟩
  intro T hT p g
  let src (t : T) := max t.val.1 t.val.2
  obtain ⟨p₀,hp₀,η,δ,hδ,hcut⟩ := printed_strict_cut_small_table hν M hM src hT p
  have hA (t : T) : condition p₀ ≤ mem (F t.val) (M (η t)).hull := by
    have hm (v : V) (hv : v < δ t) : condition p₀ ≤ ordinalTrace L (M (η t)).hull v := by
      have hSub : condition p₀ ≤ sub (check (L (δ t))) (M (η t)).top :=
        ((hδ t).2).trans (by rw [beq_iff]; exact inf_le_right)
      have hk := mem_congr_set (z := check (L v)) hSub
      rw [check_ordLabel_mem_exact,ite_eq_left hv,inf_top_eq] at hk
      exact hk.trans ((M (η t)).trace v).le
    exact (le_inf (hm t.val.1 ((le_max_left _ _).trans_lt (hδ t).1))
      (hm t.val.2 ((le_max_right _ _).trans_lt (hδ t).1))).trans
      (hF (η t) t.val.1 t.val.2)
  let T₀ (_ : T) := ULift.{u} Unit
  have ht : ∀ t : T, #(T₀ t) < ν := by
    intro t
    change #(ULift.{u} Unit) < ν
    rw [mk_uLift,mk_unit,Cardinal.lift_one]
    exact one_lt_aleph0.trans_le hν.aleph0_le
  obtain ⟨q,hq,h,hh,hSplit⟩ := firstGraph_all_cut_short_partitions T₀ (fun t _ => K t.val)
    hν hων hGCH owner base (fun _ => H) (fun _ => hH) (fun t => M (η t)) δ code hC
    (fun t _ => R t.val) (fun t _ => hR t.val) hT ht p₀ g
    (fun t => (hδ t).2) (fun t => le_top.trans (hJ (η t)).ge) (fun t _ => hA t)
  refine ⟨q,hq.trans hp₀,h,hh,?_⟩
  intro t htMem e d s hs hd hx hy
  let i : T := ⟨t,htMem⟩
  have hsrc : src i < d := max_lt hx hy
  have hs' : condition s ≤ condition p₀ := condition_mono (hs.trans hq)
  let d' := printedBlockNext hν.aleph0_le d
  have htest : condition s ≤ strictNamedStationCut (printedHeightTest M) (src i) d' :=
    hd.trans (strictNamedStationCut_witness (printedHeightTest M) e (src i) d d' hsrc
      (printedBlockNext_gt hν.aleph0_le d))
  have hδle : δ i ≤ d := by
    by_contra hbad
    have hn : ¬ δ i < d' := fun ht' => hbad ((printedBlockNext_lt_iff hν.aleph0_le d (δ i)).1 ht')
    have he := hcut i d'
    rw [ite_eq_right hn] at he
    exact roSet_bot s ((condition_le_iff _ _).1 ((le_inf hs' htest).trans he.le))
  obtain ⟨k,hk⟩ := hSplit i (ULift.up ())
  exact ⟨k,((R t k) : LowerSet (Q × G)).lower
    (show (s,firstGraphRestrict h d) ≤ (q,firstGraphRestrict h (δ i)) from
      ⟨hs,firstGraphRestrict_nested h hδle⟩) hk⟩

end LockedRows

namespace ShelahActual
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name LockedRows
variable {Rows P : Type u} [Preorder P] {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "A" => CoherentRows Rows ν
local notation "N" => Name (PosetRO A)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "Q" => A × FirstGraph V ν

/-- Precisely the first-component operation that must stay valid at an
actual named support iteration: change the preparation and original
host edge conditions, preserving the validity of any later prefix
names by strengthening. No assumption on the guest edge values. -/
structure PrefixHead (Rows P : Type u) [Preorder P] (ν : Cardinal.{u}) where
  read : P → CoherentRows Rows ν × FirstGraph (DeltaCount.Stage (succ ν)) ν
  mono : Monotone read
  lift : ∀ p q, q ≤ read p → ∃ r ≤ p, read r = q

noncomputable def PrefixHead.identity : PrefixHead Rows Q ν :=
  ⟨id,fun _ _ h => h,fun _ _ h => ⟨_,h,rfl⟩⟩

def PrefixHead.pull {S : Type u} [Preorder S] (f : PrefixHead Rows P ν)
    (g : S → P) (mono : Monotone g)
    (lift : ∀ s p, p ≤ g s → ∃ t ≤ s, g t = p) : PrefixHead Rows S ν where
  read s := f.read (g s)
  mono := f.mono.comp mono
  lift := by
    intro s a ha
    obtain ⟨p,hp,he⟩ := f.lift (g s) a ha
    obtain ⟨t,ht,hf⟩ := lift s p hp
    exact ⟨t,ht,hf ▸ he⟩

def PrefixHead.edge (f : PrefixHead Rows P ν) (x y : V) : PosetRO P :=
  ⨆ p : {p : P // (f.read p).2.edge x y}, condition p.val

theorem PrefixHead.edge_pos (f : PrefixHead Rows P ν) (p : P) {x y : V}
    (h : (f.read p).2.edge x y) : condition p ≤ f.edge x y :=
  le_iSup_of_le (⟨p,h⟩ : {p : P // (f.read p).2.edge x y}) le_rfl

theorem PrefixHead.edge_neg (f : PrefixHead Rows P ν) (p : P) {x y : V}
    (hx : x ∈ (f.read p).2.vertices) (hy : y ∈ (f.read p).2.vertices)
    (h : ¬ (f.read p).2.edge x y) : condition p ≤ (f.edge x y)ᶜ := by
  apply le_compl_iff_disjoint_right.2
  apply disjoint_iff_inf_le.2
  intro r hr
  have hh := (roSet_inf _ _ _).1 hr
  obtain ⟨s,hs,k,hk⟩ := (roSet_iSup _ _).1 hh.2 r le_rfl
  obtain ⟨w,hw,hwp⟩ := (lower_mem_double (principalDown P p) r).1 hh.1 s hs
  obtain ⟨z,hz,hzk⟩ := (lower_mem_double (principalDown P k.val) s).1 hk w hw
  exact False.elim (h ((graph_edge_iff (f.mono (hz.trans hwp)).2 hx hy).1
    (graph_edge_mono (f.mono hzk).2 k.property)))

noncomputable def PrefixHead.hostName (f : PrefixHead Rows P ν) : Name (PosetRO P) :=
  graphMatrix L f.edge

theorem PrefixHead.hostName_read (f : PrefixHead Rows P ν) (x y : V) :
    mem (pair (check (L x)) (check (L y))) f.hostName = f.edge x y :=
  ground_graphMatrix_read L (ordLabel_inj _) _ x y


end ShelahActual

namespace ShelahActual
open Set Cardinal Ordinal Order EastonGround
variable {P X : Type u} [Preorder P] {ν : Cardinal.{u}}

/-- Genuine ground short-atom stage over an actual proper prefix. Unary
and binary truths come from its actual RO algebra, and may be arbitrary
names. This includes the exact shape of §1.4(A)–(C): single-window
legality, conflicting pairs and jointly signed embedding atoms. -/
structure SignedStage (P X : Type u) [Preorder P] (ν : Cardinal.{u})
    (one : X → PosetRO P) (two : X → X → PosetRO P) where
  earlier : P
  atoms : Set X
  small : #atoms < ν
  allowed : ∀ x ∈ atoms, condition earlier ≤ one x
  together : ∀ x ∈ atoms, ∀ y ∈ atoms, condition earlier ≤ two x y

instance {one : X → PosetRO P} {two : X → X → PosetRO P} :
    Preorder (SignedStage P X ν one two) where
  le p q := p.earlier ≤ q.earlier ∧ q.atoms ⊆ p.atoms
  le_refl _ := ⟨le_rfl,Subset.rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem SignedStage.prefix_mono {one : X → PosetRO P} {two : X → X → PosetRO P} :
    Monotone (fun p : SignedStage P X ν one two => p.earlier) :=
  fun _ _ h => h.1

/-- Exact prefix refinement leaves every original atom unchanged. -/
theorem SignedStage.prefix_complete {one : X → PosetRO P} {two : X → X → PosetRO P}
    (p : SignedStage P X ν one two) (q : P) (hq : q ≤ p.earlier) :
    ∃ r ≤ p, r.earlier = q ∧ r.atoms = p.atoms := by
  let r : SignedStage P X ν one two :=
    ⟨q,p.atoms,p.small,fun x hx => (condition_mono hq).trans (p.allowed x hx),
      fun x hx y hy => (condition_mono hq).trans (p.together x hx y hy)⟩
  exact ⟨r,⟨hq,Subset.rfl⟩,rfl,rfl⟩

/-- Actual successor-stage short closure: the raw atom union works
because every forbidden pattern has at most two atoms. The older guest
names are not moved, and their truth is checked in the actual stronger
proper prefix. -/
theorem SignedStage.short_closed (hν : ν.IsRegular) (hP : SparseSpectrum.ClosedBelow ν P)
    (one : X → PosetRO P) (two : X → X → PosetRO P) :
    SparseSpectrum.ClosedBelow ν (SignedStage P X ν one two) := by
  intro o ho p hp
  have hO : #(o.ToType) < ν := (mk_toType o).trans_lt ho
  obtain ⟨q,hq⟩ := hP o ho (fun i => (p i).earlier) (fun _ _ h => (hp h).1)
  let S := ⋃ i, (p i).atoms
  have hS : #S < ν :=
    (card_iUnion_lt_iff_forall_of_isRegular hν hO).2 (fun i => (p i).small)
  let r : SignedStage P X ν one two :=
    { earlier := q
      atoms := S
      small := hS
      allowed := by
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.1 hx
        exact (condition_mono (hq i)).trans ((p i).allowed x hi)
      together := by
        intro x hx y hy
        obtain ⟨i,hi⟩ := mem_iUnion.1 hx
        obtain ⟨j,hj⟩ := mem_iUnion.1 hy
        have hi' := (hp (le_max_left i j)).2 hi
        have hj' := (hp (le_max_right i j)).2 hj
        exact (condition_mono (hq (max i j))).trans ((p (max i j)).together x hi' y hj') }
  exact ⟨r,fun i => ⟨hq i,fun z hz => mem_iUnion.2 ⟨i,hz⟩⟩⟩

end ShelahActual

namespace ShelahActual
open Cardinal Order EastonGround
variable {Rows P X : Type u} [Preorder P] {ν : Cardinal.{u}}

def SignedStage.prefixHead (f : PrefixHead Rows P ν)
    (one : X → PosetRO P) (two : X → X → PosetRO P) :
    PrefixHead Rows (SignedStage P X ν one two) ν :=
  f.pull (fun p => p.earlier) SignedStage.prefix_mono
    (fun p q h => by
      obtain ⟨r,hr,he,_⟩ := SignedStage.prefix_complete p q h
      exact ⟨r,hr,he⟩)

end ShelahActual


namespace ShelahActual
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name LockedRows
variable {Rows P : Type u} [Preorder P] {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "A" => CoherentRows Rows ν
local notation "N" => Name (PosetRO A)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Pull an actual prep truth through the complete proper-prefix map. -/
def PrefixHead.prepLower (C : PrefixHead Rows P ν) (b : PosetRO A) : LowerSet P :=
  ⟨{p | (C.read p).1 ∈ roSet b},fun x y h hr =>
    b.val.lower ((C.mono h).1 : (C.read y).1 ≤ (C.read x).1) hr⟩

def PrefixHead.prepPull (C : PrefixHead Rows P ν) (b : PosetRO A) : PosetRO P :=
  Heyting.Regular.toRegular (C.prepLower b)

theorem PrefixHead.prepPull_forces (C : PrefixHead Rows P ν) (b : PosetRO A) (p : P) :
    condition p ≤ C.prepPull b ↔ condition (C.read p).1 ≤ b := by
  rw [condition_le_iff,condition_le_iff]
  change p ∈ ((C.prepLower b)ᶜᶜ : LowerSet P) ↔ (C.read p).1 ∈ roSet b
  rw [lower_mem_double]
  constructor
  · intro h
    apply (regularize_roSet b _).1
    intro r hr
    obtain ⟨s,hs,he⟩ := C.lift p (r,(C.read p).2) ⟨hr,le_rfl⟩
    obtain ⟨t,ht,hb⟩ := h s hs
    have ht' : (C.read t).1 ≤ r := by
      rw [← show (C.read s).1 = r from congrArg Prod.fst he]
      exact (C.mono ht).1
    exact ⟨(C.read t).1,ht',show (C.read t).1 ∈ roSet b from hb⟩
  · intro h s hs
    exact ⟨s,le_rfl,show (C.read s).1 ∈ roSet b from b.val.lower (C.mono hs).1 h⟩

/-- Literal two kinds of stage atoms of Sh:175a §1.4(B). -/
inductive ExactAtom (Y : Type u) : Type u
  | image (source target : Y)
  | outside (target : Y)

noncomputable def stageOneTest (C : PrefixHead Rows P ν)
    {H : N} (M : V → ActualStation H) (a : ExactAtom V) : PosetRO P := by
  classical
  exact match a with
  | .image x y => if x < y then C.prepPull (printedAllowedValue M x (check (L y))) else ⊥
  | .outside _ => ⊤

noncomputable def stageTwoTest (C : PrefixHead Rows P ν) (R : Name (PosetRO P))
    (a b : ExactAtom V) : PosetRO P := by
  classical
  exact match a, b with
  | .image x z, .image y w =>
    if (x = y ↔ z = w) then
      let a := mem (pair (check (L x)) (check (L y))) R
      let b := C.edge z w
      (a ⇨ b) ⊓ (b ⇨ a)
    else ⊥
  | .image _ z, .outside w => if z = w then ⊥ else ⊤
  | .outside z, .image _ w => if z = w then ⊥ else ⊤
  | .outside _, .outside _ => ⊤

theorem equivBool_context {B : Type*} [BooleanAlgebra B] (c a b : B) :
    c ≤ (a ⇨ b) ⊓ (b ⇨ a) ↔ c ⊓ a = c ⊓ b := by
  simp only [le_inf_iff,le_himp_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact (le_inf inf_le_left h₁).antisymm (le_inf inf_le_left h₂)
  · intro h
    exact ⟨h.trans_le inf_le_right,h.symm.trans_le inf_le_right⟩

theorem stageTwoTest_maps (C : PrefixHead Rows P ν) (R : Name (PosetRO P))
    (p : P) (x y z w : V) :
    condition p ≤ stageTwoTest C R (.image x z) (.image y w) ↔
      (x = y ↔ z = w) ∧
        condition p ⊓ mem (pair (check (L x)) (check (L y))) R =
          condition p ⊓ C.edge z w := by
  classical
  by_cases h : (x = y ↔ z = w)
  · rw [stageTwoTest,ite_eq_left h]
    simp only [h,true_and]
    exact equivBool_context _ _ _
  · rw [stageTwoTest,ite_eq_right h]
    simp only [h,false_and]
    exact ⟨fun hb => roSet_bot p ((condition_le_iff _ _).1 hb),False.elim⟩

noncomputable abbrev LiteralSignedStage (C : PrefixHead Rows P ν)
    {H : N} (M : V → ActualStation H) (R : Name (PosetRO P)) :=
  SignedStage P (ExactAtom V) ν (stageOneTest C M) (stageTwoTest C R)

theorem literal_signed_stage_short_closed (hν : ν.IsRegular) (hP : SparseSpectrum.ClosedBelow ν P)
    (C : PrefixHead Rows P ν) {H : N} (M : V → ActualStation H) (R : Name (PosetRO P)) :
    SparseSpectrum.ClosedBelow ν (LiteralSignedStage C M R) :=
  SignedStage.short_closed hν hP _ _

noncomputable def literal_signed_stage_head (C : PrefixHead Rows P ν)
    {H : N} (M : V → ActualStation H) (R : Name (PosetRO P)) :
    PrefixHead Rows (LiteralSignedStage C M R) ν :=
  SignedStage.prefixHead C _ _

end ShelahActual


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

noncomputable def firstLiteralGuestBit (R : Name (PosetRO (Q × G))) (x y : V) : PosetRO (Q × G) :=
  mem (pair (check (L x)) (check (L y))) R

noncomputable def firstLiteralGuestPartition (R : Name (PosetRO (Q × G))) (t : V × V)
    (b : ULift.{u} Bool) : PosetRO (Q × G) :=
  if b.down then firstLiteralGuestBit R t.1 t.2 else (firstLiteralGuestBit R t.1 t.2)ᶜ

theorem firstLiteralGuestPartition_total (R : Name (PosetRO (Q × G))) (t : V × V) :
    (⨆ b, firstLiteralGuestPartition R t b) = ⊤ := by
  apply top_unique
  rw [← (sup_compl_eq_top : firstLiteralGuestBit R t.1 t.2 ⊔ (firstLiteralGuestBit R t.1 t.2)ᶜ = ⊤)]
  exact sup_le
    (le_iSup_of_le (ULift.up true) (show firstLiteralGuestBit R t.1 t.2 ≤
      firstLiteralGuestPartition R t (ULift.up true) from le_rfl))
    (le_iSup_of_le (ULift.up false) (show (firstLiteralGuestBit R t.1 t.2)ᶜ ≤
      firstLiteralGuestPartition R t (ULift.up false) from le_rfl))

/-- The source requirement in printed §1.13, for the first literal
signed prefix, does not drop any source test merely because a later
target atom is absent at the same height. -/
theorem actual_first_literal_signed_source_dense (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V) (R : Name (PosetRO (Q × G))) :
    ∃ H : N, ∃ M : V → ActualStation H,
      NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ p : LiteralSignedStage ID M R,
        ∃ q ≤ p, q.atoms = p.atoms ∧
          ∀ x y z w : V, ExactAtom.image x z ∈ q.atoms → ExactAtom.image y w ∈ q.atoms →
            ∀ (e d : V) (s : Q), s ≤ q.earlier.1 → condition s ≤ printedHeightTest M e d → x < d → y < d →
              let r := (s,firstGraphRestrict q.earlier.2 d)
              r ∈ roSet (firstLiteralGuestBit R x y) ∨ r ∈ roSet (firstLiteralGuestBit R x y)ᶜ := by
  classical
  obtain ⟨H,M,hH,hM,hAll⟩ := firstGraph_all_source_pair_partitions hν hων hGCH hAt owner base
    (fun _ => ULift.{u} Bool) (firstLiteralGuestPartition R) (firstLiteralGuestPartition_total R)
  refine ⟨H,M,hH,hM,?_⟩
  intro p
  let readSource : ExactAtom V → V := fun a => match a with
    | .image s _ => s
    | .outside _ => base
  let f (t : p.atoms × p.atoms) := (readSource t.1.val,readSource t.2.val)
  let T := range f
  have hT : #T < ν := mk_range_le.trans_lt (by
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le p.small p.small)
  obtain ⟨a,ha,g,hg,hFront⟩ := hAll T hT p.earlier.1 p.earlier.2
  obtain ⟨q,hq,hP,hAtoms⟩ := SignedStage.prefix_complete p (a,g) ⟨ha,hg⟩
  refine ⟨q,hq,hAtoms,?_⟩
  intro x y z w hx hy e d s hs hd hxd hyd
  rw [hAtoms] at hx hy
  have hPair : (x,y) ∈ T := ⟨(⟨ExactAtom.image x z,hx⟩,⟨ExactAtom.image y w,hy⟩),rfl⟩
  have hs' : s ≤ a := by simpa only [hP] using hs
  obtain ⟨k,hk⟩ := hFront (x,y) hPair e d s hs' hd hxd hyd
  change (s,firstGraphRestrict q.earlier.2 d) ∈ roSet (firstLiteralGuestBit R x y) ∨
    (s,firstGraphRestrict q.earlier.2 d) ∈ roSet (firstLiteralGuestBit R x y)ᶜ
  rw [hP]
  cases k with
  | up k =>
    cases k
    · exact Or.inr hk
    · exact Or.inl hk

end LockedRows



namespace ShelahActual
open Set Cardinal Order
variable {V : Type u} {ν : Cardinal.{u}}

def ExactAtom.targetVertex : ExactAtom V → V
  | .image _ t => t
  | .outside t => t

def firstGraphEnsureVertices (hν : ν.IsRegular) (S : Set V) (hS : #S < ν)
    (g : FirstGraph V ν) : FirstGraph V ν where
  vertices := g.vertices ∪ S
  small := (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le g.small hS)
  edge x y := g.edge x y ∨ (x = y ∧ x ∈ S)
  supported := by
    rintro x y (h | ⟨rfl,h⟩)
    · exact ⟨Or.inl (g.supported h).1,Or.inl (g.supported h).2⟩
    · exact ⟨Or.inr h,Or.inr h⟩
  symmetric := by
    rintro x y (h | ⟨rfl,h⟩)
    · exact Or.inl (g.symmetric h)
    · exact Or.inr ⟨rfl,h⟩
  reflexive := by
    rintro x (h | h)
    · exact Or.inl (g.reflexive h)
    · exact Or.inr ⟨rfl,h⟩

theorem firstGraphEnsureVertices_le (hν : ν.IsRegular) (S : Set V) (hS : #S < ν) (g : FirstGraph V ν) :
    firstGraphEnsureVertices hν S hS g ≤ g := by
  refine ⟨fun _ e => Or.inl e,fun x hx y _ => ?_⟩
  exact ⟨fun e => e.elim id (fun ⟨heq,_⟩ => heq ▸ g.reflexive hx),Or.inl⟩

end ShelahActual

namespace EastonGround
open Order
variable {P : Type u} [Preorder P]

theorem equal_decided_bits_of_extension (p q : P) (A B : PosetRO P) (hpq : p ≤ q)
    (he : condition p ⊓ A = condition p ⊓ B)
    (ha : condition q ≤ A ∨ condition q ≤ Aᶜ) (hb : condition q ≤ B ∨ condition q ≤ Bᶜ) :
    condition q ⊓ A = condition q ⊓ B := by
  have h0 := condition_mono hpq
  have zero {D : PosetRO P} (h : condition q ≤ Dᶜ) : condition q ⊓ D = ⊥ :=
    bot_unique ((inf_le_inf h le_rfl).trans (disjoint_iff_inf_le.1 disjoint_compl_left))
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [inf_eq_left.2 ha,inf_eq_left.2 hb]
  · have he' := he
    rw [inf_eq_left.2 (h0.trans ha)] at he'
    have hc : condition p ≤ B := he'.le.trans inf_le_right
    exact (roSet_bot p ((condition_le_iff _ _).1
      ((le_inf hc (h0.trans hb)).trans (disjoint_iff_inf_le.1 disjoint_compl_right)))).elim
  · have he' := he.symm
    rw [inf_eq_left.2 (h0.trans hb)] at he'
    have hc : condition p ≤ A := he'.le.trans inf_le_right
    exact (roSet_bot p ((condition_le_iff _ _).1
      ((le_inf hc (h0.trans ha)).trans (disjoint_iff_inf_le.1 disjoint_compl_right)))).elim
  · rw [zero ha,zero hb]

end EastonGround

namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 700000 in
theorem firstLiteralHostBit_decision (p : Q × G) (z w : V)
    (hz : z ∈ p.2.vertices) (hw : w ∈ p.2.vertices) :
    condition p ≤ PrefixHead.edge ID z w ∨ condition p ≤ (PrefixHead.edge ID z w)ᶜ := by
  by_cases h : p.2.edge z w
  · exact Or.inl (PrefixHead.edge_pos ID p h)
  · exact Or.inr (PrefixHead.edge_neg ID p hz hw h)

theorem firstLiteral_atom_source_lt {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) {x z : V}
    (h : ExactAtom.image x z ∈ p.atoms) : x < z := by
  classical
  by_contra hn
  have hc := p.allowed _ h
  rw [stageOneTest,ite_eq_right hn] at hc
  exact roSet_bot p.earlier ((condition_le_iff _ _).1 hc)

theorem firstLiteral_stageOne_cut {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R)
    (d : V) {a : ExactAtom V} (ha : a ∈ p.atoms) :
    condition (p.earlier.1,firstGraphRestrict p.earlier.2 d) ≤ stageOneTest ID M a := by
  cases a with
  | outside z =>
    rw [stageOneTest]
    exact le_top
  | image x z =>
    classical
    have hx := firstLiteral_atom_source_lt p ha
    have h := p.allowed _ ha
    rw [stageOneTest,ite_eq_left hx] at h ⊢
    apply (PrefixHead.prepPull_forces ID _ _).2
    exact (PrefixHead.prepPull_forces ID _ p.earlier).1 h

set_option maxHeartbeats 700000 in
theorem firstLiteral_stageTwo_cut_maps {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R)
    (d x y z w : V) (hx : ExactAtom.image x z ∈ p.atoms) (hy : ExactAtom.image y w ∈ p.atoms)
    (hz : z ∈ (firstGraphRestrict p.earlier.2 d).vertices)
    (hw : w ∈ (firstGraphRestrict p.earlier.2 d).vertices)
    (hSrc : let r := (p.earlier.1,firstGraphRestrict p.earlier.2 d)
      r ∈ roSet (firstLiteralGuestBit R x y) ∨ r ∈ roSet (firstLiteralGuestBit R x y)ᶜ) :
    condition (p.earlier.1,firstGraphRestrict p.earlier.2 d) ≤
      stageTwoTest ID R (.image x z) (.image y w) := by
  let r := (p.earlier.1,firstGraphRestrict p.earlier.2 d)
  have hle : p.earlier ≤ r := ⟨le_rfl,firstGraphRestrict_weaker p.earlier.2 d⟩
  have h := (stageTwoTest_maps ID R p.earlier x y z w).1 (p.together _ hx _ hy)
  have hS : condition r ≤ firstLiteralGuestBit R x y ∨ condition r ≤ (firstLiteralGuestBit R x y)ᶜ :=
    hSrc.imp (condition_le_iff _ _).2 (condition_le_iff _ _).2
  have hH := firstLiteralHostBit_decision r z w hz hw
  exact (stageTwoTest_maps ID R r x y z w).2
    ⟨h.1,equal_decided_bits_of_extension p.earlier r _ _ hle h.2 hS hH⟩

def firstLiteralKeptAtoms (S : Set (ExactAtom V)) (δ : S → V) (d : V) : Set (ExactAtom V) :=
  {a | ∃ h : a ∈ S, δ ⟨a,h⟩ < d}

theorem firstLiteralKeptAtoms_subset (S : Set (ExactAtom V)) (δ : S → V) (d : V) :
    firstLiteralKeptAtoms S δ d ⊆ S := by
  rintro a ⟨h,_⟩
  exact h

theorem firstLiteral_all_cuts_legal {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R)
    (e δ : p.atoms → V)
    (hδ : ∀ a : p.atoms, a.val.targetVertex < δ a ∧
      condition p.earlier.1 ≤ printedHeightTest M (e a) (δ a))
    (hHost : ∀ a ∈ p.atoms, a.targetVertex ∈ p.earlier.2.vertices)
    (hSrc : ∀ x y z w : V, ExactAtom.image x z ∈ p.atoms → ExactAtom.image y w ∈ p.atoms →
      ∀ i d : V, condition p.earlier.1 ≤ printedHeightTest M i d → x < d → y < d →
        let q := (p.earlier.1,firstGraphRestrict p.earlier.2 d)
        q ∈ roSet (firstLiteralGuestBit R x y) ∨ q ∈ roSet (firstLiteralGuestBit R x y)ᶜ)
    (d : V) :
    ∃ r : LiteralSignedStage ID M R,
      r.earlier = (p.earlier.1,firstGraphRestrict p.earlier.2 d) ∧
      r.atoms = firstLiteralKeptAtoms p.atoms δ d := by
  classical
  let q := (p.earlier.1,firstGraphRestrict p.earlier.2 d)
  let A := firstLiteralKeptAtoms p.atoms δ d
  have hA : A ⊆ p.atoms := firstLiteralKeptAtoms_subset p.atoms δ d
  have compatible (a b : ExactAtom V) (ha : a ∈ A) (hb : b ∈ A) :
      condition q ≤ stageTwoTest ID R a b := by
    have ha₀ := hA ha
    have hb₀ := hA hb
    cases a with
    | outside z =>
      cases b with
      | outside w =>
        rw [stageTwoTest]
        exact le_top
      | image y w =>
        have hc := p.together _ ha₀ _ hb₀
        rw [stageTwoTest] at hc ⊢
        by_cases he : z = w
        · rw [ite_eq_left he] at hc
          exact (roSet_bot p.earlier ((condition_le_iff _ _).1 hc)).elim
        · rw [ite_eq_right he]
          exact le_top
    | image x z =>
      cases b with
      | outside w =>
        have hc := p.together _ ha₀ _ hb₀
        rw [stageTwoTest] at hc ⊢
        by_cases he : z = w
        · rw [ite_eq_left he] at hc
          exact (roSet_bot p.earlier ((condition_le_iff _ _).1 hc)).elim
        · rw [ite_eq_right he]
          exact le_top
      | image y w =>
        obtain ⟨hxAtom,hxD⟩ := ha
        obtain ⟨hyAtom,hyD⟩ := hb
        let u : p.atoms := ⟨ExactAtom.image x z,hxAtom⟩
        let v : p.atoms := ⟨ExactAtom.image y w,hyAtom⟩
        have hz : z < δ u := (hδ u).1
        have hw : w < δ v := (hδ v).1
        have hxz := firstLiteral_atom_source_lt p hxAtom
        have hyw := firstLiteral_atom_source_lt p hyAtom
        have hzD : z ∈ (firstGraphRestrict p.earlier.2 d).vertices :=
          ⟨hHost _ hxAtom,hz.trans hxD⟩
        have hwD : w ∈ (firstGraphRestrict p.earlier.2 d).vertices :=
          ⟨hHost _ hyAtom,hw.trans hyD⟩
        have decision : q ∈ roSet (firstLiteralGuestBit R x y) ∨ q ∈ roSet (firstLiteralGuestBit R x y)ᶜ := by
          rcases le_total (δ u) (δ v) with h | h
          · have h' := hSrc x y z w hxAtom hyAtom (e v) (δ v) (hδ v).2
                (hxz.trans (hz.trans_le h)) (hyw.trans hw)
            have hle : q ≤ (p.earlier.1,firstGraphRestrict p.earlier.2 (δ v)) :=
              ⟨le_rfl,firstGraphRestrict_nested p.earlier.2 hyD.le⟩
            exact h'.imp (fun a => ((firstLiteralGuestBit R x y) : LowerSet (Q × G)).lower hle a)
              (fun a => (((firstLiteralGuestBit R x y)ᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower hle a)
          · have h' := hSrc x y z w hxAtom hyAtom (e u) (δ u) (hδ u).2
                (hxz.trans hz) (hyw.trans (hw.trans_le h))
            have hle : q ≤ (p.earlier.1,firstGraphRestrict p.earlier.2 (δ u)) :=
              ⟨le_rfl,firstGraphRestrict_nested p.earlier.2 hxD.le⟩
            exact h'.imp (fun a => ((firstLiteralGuestBit R x y) : LowerSet (Q × G)).lower hle a)
              (fun a => (((firstLiteralGuestBit R x y)ᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower hle a)
        exact firstLiteral_stageTwo_cut_maps p d x y z w hxAtom hyAtom hzD hwD decision
  exact ⟨⟨q,A,(mk_le_mk_of_subset hA).trans_lt p.small,
    fun a ha => firstLiteral_stageOne_cut p d (hA ha),fun a ha b hb => compatible a b ha hb⟩,rfl,rfl⟩

end LockedRows


namespace LockedRows
open Set Cardinal Order Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

/-- For the first signed stage, literal §1.13(i) and its independent
source-pair decision clause hold on a dense set. The raw signed atom
set is unchanged, and all target cuts are the strict actual named
station cuts of §1.13, not merely vertex-height restrictions. -/
theorem first_literal_D_two_dense (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V) (R : Name (PosetRO (Q × G))) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ p : LiteralSignedStage ID M R,
        ∃ q ≤ p, q.atoms = p.atoms ∧
          (∀ d : V, ∃ r : LiteralSignedStage ID M R,
            r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
            r.atoms = {a | a ∈ q.atoms ∧ condition q.earlier.1 ≤
              strictNamedStationCut (printedHeightTest M) a.targetVertex d}) ∧
          ∀ x y z w : V, ExactAtom.image x z ∈ q.atoms → ExactAtom.image y w ∈ q.atoms →
            ∀ (e d : V) (s : Q), s ≤ q.earlier.1 → condition s ≤ printedHeightTest M e d → x < d → y < d →
              let r := (s,firstGraphRestrict q.earlier.2 d)
              r ∈ roSet (firstLiteralGuestBit R x y) ∨ r ∈ roSet (firstLiteralGuestBit R x y)ᶜ := by
  classical
  obtain ⟨H,M,hH,⟨I,params,hM⟩,hD⟩ := actual_first_literal_signed_source_dense hν hων hGCH hAt owner base R
  refine ⟨H,M,hH,⟨I,params,hM⟩,?_⟩
  intro p
  let target (a : p.atoms) := a.val.targetVertex
  let S := range target
  have hS : #S < ν := mk_range_le.trans_lt p.small
  obtain ⟨p₀,hp₀,e,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν M hM target p.small p.earlier.1
  let g₀ := firstGraphEnsureVertices hν S hS p.earlier.2
  obtain ⟨p₁,hp₁,hCode,hA₁⟩ := SignedStage.prefix_complete p (p₀,g₀)
    ⟨hp₀,firstGraphEnsureVertices_le hν S hS p.earlier.2⟩
  obtain ⟨q,hq,hAq,hSrc⟩ := hD p₁
  have hAtoms := hAq.trans hA₁
  have hPrep : q.earlier.1 ≤ p₀ := by
    have h := hq.1.1
    rw [hCode] at h
    exact h
  have hGraph : q.earlier.2 ≤ g₀ := by
    have h := hq.1.2
    rw [hCode] at h
    exact h
  let f (a : q.atoms) : p.atoms := ⟨a.val,by simpa only [← hAtoms] using a.property⟩
  let eqn (a : q.atoms) := e (f a)
  let depth (a : q.atoms) := δ (f a)
  have hSlot (a : q.atoms) : a.val.targetVertex < depth a ∧
      condition q.earlier.1 ≤ printedHeightTest M (eqn a) (depth a) :=
    ⟨(hδ (f a)).1,(condition_mono hPrep).trans (hδ (f a)).2⟩
  have hHost : ∀ a ∈ q.atoms, a.targetVertex ∈ q.earlier.2.vertices := by
    intro a ha
    exact graph_vertices_mono hGraph (Or.inr ⟨f ⟨a,ha⟩,rfl⟩)
  refine ⟨q,hq.trans hp₁,hAtoms,?_,hSrc⟩
  intro d
  obtain ⟨r,hr,hA⟩ := firstLiteral_all_cuts_legal q eqn depth hSlot hHost
    (fun x y z w hx hy i d hi hx' hy' => hSrc x y z w hx hy i d q.earlier.1 le_rfl hi hx' hy') d
  refine ⟨r,hr,hA.trans ?_⟩
  ext a
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨h,(condition_mono hPrep).trans ?_⟩
    have ht := hRead (f ⟨a,h⟩) d
    change condition p₀ ⊓ strictNamedStationCut (printedHeightTest M) a.targetVertex d =
      (if depth ⟨a,h⟩ < d then condition p₀ else ⊥) at ht
    rw [ite_eq_left hd] at ht
    exact inf_eq_left.1 ht
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    by_contra hd
    have ht := hRead (f ⟨a,h⟩) d
    change condition p₀ ⊓ strictNamedStationCut (printedHeightTest M) a.targetVertex d =
      (if depth ⟨a,h⟩ < d then condition p₀ else ⊥) at ht
    rw [ite_eq_right hd] at ht
    exact roSet_bot q.earlier.1 ((condition_le_iff _ _).1
      ((le_inf (condition_mono hPrep) hs).trans ht.le))

end LockedRows


namespace ShelahActual
open Set Cardinal Order EastonGround SparseSpectrum
variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] {ν : Cardinal.{u}}
local notation "G" => FirstGraph V ν

/-- Short increasing-vertex fusion. The actual graph at a stage is
the union of the prior induced graphs, so no closure operation adds
any uncontrolled vertex above the next cut. -/
theorem firstGraph_increasing_plant_fusion (hν : ν.IsRegular) (hP : ClosedBelow ν P)
    (S : Set V) (hS : #S < ν) (D : S → P × G → Prop)
    (hMono : ∀ i {p q}, q ≤ p → D i p → D i q) (p₀ : P)
    (hStep : ∀ (i : S) (p : P) (g : G), p ≤ p₀ →
      (∀ v ∈ g.vertices, v < i.val) →
      (∀ j : S, j < i → D j (p,g)) →
      ∃ q : P × G, q ≤ (p,g) ∧
        (∀ v ∈ q.2.vertices, v ≤ i.val) ∧ D i q) :
    ∃ q : P × G, q.1 ≤ p₀ ∧ ∀ i, D i q := by
  classical
  let empty : G :=
    { vertices := ∅
      small := (Cardinal.mk_eq_zero_iff.2 ⟨fun x : (∅ : Set V) => x.property⟩)
        ▸ aleph0_pos.trans_le hν.aleph0_le
      edge := fun _ _ => False
      supported := fun h => h.elim
      symmetric := id
      reflexive := fun h => h.elim }
  let Good (i : S) (a : ∀ j : S, j < i → P × G) (q : P × G) : Prop :=
    q.1 ≤ p₀ ∧ (∀ v ∈ q.2.vertices, v ≤ i.val) ∧ D i q ∧ ∀ j (h : j < i), q ≤ a j h
  let chooseStage (i : S) (a : ∀ j : S, j < i → P × G) : P × G :=
    if h : ∃ q, Good i a q then Classical.choose h else (p₀,empty)
  let F : S → P × G := wellFounded_lt.fix chooseStage
  have hUnfold (i : S) : F i = chooseStage i (fun j _ => F j) :=
    wellFounded_lt.fix_eq chooseStage i
  have hAll (i : S) : Good i (fun j _ => F j) (F i) := by
    induction i using (wellFounded_lt (α := S)).induction with
    | h i ih =>
      let T := Iio i
      have hT : #T < ν := (mk_subtype_le _).trans_lt hS
      have hAnti : Antitone (fun j : T => F j.val) := by
        intro a b hab
        change (a.val : S) ≤ b.val at hab
        rcases hab.eq_or_lt with h | h
        · change F b.val ≤ F a.val
          rw [h]
        · exact (ih b.val b.property).2.2.2 a.val h
      obtain ⟨p,hp₀,hp⟩ := lowerBound_below_wellOrder hP hT (fun j : T => (F j.val).1)
        (fun a b h => (hAnti h).1) (base := p₀) (fun j => (ih j.val j.property).1)
      let g := graphUnion hν hT (fun j : T => (F j.val).2)
      have hGraph (j : T) : g ≤ (F j.val).2 := by
        apply graphUnion_stronger hν hT (fun j : T => (F j.val).2) _ j
        intro x y
        exact ⟨max x y,(hAnti (le_max_left x y)).2,(hAnti (le_max_right x y)).2⟩
      have hPure : ∀ v ∈ g.vertices, v < i.val := by
        intro v hv
        obtain ⟨j,hj⟩ := mem_iUnion.1 hv
        exact ((ih j.val j.property).2.1 v hj).trans_lt j.property
      have hPrev : ∀ j : S, j < i → D j (p,g) := fun j hj =>
        hMono j ⟨hp ⟨j,hj⟩,hGraph ⟨j,hj⟩⟩ (ih j hj).2.2.1
      obtain ⟨q,hq,hqPure,hD⟩ := hStep i p g hp₀ hPure hPrev
      have hOk : ∃ q, Good i (fun j _ => F j) q :=
        ⟨q,hq.1.trans hp₀,hqPure,hD,fun j hj => hq.trans ⟨hp ⟨j,hj⟩,hGraph ⟨j,hj⟩⟩⟩
      rw [hUnfold]
      simpa only [chooseStage,dite_eq_left hOk] using Classical.choose_spec hOk
  have hAnti : Antitone F := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hAll j).2.2.2 i h
  obtain ⟨p,hp₀,hp⟩ := lowerBound_below_wellOrder hP hS (fun i => (F i).1)
    (fun _ _ h => (hAnti h).1) (base := p₀) (fun i => (hAll i).1)
  let g := graphUnion hν hS (fun i : S => (F i).2)
  have hg (i : S) : g ≤ (F i).2 := by
    apply graphUnion_stronger hν hS (fun i : S => (F i).2) _ i
    intro x y
    exact ⟨max x y,(hAnti (le_max_left x y)).2,(hAnti (le_max_right x y)).2⟩
  exact ⟨(p,g),hp₀,fun i => hMono i ⟨hp i,hg i⟩ (hAll i).2.2.1⟩

end ShelahActual


namespace ShelahActual
open Set Cardinal Order
variable {V : Type u} [LinearOrder V] {ν : Cardinal.{u}}

def firstGraphRestrictClosed (g : FirstGraph V ν) (d : V) : FirstGraph V ν where
  vertices := g.vertices ∩ Iic d
  small := (mk_le_mk_of_subset inter_subset_left).trans_lt g.small
  edge x y := x ≤ d ∧ y ≤ d ∧ g.edge x y
  supported := fun h => ⟨⟨(g.supported h.2.2).1,h.1⟩,⟨(g.supported h.2.2).2,h.2.1⟩⟩
  symmetric := fun h => ⟨h.2.1,h.1,g.symmetric h.2.2⟩
  reflexive := fun h => ⟨h.2,h.2,g.reflexive h.1⟩

theorem firstGraphRestrictClosed_weaker (g : FirstGraph V ν) (d : V) :
    g ≤ firstGraphRestrictClosed g d := by
  refine ⟨inter_subset_left,fun _ hx _ hy => ?_⟩
  exact ⟨fun e => ⟨hx.2,hy.2,e⟩,fun e => e.2.2⟩

theorem firstGraphRestrictClosed_before (g : FirstGraph V ν) {d e : V} (h : d < e) :
    firstGraphRestrict g e ≤ firstGraphRestrictClosed g d := by
  refine ⟨fun _ hx => ⟨hx.1,hx.2.trans_lt h⟩,fun _ hx _ hy => ?_⟩
  exact ⟨fun he => ⟨hx.2,hy.2,he.2.2⟩,fun he => ⟨hx.2.trans_lt h,hy.2.trans_lt h,he.2.2⟩⟩

theorem firstGraphRestrict_of_pure (g : FirstGraph V ν) (d : V)
    (hg : ∀ v ∈ g.vertices, v < d) : firstGraphRestrict g d = g := by
  apply firstGraph_ext_edge
  funext x y
  apply propext
  exact ⟨fun h => h.2.2,fun h => ⟨hg x (g.supported h).1,hg y (g.supported h).2,h⟩⟩

/-- At a new vertex, the only old induced constraints are the
incident signs in the old graph. This preserves even absent edges. -/
theorem graphPlant_extends_closed_cut (hν : ν.IsRegular) (g h : FirstGraph V ν) (z : V)
    (s : V → Prop) (hBelow : g ≤ firstGraphRestrict h z) (hPure : ∀ x ∈ g.vertices, x < z)
    (hSign : z ∈ h.vertices → ∀ x ∈ h.vertices, x < z → (s x ↔ h.edge z x)) :
    graphPlant hν g z s ≤ firstGraphRestrictClosed h z := by
  have hz : z ∉ g.vertices := fun hz => lt_irrefl z (hPure z hz)
  have hg := graphPlant_stronger hν g hz s
  have old {x : V} (hx : x ∈ h.vertices) (hlt : x < z) : x ∈ g.vertices :=
    hBelow.1 ⟨hx,hlt⟩
  have hw {x : V} (hx : x ∈ (firstGraphRestrictClosed h z).vertices) :
      x ∈ (graphPlant hν g z s).vertices := by
    rcases hx.2.eq_or_lt with he | he
    · exact he ▸ mem_insert z g.vertices
    · exact hg.1 (old hx.1 he)
  refine ⟨fun _ => hw,fun x hx y hy => ?_⟩
  change (graphPlant hν g z s).edge x y ↔ (x ≤ z ∧ y ≤ z ∧ h.edge x y)
  suffices hEq : (graphPlant hν g z s).edge x y ↔ h.edge x y from
    ⟨fun e => ⟨hx.2,hy.2,hEq.1 e⟩,fun e => hEq.2 e.2.2⟩
  rcases hx.2.eq_or_lt with he | hxl
  · subst x
    rcases hy.2.eq_or_lt with he | hyl
    · subst y
      exact ⟨fun _ => h.reflexive hx.1,fun _ => (graphPlant hν g z s).reflexive (hw hx)⟩
    · exact (graphPlant_sign hν g hz (old hy.1 hyl) s).trans (hSign hx.1 y hy.1 hyl)
  · rcases hy.2.eq_or_lt with he | hyl
    · subst y
      exact ⟨fun e => h.symmetric ((hSign hy.1 x hx.1 hxl).1
        ((graphPlant_sign hν g hz (old hx.1 hxl) s).1 ((graphPlant hν g z s).symmetric e))),
        fun e => (graphPlant hν g z s).symmetric ((graphPlant_sign hν g hz (old hx.1 hxl) s).2
          ((hSign hy.1 x hx.1 hxl).2 (h.symmetric e)))⟩
    · exact (graph_edge_iff hg (old hx.1 hxl) (old hy.1 hyl)).trans
        ((graph_edge_iff hBelow ⟨hx.1,hxl⟩ ⟨hy.1,hyl⟩).trans
          ⟨fun e => e.2.2,fun e => ⟨hxl,hyl,e⟩⟩)

end ShelahActual


namespace ShelahActual
open Set Order Cardinal
variable {V : Type u} [LinearOrder V] {ν : Cardinal.{u}}

theorem firstGraph_extends_when_all_closed_cuts (g h : FirstGraph V ν)
    (hs : ∀ z ∈ h.vertices, g ≤ firstGraphRestrictClosed h z) : g ≤ h := by
  have hv (z : V) (hz : z ∈ h.vertices) : z ∈ g.vertices := (hs z hz).1 ⟨hz,le_rfl⟩
  refine ⟨hv,fun x hx y hy => ?_⟩
  let z := max x y
  have hz : z ∈ h.vertices := by
    rcases le_total x y with hxy | hyx
    · simpa only [z,max_eq_right hxy] using hy
    · simpa only [z,max_eq_left hyx] using hx
  exact (graph_edge_iff (hs z hz) ⟨hx,le_max_left _ _⟩ ⟨hy,le_max_right _ _⟩).trans
    ⟨fun e => e.2.2,fun e => ⟨le_max_left _ _,le_max_right _ _,e⟩⟩

theorem firstGraph_extends_open_cut_of_previous (g h : FirstGraph V ν) (d : V)
    (hs : ∀ z ∈ h.vertices, z < d → g ≤ firstGraphRestrictClosed h z) :
    g ≤ firstGraphRestrict h d := by
  refine ⟨fun z hz => (hs z hz.1 hz.2).1 ⟨hz.1,le_rfl⟩,fun x hx y hy => ?_⟩
  let z := max x y
  have hz : z ∈ h.vertices := by
    rcases le_total x y with hxy | hyx
    · simpa only [z,max_eq_right hxy] using hy.1
    · simpa only [z,max_eq_left hyx] using hx.1
  have he := graph_edge_iff (hs z hz (max_lt hx.2 hy.2))
    ⟨hx.1,le_max_left _ _⟩ ⟨hy.1,le_max_right _ _⟩
  exact he.trans ⟨fun e => ⟨hx.2,hy.2,e.2.2⟩,fun e => ⟨le_max_left _ _,le_max_right _ _,e.2.2⟩⟩

end ShelahActual


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν

/-- All-cut source decisions supply a pure single-station refinement
for an arbitrary already-pure trunk. The graph outside the cut is
not used. In particular it must not be planted prematurely. -/
theorem firstGraph_pure_source_partition_of_all_cuts {H : N} (M : V → ActualStation H)
    (K : V × V → Type u) (R : (t : V × V) → K t → PosetRO (Q × G))
    (hAll : ∀ (T : Set (V × V)), #T < ν → ∀ (p : Q) (g : G),
      ∃ q ≤ p, ∃ h ≤ g,
        ∀ t ∈ T, ∀ (e d : V) (s : Q), s ≤ q →
          condition s ≤ printedHeightTest M e d → t.1 < d → t.2 < d →
          ∃ k : K t, (s,firstGraphRestrict h d) ∈ roSet (R t k))
    (T : Set (V × V)) (hT : #T < ν) (e d : V) (p : Q) (g : G)
    (hδ : condition p ≤ printedHeightTest M e d)
    (hPure : ∀ v ∈ g.vertices, v < d)
    (hSrc : ∀ t ∈ T, t.1 < d ∧ t.2 < d) :
    ∃ q ≤ p, ∃ h ≤ g, (∀ v ∈ h.vertices, v < d) ∧
      ∀ t ∈ T, ∃ k : K t, (q,h) ∈ roSet (R t k) := by
  obtain ⟨q,hq,h,hh,hRead⟩ := hAll T hT p g
  have hh' := firstGraphRestrict_mono d hh
  rw [firstGraphRestrict_of_pure g d hPure] at hh'
  refine ⟨q,hq,firstGraphRestrict h d,hh',firstGraphRestrict_pure h d,?_⟩
  intro t ht
  exact hRead t ht e d q le_rfl ((condition_mono hq).trans hδ) (hSrc t ht).1 (hSrc t ht).2

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def firstLiteralMarked {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) : Prop :=
  ∀ z ∈ p.earlier.2.vertices,
    (∃ x, ExactAtom.image x z ∈ p.atoms) ∨ ExactAtom.outside z ∈ p.atoms

set_option maxHeartbeats 900000 in
set_option maxHeartbeats 900000 in
/-- §1.16(f) is dense at the first actual signed guest. Only outside
atoms are added; it leaves the earlier graph and the full independent
source-pair structure exactly unchanged. -/
theorem firstLiteral_mark_all_vertices (hν : ν.IsRegular) {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) :
    ∃ q ≤ p, q.earlier = p.earlier ∧ firstLiteralMarked q ∧
      ∀ x z, ExactAtom.image x z ∈ q.atoms ↔ ExactAtom.image x z ∈ p.atoms := by
  classical
  let W := {z : p.earlier.2.vertices // ¬ ∃ x, ExactAtom.image x z.val ∈ p.atoms}
  let f (z : W) : ExactAtom V := ExactAtom.outside z.val.val
  let A := p.atoms ∪ range f
  have hW : #W < ν := (mk_subtype_le _).trans_lt p.earlier.2.small
  have hA : #A < ν := (mk_union_le _ _).trans_lt
    (add_lt_of_lt hν.aleph0_le p.small (mk_range_le.trans_lt hW))
  have hOne : ∀ a ∈ A, condition p.earlier ≤ stageOneTest ID M a := by
    rintro a (ha|⟨z,hz⟩)
    · exact p.allowed _ ha
    · rw [← hz,stageOneTest]
      exact le_top
  have hTwo : ∀ a ∈ A, ∀ b ∈ A, condition p.earlier ≤ stageTwoTest ID R a b := by
    rintro a (ha|⟨z,hz⟩) b (hb|⟨w,hw⟩)
    · exact p.together _ ha _ hb
    · rw [← hw]
      cases a with
      | outside z =>
        rw [stageTwoTest]
        exact le_top
      | image x z =>
        change condition p.earlier ≤ stageTwoTest ID R (.image x z) (.outside w.val.val)
        have hn : z ≠ w.val.val := fun he => w.property ⟨x,he ▸ ha⟩
        rw [stageTwoTest,ite_eq_right hn]
        exact le_top
    · rw [← hz]
      cases b with
      | outside w =>
        rw [stageTwoTest]
        exact le_top
      | image y w =>
        change condition p.earlier ≤ stageTwoTest ID R (.outside z.val.val) (.image y w)
        have hn : z.val.val ≠ w := fun he => z.property ⟨y,he.symm ▸ hb⟩
        rw [stageTwoTest,ite_eq_right hn]
        exact le_top
    · rw [← hz,← hw]
      change condition p.earlier ≤ stageTwoTest ID R (.outside z.val.val) (.outside w.val.val)
      rw [stageTwoTest]
      exact le_top
  let q : LiteralSignedStage ID M R := ⟨p.earlier,A,hA,hOne,hTwo⟩
  refine ⟨q,⟨le_rfl,subset_union_left⟩,rfl,?_,?_⟩
  · intro z hz
    by_cases he : ∃ x, ExactAtom.image x z ∈ p.atoms
    · obtain ⟨x,hx⟩ := he
      exact Or.inl ⟨x,Or.inl hx⟩
    · exact Or.inr (Or.inr ⟨⟨⟨z,hz⟩,he⟩,rfl⟩)
  · intro x z
    change ExactAtom.image x z ∈ A ↔ ExactAtom.image x z ∈ p.atoms
    constructor
    · rintro (h|⟨w,hw⟩)
      · exact h
      · change ExactAtom.outside w.val.val = ExactAtom.image x z at hw
        cases hw
    · exact Or.inl

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

theorem firstLiteral_positive_earlier_prep {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R)
    {x z : V} (h : ExactAtom.image x z ∈ p.atoms) :
    condition p.earlier.1 ≤ printedAllowedValue M x (check (L z)) := by
  classical
  have h' := p.allowed _ h
  rw [stageOneTest,ite_eq_left (firstLiteral_atom_source_lt p h)] at h'
  exact (PrefixHead.prepPull_forces ID _ p.earlier).1 h'

/-- Each retained positive target is a true named window height,
with its supplying station chosen simultaneously on one actual
preparation. This does not use the discarded numerical guard (e). -/
theorem firstLiteral_choose_positive_station_heights (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p q : LiteralSignedStage ID M R)
    (a : Q) (hp : a ≤ p.earlier.1) (hq : a ≤ q.earlier.1) :
    ∃ b ≤ a, ∀ x z, ExactAtom.image x z ∈ p.atoms ∪ q.atoms →
      ∃ k : K, condition b ≤ printedHeightTest M
        (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le x k)) z := by
  let f (t : V × V) := ExactAtom.image t.1 t.2
  let T := f ⁻¹' (p.atoms ∪ q.atoms)
  let inject (i : T) : (p.atoms ∪ q.atoms : Set (ExactAtom V)) := ⟨f i.val,i.property⟩
  have inj : Function.Injective inject := by
    intro i j h
    have h' := congrArg Subtype.val h
    change ExactAtom.image i.val.1 i.val.2 = ExactAtom.image j.val.1 j.val.2 at h'
    obtain ⟨h₁,h₂⟩ := ExactAtom.image.inj h'
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hT : #T < ν := (mk_le_of_injective inj).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le p.small q.small))
  let F (i : T) (k : K) := printedWindowKey hν.aleph0_le M i.val.1 (check (L i.val.2)) k
  have hCover (i : T) : condition a ≤ ⨆ k, F i k := by
    change condition a ≤ ⨆ k : K, printedWindowKey hν.aleph0_le M i.val.1 (check (L i.val.2)) k
    rw [printedWindowKey_all]
    rcases (show ExactAtom.image i.val.1 i.val.2 ∈ p.atoms ∪ q.atoms from i.property) with h | h
    · exact (condition_mono hp).trans (firstLiteral_positive_earlier_prep p h)
    · exact (condition_mono hq).trans (firstLiteral_positive_earlier_prep q h)
  obtain ⟨b,hb,k,hk⟩ := ro_decide_short ν (coherent_rows_closed_short hν) hT F a hCover
  refine ⟨b,hb,fun x z hx => ?_⟩
  let i : T := ⟨(x,z),hx⟩
  refine ⟨k i,?_⟩
  have h := (hk i).trans (show F i (k i) ≤ beq (check (L z))
        (M (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le x (k i)))).top
      from inf_le_right)
  exact h.trans (beq_symm _ _).le

end LockedRows


namespace EastonGround
open Order
variable {P : Type u} [Preorder P]

theorem incompatible_decided_signs (p : P) (b : PosetRO P)
    (h₁ : condition p ≤ b) (h₂ : condition p ≤ bᶜ) : False :=
  roSet_bot p ((condition_le_iff _ _).1
    ((le_inf h₁ h₂).trans (disjoint_iff_inf_le.1 disjoint_compl_right)))

/-- A fixed bit on an earlier cut can be compared to a distinct
coordinate on one of its extensions, and then transported to every
other extension of that same cut. No compatibility of the two
stronger conditions is presumed. -/
theorem decided_cut_transport_sign (cut p q : P) (hp : p ≤ cut) (hq : q ≤ cut)
    (a b : PosetRO P) (hEq : condition p ⊓ a = condition p ⊓ b)
    (hDec : condition cut ≤ a ∨ condition cut ≤ aᶜ)
    (v : Prop) (hPos : v → condition p ≤ b) (hNeg : ¬ v → condition p ≤ bᶜ) :
    (condition q ≤ a ↔ v) := by
  classical
  obtain hd | hd := hDec
  · have hpa := (condition_mono hp).trans hd
    have hpb : condition p ≤ b := by
      rw [inf_eq_left.2 hpa] at hEq
      exact hEq.le.trans inf_le_right
    have hv : v := by
      by_contra hn
      exact incompatible_decided_signs p b hpb (hNeg hn)
    exact ⟨fun _ => hv,fun _ => (condition_mono hq).trans hd⟩
  · have hpN := (condition_mono hp).trans hd
    have hqN := (condition_mono hq).trans hd
    have hn : ¬ v := by
      intro hv
      have hpa : condition p ≤ a := by
        rw [inf_eq_left.2 (hPos hv)] at hEq
        exact hEq.ge.trans inf_le_right
      exact incompatible_decided_signs p a hpa hpN
    exact ⟨fun ht => (incompatible_decided_signs q a ht hqN).elim,fun h => (hn h).elim⟩

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralSourceComplete {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (p : LiteralSignedStage ID M R) : Prop :=
  ∀ x y z w : V, ExactAtom.image x z ∈ p.atoms → ExactAtom.image y w ∈ p.atoms →
    ∀ (e d : V) (s : Q), s ≤ p.earlier.1 → condition s ≤ printedHeightTest M e d → x < d → y < d →
      let r := (s,firstGraphRestrict p.earlier.2 d)
      r ∈ roSet (firstLiteralGuestBit R x y) ∨ r ∈ roSet (firstLiteralGuestBit R x y)ᶜ

set_option maxHeartbeats 1000000 in
theorem firstLiteral_old_target_sign_at_pure_cut {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R)
    (hD : FirstLiteralSourceComplete M R p) (e z x y w : V)
    (hx : ExactAtom.image x z ∈ p.atoms) (hy : ExactAtom.image y w ∈ p.atoms)
    (hx' : x < z) (hy' : y < z)
    (hz : z ∈ p.earlier.2.vertices) (hw : w ∈ p.earlier.2.vertices)
    (s : Q) (hs : s ≤ p.earlier.1) (hδ : condition s ≤ printedHeightTest M e z)
    (g : G) (hg : g ≤ firstGraphRestrict p.earlier.2 z) :
    (condition (s,g) ≤ firstLiteralGuestBit R x y ↔ p.earlier.2.edge z w) := by
  let g₀ := firstGraphRestrict p.earlier.2 z
  let cut := (s,g₀)
  let b := firstLiteralGuestBit R x y
  let c := PrefixHead.edge ID z w
  let p' := (s,p.earlier.2)
  have hp : p' ≤ cut := ⟨le_rfl,firstGraphRestrict_weaker p.earlier.2 z⟩
  have hstrong : p' ≤ p.earlier := ⟨hs,le_rfl⟩
  have h := (stageTwoTest_maps ID R p' x y z w).1
    ((condition_mono hstrong).trans (p.together _ hx _ hy))
  have hc := hD x y z w hx hy e z s hs hδ hx' hy'
  exact decided_cut_transport_sign cut p' (s,g) hp ⟨le_rfl,hg⟩ b c h.2
    (hc.imp (condition_le_iff _ _).2 (condition_le_iff _ _).2)
    (p.earlier.2.edge z w) (PrefixHead.edge_pos ID p') (PrefixHead.edge_neg ID p' hz hw)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralGraphSign (R : Name (PosetRO (Q × G))) (q : Q × G) (x y z w : V) : Prop :=
  condition q ⊓ firstLiteralGuestBit R x y = condition q ⊓ PrefixHead.edge ID z w

theorem firstLiteralGraphSign_mono (R : Name (PosetRO (Q × G))) {q p : Q × G}
    (hq : q ≤ p) {x y z w : V} (h : FirstLiteralGraphSign R p x y z w) :
    FirstLiteralGraphSign R q x y z w := by
  have hm := condition_mono hq
  calc
    _ = condition q ⊓ (condition p ⊓ firstLiteralGuestBit R x y) := by
      rw [← inf_assoc,inf_eq_left.2 hm]
    _ = condition q ⊓ (condition p ⊓ PrefixHead.edge ID z w) := by rw [h]
    _ = _ := by rw [← inf_assoc,inf_eq_left.2 hm]

theorem firstLiteralGraphSign_from_decided (R : Name (PosetRO (Q × G))) (q : Q × G)
    (x y z w : V) (hz : z ∈ q.2.vertices) (hw : w ∈ q.2.vertices)
    (hDec : condition q ≤ firstLiteralGuestBit R x y ∨ condition q ≤ (firstLiteralGuestBit R x y)ᶜ)
    (hEq : condition q ≤ firstLiteralGuestBit R x y ↔ q.2.edge z w) :
    FirstLiteralGraphSign R q x y z w := by
  unfold FirstLiteralGraphSign
  rcases hDec with h | h
  · rw [inf_eq_left.2 h,inf_eq_left.2 (PrefixHead.edge_pos ID q (hEq.1 h))]
  · have hNeg : ¬ q.2.edge z w := fun hEdge =>
      incompatible_decided_signs q (firstLiteralGuestBit R x y) (hEq.2 hEdge) h
    have hB := PrefixHead.edge_neg ID q hz hw hNeg
    have eq_bot {b : PosetRO (Q × G)} (h : condition q ≤ bᶜ) : condition q ⊓ b = ⊥ :=
      bot_unique ((inf_le_inf h le_rfl).trans (disjoint_iff_inf_le.1 disjoint_compl_left))
    rw [eq_bot h,eq_bot hB]

theorem firstLiteralGraphSign_swap (R : Name (PosetRO (Q × G))) (q : Q × G)
    (x y z w : V) (hz : z ∈ q.2.vertices) (hw : w ∈ q.2.vertices)
    (hSym : firstLiteralGuestBit R y x = firstLiteralGuestBit R x y)
    (h : FirstLiteralGraphSign R q x y z w) : FirstLiteralGraphSign R q y x w z := by
  unfold FirstLiteralGraphSign at h ⊢
  rw [hSym,h]
  by_cases hzw : q.2.edge z w
  · rw [inf_eq_left.2 (PrefixHead.edge_pos ID q hzw),
      inf_eq_left.2 (PrefixHead.edge_pos ID q (q.2.symmetric hzw))]
  · have eq_bot {b : PosetRO (Q × G)} (h : condition q ≤ bᶜ) : condition q ⊓ b = ⊥ :=
      bot_unique ((inf_le_inf h le_rfl).trans (disjoint_iff_inf_le.1 disjoint_compl_left))
    rw [eq_bot (PrefixHead.edge_neg ID q hz hw hzw),
      eq_bot (PrefixHead.edge_neg ID q hw hz (fun h => hzw (q.2.symmetric h)))]

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralPureSourceDecision {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) : Prop :=
  ∀ (T : Set (V × V)), #T < ν → ∀ (e d : V) (a : Q) (g : G),
    condition a ≤ printedHeightTest M e d → (∀ v ∈ g.vertices, v < d) →
    (∀ t ∈ T, t.1 < d ∧ t.2 < d) →
      ∃ b ≤ a, ∃ h ≤ g, (∀ v ∈ h.vertices, v < d) ∧
        ∀ (t : V × V), t ∈ T →
          condition (b,h) ≤ firstLiteralGuestBit R t.1 t.2 ∨
          condition (b,h) ≤ (firstLiteralGuestBit R t.1 t.2)ᶜ

def FirstLiteralUnionNoConflict (A : Set (ExactAtom V)) : Prop :=
  (∀ x y z w, ExactAtom.image x z ∈ A → ExactAtom.image y w ∈ A → (x = y ↔ z = w)) ∧
  ∀ x z, ExactAtom.image x z ∈ A → ExactAtom.outside z ∉ A

set_option maxHeartbeats 900000 in
theorem firstLiteral_pure_source_decision_of_all_cuts {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G)))
    (hAll : ∀ (T : Set (V × V)), #T < ν → ∀ (p : Q) (g : G),
      ∃ q ≤ p, ∃ h ≤ g,
        ∀ t ∈ T, ∀ (e d : V) (s : Q), s ≤ q →
          condition s ≤ printedHeightTest M e d → t.1 < d → t.2 < d →
          ∃ k : ULift.{u} Bool, (s,firstGraphRestrict h d) ∈ roSet (firstLiteralGuestPartition R t k)) :
    FirstLiteralPureSourceDecision M R := by
  intro T hT e d a g hd hg ht
  obtain ⟨b,hb,k,hk,hPure,hRead⟩ := firstGraph_pure_source_partition_of_all_cuts M
    (fun _ => ULift.{u} Bool) (firstLiteralGuestPartition R) hAll T hT e d a g hd hg ht
  refine ⟨b,hb,k,hk,hPure,?_⟩
  intro t ht
  obtain ⟨σ,hσ⟩ := hRead t ht
  cases σ with
  | up s =>
    cases s
    · exact Or.inr ((condition_le_iff _ _).2 hσ)
    · exact Or.inl ((condition_le_iff _ _).2 hσ)

theorem firstLiteral_positive_mark_in_branch {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} {A : Set (ExactAtom V)} (hA : FirstLiteralUnionNoConflict A)
    (p : LiteralSignedStage ID M R) (hp : p.atoms ⊆ A) (hm : firstLiteralMarked p)
    {x z : V} (hx : ExactAtom.image x z ∈ A) (hz : z ∈ p.earlier.2.vertices) :
    ExactAtom.image x z ∈ p.atoms := by
  rcases hm z hz with ⟨y,hy⟩ | h
  · have he := (hA.1 x y z z hx (hp hy)).2 rfl
    exact he.symm ▸ hy
  · exact (hA.2 x z hx (hp h)).elim

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 850000 in
/-- Actual common one-vertex insertion for the first signed stage.
The literal original graphs supply both signs of old edges. Every
cross-source comparison is decided below the new target, before
that target is planted. -/
theorem firstLiteral_common_plant (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (l r : LiteralSignedStage ID M R)
    (hL : FirstLiteralSourceComplete M R l) (hR : FirstLiteralSourceComplete M R r)
    (hMl : firstLiteralMarked l) (hMr : firstLiteralMarked r)
    (hA : FirstLiteralUnionNoConflict (l.atoms ∪ r.atoms))
    (hCommon : ∀ x ∈ l.earlier.2.vertices ∩ r.earlier.2.vertices,
      ∀ y ∈ l.earlier.2.vertices ∩ r.earlier.2.vertices, l.earlier.2.edge x y ↔ r.earlier.2.edge x y)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (z : V) (a : Q) (g : G) (haL : a ≤ l.earlier.1) (haR : a ≤ r.earlier.1)
    (hgL : g ≤ firstGraphRestrict l.earlier.2 z) (hgR : g ≤ firstGraphRestrict r.earlier.2 z)
    (hgPure : ∀ v ∈ g.vertices, v < z)
    (hPast : ∀ x w, ExactAtom.image x w ∈ l.atoms ∪ r.atoms → w < z → w ∈ g.vertices)
    (hStation : (∃ x, ExactAtom.image x z ∈ l.atoms ∪ r.atoms) →
      ∃ e, condition a ≤ printedHeightTest M e z) :
    ∃ q : Q × G, q ≤ (a,g) ∧ (∀ v ∈ q.2.vertices, v ≤ z) ∧ z ∈ q.2.vertices ∧
      q.2 ≤ firstGraphRestrictClosed l.earlier.2 z ∧
      q.2 ≤ firstGraphRestrictClosed r.earlier.2 z ∧
      ∀ x y w, ExactAtom.image x z ∈ l.atoms ∪ r.atoms →
        ExactAtom.image y w ∈ l.atoms ∪ r.atoms → w ≤ z →
        FirstLiteralGraphSign R q x y z w := by
  classical
  let A := l.atoms ∪ r.atoms
  let Has (w : V) := ∃ y, ExactAtom.image y w ∈ A
  let X (w : V) := if h : Has w then Classical.choose h else z
  have hx (w : V) (hw : Has w) : ExactAtom.image (X w) w ∈ A := by
    simp only [X,dite_eq_left hw]
    exact Classical.choose_spec hw
  have hu {x w : V} (h : ExactAtom.image x w ∈ A) : X w = x :=
    (hA.1 (X w) x w w (hx w ⟨x,h⟩) h).2 rfl
  have hlt {x w : V} (h : ExactAtom.image x w ∈ A) : x < w := by
    rcases h with h | h
    · exact firstLiteral_atom_source_lt l h
    · exact firstLiteral_atom_source_lt r h
  let W := {v : g.vertices // Has v.val}
  let f (w : W) := (X z,X w.val.val)
  let T := range f
  have hT : #T < ν := mk_range_le.trans_lt ((mk_subtype_le _).trans_lt g.small)
  have solve : ∃ b ≤ a, ∃ h ≤ g, (∀ v ∈ h.vertices, v < z) ∧
      ∀ w, Has z → Has w → w < z →
        condition (b,h) ≤ firstLiteralGuestBit R (X z) (X w) ∨
        condition (b,h) ≤ (firstLiteralGuestBit R (X z) (X w))ᶜ := by
    by_cases hz : Has z
    · obtain ⟨e,he⟩ := hStation hz
      have ht : ∀ t ∈ T, t.1 < z ∧ t.2 < z := by
        rintro t ⟨w,rfl⟩
        exact ⟨hlt (hx z hz),(hlt (hx w.val.val w.property)).trans (hgPure w.val.val w.val.property)⟩
      obtain ⟨b,hb,h,hh,hPure,hRead⟩ := hDecision T hT e z a g he hgPure ht
      refine ⟨b,hb,h,hh,hPure,fun w _ hw hwz => ?_⟩
      let j : W := ⟨(⟨w,hPast (X w) w (hx w hw) hwz⟩ : g.vertices),hw⟩
      have hPair : (X z,X w) ∈ T := ⟨j,rfl⟩
      exact hRead (X z,X w) hPair
    · exact ⟨a,le_rfl,g,le_rfl,hgPure,fun _ h => (hz h).elim⟩
  obtain ⟨b,hb,h,hh,hPure,hRead⟩ := solve
  let old (w : V) := if z ∈ l.earlier.2.vertices ∧ w ∈ l.earlier.2.vertices then
    l.earlier.2.edge z w else r.earlier.2.edge z w
  let s (w : V) : Prop := if Has z ∧ Has w then
    condition (b,h) ≤ firstLiteralGuestBit R (X z) (X w) else old w
  have hOldL (w : V) (hz : z ∈ l.earlier.2.vertices) (hw : w ∈ l.earlier.2.vertices)
      (hwz : w < z) : s w ↔ l.earlier.2.edge z w := by
    by_cases hBoth : Has z ∧ Has w
    · rw [show s w = (condition (b,h) ≤ firstLiteralGuestBit R (X z) (X w)) from
        ite_eq_left hBoth]
      obtain ⟨e,he⟩ := hStation hBoth.1
      exact firstLiteral_old_target_sign_at_pure_cut l hL e z (X z) (X w) w
        (firstLiteral_positive_mark_in_branch hA l subset_union_left hMl (hx z hBoth.1) hz)
        (firstLiteral_positive_mark_in_branch hA l subset_union_left hMl (hx w hBoth.2) hw)
        (hlt (hx z hBoth.1)) ((hlt (hx w hBoth.2)).trans hwz) hz hw b (hb.trans haL)
        ((condition_mono hb).trans he) h (hh.trans hgL)
    · simp only [s,ite_eq_right hBoth,old,ite_eq_left (And.intro hz hw)]
  have hOldR (w : V) (hz : z ∈ r.earlier.2.vertices) (hw : w ∈ r.earlier.2.vertices)
      (hwz : w < z) : s w ↔ r.earlier.2.edge z w := by
    by_cases hBoth : Has z ∧ Has w
    · rw [show s w = (condition (b,h) ≤ firstLiteralGuestBit R (X z) (X w)) from
        ite_eq_left hBoth]
      obtain ⟨e,he⟩ := hStation hBoth.1
      exact firstLiteral_old_target_sign_at_pure_cut r hR e z (X z) (X w) w
        (firstLiteral_positive_mark_in_branch hA r subset_union_right hMr (hx z hBoth.1) hz)
        (firstLiteral_positive_mark_in_branch hA r subset_union_right hMr (hx w hBoth.2) hw)
        (hlt (hx z hBoth.1)) ((hlt (hx w hBoth.2)).trans hwz) hz hw b (hb.trans haR)
        ((condition_mono hb).trans he) h (hh.trans hgR)
    · by_cases hLw : z ∈ l.earlier.2.vertices ∧ w ∈ l.earlier.2.vertices
      · simpa only [s,ite_eq_right hBoth,old,ite_eq_left hLw] using
          hCommon z ⟨hLw.1,hz⟩ w ⟨hLw.2,hw⟩
      · simp only [s,ite_eq_right hBoth,old,ite_eq_right hLw]
  let h₁ := graphPlant hν h z s
  let q := (b,h₁)
  have hzn : z ∉ h.vertices := fun hn => lt_irrefl z (hPure z hn)
  have hq : q ≤ (b,h) := ⟨le_rfl,graphPlant_stronger hν h hzn s⟩
  have hz : z ∈ h₁.vertices := mem_insert _ _
  have hLim : ∀ v ∈ h₁.vertices, v ≤ z := by
    rintro v (rfl | hv)
    · exact le_rfl
    · exact (hPure v hv).le
  refine ⟨q,hq.trans ⟨hb,hh⟩,hLim,hz,
    graphPlant_extends_closed_cut hν h l.earlier.2 z s (hh.trans hgL) hPure (fun hz w hw hwz => hOldL w hz hw hwz),
    graphPlant_extends_closed_cut hν h r.earlier.2 z s (hh.trans hgR) hPure (fun hz w hw hwz => hOldR w hz hw hwz),?_⟩
  intro x y w hXZ hYW hwz
  rcases hwz.eq_or_lt with he | hW
  · subst w
    have he := (hA.1 x y z z hXZ hYW).2 rfl
    subst y
    unfold FirstLiteralGraphSign
    rw [hRef,inf_top_eq,inf_eq_left.2 (PrefixHead.edge_pos ID q (h₁.reflexive hz))]
  · have hzP : Has z := ⟨x,hXZ⟩
    have hwP : Has w := ⟨y,hYW⟩
    have hTrack := hRead w hzP hwP hW
    have hbit : condition (b,h) ≤ firstLiteralGuestBit R x y ∨
        condition (b,h) ≤ (firstLiteralGuestBit R x y)ᶜ := by
      simpa only [hu hXZ,hu hYW] using hTrack
    have hw₀ : w ∈ h.vertices := hh.1 (hPast y w hYW hW)
    have hw₁ : w ∈ h₁.vertices := hq.2.1 hw₀
    have hEquiv : h₁.edge z w ↔ condition (b,h) ≤ firstLiteralGuestBit R x y :=
      (graphPlant_sign hν h hzn hw₀ s).trans (by simp only [s,ite_eq_left (And.intro hzP hwP),hu hXZ,hu hYW])
    apply firstLiteralGraphSign_from_decided R q x y z w hz hw₁
      (hbit.imp (fun u => (condition_mono hq).trans u) (fun u => (condition_mono hq).trans u))
    refine ⟨fun e => hEquiv.2 ?_,fun e => (condition_mono hq).trans (hEquiv.1 e)⟩
    rcases hbit with e' | e'
    · exact e'
    · exact (incompatible_decided_signs q (firstLiteralGuestBit R x y) e ((condition_mono hq).trans e')).elim

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1900000 in
/-- At the first signed guest the genuine pure cut decisions convert
a raw root-compatible pair to actual common stronger conditions.
No extra atoms are used in the resulting common condition. -/
theorem firstLiteral_common_of_marked_raw_pair (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (l r : LiteralSignedStage ID M R)
    (hL : FirstLiteralSourceComplete M R l) (hR : FirstLiteralSourceComplete M R r)
    (hMl : firstLiteralMarked l) (hMr : firstLiteralMarked r)
    (hA : FirstLiteralUnionNoConflict (l.atoms ∪ r.atoms))
    (hCommon : ∀ x ∈ l.earlier.2.vertices ∩ r.earlier.2.vertices,
      ∀ y ∈ l.earlier.2.vertices ∩ r.earlier.2.vertices, l.earlier.2.edge x y ↔ r.earlier.2.edge x y)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (a : Q) (haL : a ≤ l.earlier.1) (haR : a ≤ r.earlier.1) :
    ∃ q : LiteralSignedStage ID M R,
      q ≤ l ∧ q ≤ r ∧ q.earlier.1 ≤ a ∧ q.atoms = l.atoms ∪ r.atoms := by
  classical
  let A := l.atoms ∪ r.atoms
  let S := (l.earlier.2.vertices ∪ r.earlier.2.vertices) ∪ ExactAtom.targetVertex '' A
  have hAq : #A < ν := (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le l.small r.small)
  have hS : #S < ν := (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le l.earlier.2.small r.earlier.2.small))
    (mk_image_le.trans_lt hAq))
  have hSL (v : V) (hv : v ∈ l.earlier.2.vertices) : v ∈ S := Or.inl (Or.inl hv)
  have hSR (v : V) (hv : v ∈ r.earlier.2.vertices) : v ∈ S := Or.inl (Or.inr hv)
  have hSJ (x v : V) (h : ExactAtom.image x v ∈ A) : v ∈ S :=
    Or.inr ⟨ExactAtom.image x v,h,rfl⟩
  obtain ⟨b,hb,hStation⟩ := firstLiteral_choose_positive_station_heights hν l r a haL haR
  let Good (i : S) (p : Q × G) : Prop :=
    i.val ∈ p.2.vertices ∧
      p.2 ≤ firstGraphRestrictClosed l.earlier.2 i.val ∧
      p.2 ≤ firstGraphRestrictClosed r.earlier.2 i.val ∧
      ∀ x y w, ExactAtom.image x i.val ∈ A → ExactAtom.image y w ∈ A → w ≤ i.val →
        FirstLiteralGraphSign R p x y i.val w
  have hMono (i : S) {p q : Q × G} (h : q ≤ p) (hG : Good i p) : Good i q :=
    ⟨h.2.1 hG.1,h.2.trans hG.2.1,h.2.trans hG.2.2.1,
      fun x y w hx hy hw => firstLiteralGraphSign_mono R h (hG.2.2.2 x y w hx hy hw)⟩
  have hStep (i : S) (p : Q) (g : G) (hp : p ≤ b) (hPure : ∀ v ∈ g.vertices, v < i.val)
      (hPrev : ∀ j : S, j < i → Good j (p,g)) :
      ∃ q : Q × G, q ≤ (p,g) ∧ (∀ v ∈ q.2.vertices, v ≤ i.val) ∧ Good i q := by
    have hGL : g ≤ firstGraphRestrict l.earlier.2 i.val := by
      apply firstGraph_extends_open_cut_of_previous
      exact fun v hv hv' => (hPrev ⟨v,hSL v hv⟩ hv').2.1
    have hGR : g ≤ firstGraphRestrict r.earlier.2 i.val := by
      apply firstGraph_extends_open_cut_of_previous
      exact fun v hv hv' => (hPrev ⟨v,hSR v hv⟩ hv').2.2.1
    have hPast : ∀ x v, ExactAtom.image x v ∈ A → v < i.val → v ∈ g.vertices :=
      fun x v hx hv => (hPrev ⟨v,hSJ x v hx⟩ hv).1
    have hAt : (∃ x, ExactAtom.image x i.val ∈ A) →
        ∃ e, condition p ≤ printedHeightTest M e i.val := by
      rintro ⟨x,hx⟩
      obtain ⟨k,hk⟩ := hStation x i.val hx
      exact ⟨_,(condition_mono hp).trans hk⟩
    obtain ⟨q,hq,hCap,hV,hLeft,hRight,hSigns⟩ :=
      firstLiteral_common_plant hν l r hL hR hMl hMr hA hCommon hRef hDecision i.val p g
        (hp.trans (hb.trans haL)) (hp.trans (hb.trans haR)) hGL hGR hPure hPast hAt
    exact ⟨q,hq,hCap,hV,hLeft,hRight,hSigns⟩
  obtain ⟨p,hp,hpAll⟩ := firstGraph_increasing_plant_fusion hν
    (coherent_rows_closed_short hν) S hS Good hMono b hStep
  have hpV (x z : V) (hx : ExactAtom.image x z ∈ A) : z ∈ p.2.vertices := (hpAll ⟨z,hSJ x z hx⟩).1
  have hpL : p ≤ l.earlier :=
    ⟨hp.trans (hb.trans haL),firstGraph_extends_when_all_closed_cuts _ _
      (fun v hv => (hpAll ⟨v,hSL v hv⟩).2.1)⟩
  have hpR : p ≤ r.earlier :=
    ⟨hp.trans (hb.trans haR),firstGraph_extends_when_all_closed_cuts _ _
      (fun v hv => (hpAll ⟨v,hSR v hv⟩).2.2.1)⟩
  have hOne : ∀ t ∈ A, condition p ≤ stageOneTest ID M t := by
    rintro t (ht|ht)
    · exact (condition_mono hpL).trans (l.allowed _ ht)
    · exact (condition_mono hpR).trans (r.allowed _ ht)
  have hTwo : ∀ s ∈ A, ∀ t ∈ A, condition p ≤ stageTwoTest ID R s t := by
    intro s hs t ht
    cases s with
    | outside z =>
      cases t with
      | outside w =>
        rw [stageTwoTest]
        exact le_top
      | image y w =>
        have hne : z ≠ w := fun e => hA.2 y w ht (e ▸ hs)
        rw [stageTwoTest,ite_eq_right hne]
        exact le_top
    | image x z =>
      cases t with
      | outside w =>
        have hne : z ≠ w := fun e => hA.2 x z hs (e.symm ▸ ht)
        rw [stageTwoTest,ite_eq_right hne]
        exact le_top
      | image y w =>
        refine (stageTwoTest_maps ID R p x y z w).2 ⟨hA.1 x y z w hs ht,?_⟩
        change FirstLiteralGraphSign R p x y z w
        rcases le_total w z with h | h
        · exact (hpAll ⟨z,hSJ x z hs⟩).2.2.2 x y w hs ht h
        · exact firstLiteralGraphSign_swap R p y x w z (hpV y w ht) (hpV x z hs)
            (hSym x y) ((hpAll ⟨w,hSJ y w ht⟩).2.2.2 y x z ht hs h)
  exact ⟨⟨p,A,hAq,hOne,hTwo⟩,⟨hpL,subset_union_left⟩,⟨hpR,subset_union_right⟩,hp.trans hb,rfl⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))
abbrev LiteralSingleGuest : Type u := ULift.{u} Unit
local notation "T" => LiteralSingleGuest
local notation "X" => (T ⊕ (V ⊕ V))
local notation "t₀" => (ULift.up () : T)

def atomSourceOrTarget : ExactAtom V → V
  | .image x _ => x
  | .outside z => z

def firstLiteralTicket {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (p : LiteralSignedStage ID M R) : Set X :=
  {Sum.inl t₀} ∪ ((fun a => Sum.inr (Sum.inl (atomSourceOrTarget a))) '' p.atoms ∪
    ((fun a => Sum.inr (Sum.inr (ExactAtom.targetVertex a))) '' p.atoms ∪
      (fun v => Sum.inr (Sum.inr v)) '' p.earlier.2.vertices))

set_option maxHeartbeats 1200000 in
def firstLiteralFields (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))} {J : Type u}
    (a : J → LiteralSignedStage ID M R) : DTwoFields T J ν := by
  classical
  refine
    { host := fun j => (a j).earlier.2
      moves := fun j _ => {p | ExactAtom.image p.1 p.2 ∈ (a j).atoms}
      excluded := fun j _ => {z | ExactAtom.outside z ∈ (a j).atoms}
      ticket := fun j => firstLiteralTicket (a j)
      small := ?_
      source := ?_
      target := ?_
      ban := ?_
      vertex := ?_
      functional := ?_
      injective := ?_
      ordered := ?_
      nonExcluded := ?_ }
  · intro j
    have hs : #({Sum.inl t₀} : Set X) < ν := by
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le hν.aleph0_le
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le hs
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le (mk_image_le.trans_lt (a j).small)
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le (mk_image_le.trans_lt (a j).small)
          (mk_image_le.trans_lt (a j).earlier.2.small))))))
  · intro j t x z h
    have ht : t = t₀ := Subsingleton.elim _ _
    exact ⟨Or.inl (congrArg Sum.inl ht),Or.inr (Or.inl ⟨ExactAtom.image x z,h,rfl⟩)⟩
  · intro j t x z h
    exact Or.inr (Or.inr (Or.inl ⟨ExactAtom.image x z,h,rfl⟩))
  · intro j t z h
    have ht : t = t₀ := Subsingleton.elim _ _
    exact ⟨Or.inl (congrArg Sum.inl ht),Or.inr (Or.inr (Or.inl ⟨ExactAtom.outside z,h,rfl⟩))⟩
  · intro j z h
    exact Or.inr (Or.inr (Or.inr ⟨z,h,rfl⟩))
  · intro j t x y z h h'
    exact ((stageTwoTest_maps ID R (a j).earlier x x y z).1 ((a j).together _ h _ h')).1.1 rfl
  · intro j t x y z h h'
    exact ((stageTwoTest_maps ID R (a j).earlier x y z z).1 ((a j).together _ h _ h')).1.2 rfl
  · intro j t x z h
    exact firstLiteral_atom_source_lt (a j) h
  · intro j t x z h h'
    have hz := (a j).together (ExactAtom.image x z) h (ExactAtom.outside z) h'
    rw [stageTwoTest,ite_eq_left rfl] at hz
    exact roSet_bot (a j).earlier ((condition_le_iff _ _).1 hz)

set_option maxHeartbeats 1200000 in
theorem firstLiteralFields_pair_noConflict (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))} {J : Type u}
    (a : J → LiteralSignedStage ID M R) {i j : J}
    (h : RawCrossValid (firstLiteralFields hν a) i j) :
    FirstLiteralUnionNoConflict ((a i).atoms ∪ (a j).atoms) := by
  obtain ⟨_,hClean⟩ := rawDOne_pair_union_valid hν (firstLiteralFields hν a) i j h
  refine ⟨?_,?_⟩
  · intro x y z w hx hy
    constructor
    · intro h
      subst y
      exact (hClean t₀).1 x z w hx hy
    · intro h
      subst w
      exact (hClean t₀).2.1 x y z hx hy
  · intro x z hx hz
    exact (hClean t₀).2.2 x z hx hz

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

structure FirstLiteralRaw (κ : Cardinal.{u}) where
  host : FirstGraph (DeltaCount.Stage (succ κ)) κ
  atoms : Set (ExactAtom (DeltaCount.Stage (succ κ)))
  small : #atoms < κ

noncomputable def FirstLiteralRaw.valid {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (c : FirstLiteralRaw ν) : PosetRO Q :=
  productGate ((⨅ a : c.atoms, stageOneTest ID M a.val) ⊓
    (⨅ (a : c.atoms) (b : c.atoms), stageTwoTest ID R a.val b.val)) c.host

def FirstLiteralRaw.ofSigned {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) : FirstLiteralRaw ν :=
  ⟨p.earlier.2,p.atoms,p.small⟩

instance : Preorder (FirstLiteralRaw ν) where
  le p q := p.host ≤ q.host ∧ q.atoms ⊆ p.atoms
  le_refl _ := ⟨le_rfl,Subset.rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1,h'.2.trans h.2⟩

theorem FirstLiteralRaw.ofSigned_mono {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} :
    Monotone (FirstLiteralRaw.ofSigned (M := M) (R := R)) :=
  fun _ _ h => ⟨h.1.2,h.2⟩

set_option maxHeartbeats 700000 in
theorem FirstLiteralRaw.valid_gives_signed {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (c : FirstLiteralRaw ν) (p : Q) (hp : condition p ≤ c.valid M R) :
    ∃ q : LiteralSignedStage ID M R, q.earlier.1 = p ∧ FirstLiteralRaw.ofSigned q = c := by
  let F (a : c.atoms) : PosetRO (Q × G) := stageOneTest ID M a.val
  let T (a b : c.atoms) : PosetRO (Q × G) := stageTwoTest ID R a.val b.val
  have h : condition (p,c.host) ≤ (⨅ a : c.atoms, F a) ⊓ (⨅ a : c.atoms, ⨅ b : c.atoms, T a b) :=
    (condition_le_iff _ _).2 (productGate_complete _ hp)
  have hOne (a : ExactAtom V) (ha : a ∈ c.atoms) :
      condition (p,c.host) ≤ stageOneTest ID M a := h.trans (inf_le_left.trans (iInf_le F ⟨a,ha⟩))
  have hTwo (a : ExactAtom V) (ha : a ∈ c.atoms) (b : ExactAtom V) (hb : b ∈ c.atoms) :
      condition (p,c.host) ≤ stageTwoTest ID R a b :=
    h.trans (inf_le_right.trans ((iInf_le (fun a : c.atoms => ⨅ b : c.atoms, T a b) ⟨a,ha⟩).trans (iInf_le (T ⟨a,ha⟩) ⟨b,hb⟩)))
  exact ⟨⟨(p,c.host),c.atoms,c.small,hOne,hTwo⟩,rfl,rfl⟩

set_option maxHeartbeats 700000 in
theorem FirstLiteralRaw.ofSigned_is_valid {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) :
    condition p.earlier.1 ≤ (FirstLiteralRaw.ofSigned p).valid M R := by
  apply productGate_pos
  apply (condition_le_iff _ _).1
  exact le_inf (le_iInf fun a => p.allowed a.val a.property)
    (le_iInf fun a => le_iInf fun b => p.together a.val a.property b.val b.property)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1000000 in
theorem firstLiteral_joint_station_and_marked_dense (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V) (R : Name (PosetRO (Q × G))) :
    ∃ H : N, ∃ M : V → ActualStation H,
      NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      FirstLiteralPureSourceDecision M R ∧
      ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q := by
  obtain ⟨H,M,hH,hM,hAll⟩ := firstGraph_all_source_pair_partitions hν hων hGCH hAt owner base
    (fun _ => ULift.{u} Bool) (firstLiteralGuestPartition R) (firstLiteralGuestPartition_total R)
  refine ⟨H,M,hH,hM,firstLiteral_pure_source_decision_of_all_cuts M R hAll,?_⟩
  intro p
  let f (t : p.atoms × p.atoms) := (atomSourceOrTarget t.1.val,atomSourceOrTarget t.2.val)
  let T := range f
  have hT : #T < ν := mk_range_le.trans_lt (by
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le p.small p.small)
  obtain ⟨a,ha,g,hg,hFront⟩ := hAll T hT p.earlier.1 p.earlier.2
  obtain ⟨q,hq,hP,hAtoms⟩ := SignedStage.prefix_complete p (a,g) ⟨ha,hg⟩
  obtain ⟨r,hr,hrP,hrM,hrAtoms⟩ := firstLiteral_mark_all_vertices hν q
  refine ⟨r,hr.trans hq,?_,hrM⟩
  intro x y z w hx hy e d s hs hd hxd hyd
  have hx' := (hrAtoms x z).1 hx
  have hy' := (hrAtoms y w).1 hy
  rw [hAtoms] at hx' hy'
  have hPair : (x,y) ∈ T := ⟨(⟨ExactAtom.image x z,hx'⟩,⟨ExactAtom.image y w,hy'⟩),rfl⟩
  have hs' : s ≤ a := by simpa only [hrP,hP] using hs
  obtain ⟨k,hk⟩ := hFront (x,y) hPair e d s hs' hd hxd hyd
  change (s,firstGraphRestrict r.earlier.2 d) ∈ roSet (firstLiteralGuestBit R x y) ∨
    (s,firstGraphRestrict r.earlier.2 d) ∈ roSet (firstLiteralGuestBit R x y)ᶜ
  rw [hrP,hP]
  cases k with
  | up k =>
    cases k
    · exact Or.inr hk
    · exact Or.inl hk

end LockedRows


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P A : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- Disjointize an arbitrary complete genuine prep-roster cover.
The raw alphabet can have arbitrary size. -/
theorem arbitrary_cover_partition (F : A → B) (h : (⨆ a, F a) = ⊤) :
    ∃ D : A → B, (⨆ a, D a) = ⊤ ∧ (∀ a, D a ≤ F a) ∧
      ∀ a b, a ≠ b → Disjoint (D a) (D b) := by
  classical
  let I := (Cardinal.ord #A).ToType
  let e : I ≃ A := Classical.choice (Cardinal.eq.1 (mk_ord_toType #A))
  let G (i : I) := F (e i)
  let D (a : A) := leastRead G (e.symm a)
  have hG : (⨆ i, G i) = ⊤ := by
    rw [← h]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup F (e i)
    · apply iSup_le
      intro a
      simpa only [G,Equiv.apply_symm_apply] using (le_iSup G (e.symm a))
  refine ⟨D,?_,fun a => ?_,fun a b hn => ?_⟩
  · apply top_unique
    rw [← hG,← leastRead_cover G]
    apply iSup_le
    intro i
    simpa only [D,Equiv.symm_apply_apply] using (le_iSup D (e i))
  · simpa only [D,G,Equiv.apply_symm_apply] using
      (show leastRead G (e.symm a) ≤ G (e.symm a) from inf_le_left)
  · exact leastRead_disjoint G (fun h => hn (e.symm.injective h))

end EastonGround


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralGoodPair {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) :=
  FirstLiteralRaw ν × {p : LiteralSignedStage ID M R // FirstLiteralSourceComplete M R p ∧ firstLiteralMarked p}

set_option maxHeartbeats 1100000 in
theorem firstLiteral_lift_named_roster {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))}
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (F : V → FirstLiteralRaw ν → B)
    (hFull : ∀ i, (⨆ c, F i c ⊓ c.valid M R) = ⊤) :
    ∃ D : V → FirstLiteralGoodPair M R → B,
      (∀ i, (⨆ c, D i c) = ⊤) ∧
      (∀ i c d, c ≠ d → Disjoint (D i c) (D i d)) ∧
      ∀ i c, D i c ≤ F i c.1 ⊓ condition c.2.val.earlier.1 ⊓
        (by classical exact if FirstLiteralRaw.ofSigned c.2.val ≤ c.1 then ⊤ else ⊥) := by
  classical
  let C := FirstLiteralGoodPair M R
  let W (i : V) (c : C) := F i c.1 ⊓ condition c.2.val.earlier.1 ⊓
    (if FirstLiteralRaw.ofSigned c.2.val ≤ c.1 then ⊤ else ⊥)
  have hCover (i : V) : (⨆ c, W i c) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup (W i) p).2
    intro q hq
    obtain ⟨b,hb,c,hc⟩ := condition_choose (p := q) ((hFull i).symm ▸ le_top)
    obtain ⟨p₁,hprep,hRaw⟩ := FirstLiteralRaw.valid_gives_signed c b (hc.trans inf_le_right)
    obtain ⟨p₂,hp₂,hGood,hMarked⟩ := hDense p₁
    have hb' : p₂.earlier.1 ≤ b := by
      rw [← hprep]
      exact hp₂.1.1
    have hR : FirstLiteralRaw.ofSigned p₂ ≤ c := by
      rw [← hRaw]
      exact FirstLiteralRaw.ofSigned_mono hp₂
    let u : C := (c,⟨p₂,hGood,hMarked⟩)
    have hW : condition p₂.earlier.1 ≤ W i u := by
      unfold W
      rw [ite_eq_left hR,inf_top_eq]
      exact le_inf ((condition_mono hb').trans (hc.trans inf_le_left)) le_rfl
    exact ⟨p₂.earlier.1,hb'.trans hb,u,(condition_le_iff _ _).1 hW⟩
  choose D hD hUp hDisj using fun i => arbitrary_cover_partition (W i) (hCover i)
  exact ⟨D,hD,hDisj,hUp⟩

set_option maxHeartbeats 1500000 in
theorem firstLiteral_internal_raw_chain_condition (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (owner : Rows) (base : V) {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))}
    (hDecision : FirstLiteralPureSourceDecision M R)
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (F : V → FirstLiteralRaw ν → B) (hFull : ∀ i, (⨆ c, F i c ⊓ c.valid M R) = ⊤)
    (p : Q) :
    ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ u v w : FirstLiteralRaw ν,
      w ≤ u ∧ w ≤ v ∧ condition q ≤ (F i u ⊓ F j v) ⊓ w.valid M R := by
  classical
  obtain ⟨D,hD,hDisj,hRead⟩ := firstLiteral_lift_named_roster hDense F hFull
  let C := FirstLiteralGoodPair M R
  let a (c : C) := c.2.val
  let Fld := firstLiteralFields hν a
  let M₀ (_ : ULift.{u} Unit) := M
  have hLegal (i : V) (c : C) (t : ULift.{u} Unit) (x z : V) (h : (x,z) ∈ Fld.moves c t) :
      D i c ≤ printedAllowedValue M x (check (ordLabel (Cardinal.ord (succ ν)) z)) :=
    (hRead i c).trans (inf_le_left.trans (inf_le_right.trans (firstLiteral_positive_earlier_prep (a c) h)))
  obtain ⟨b,hb,i,j,hij,c,d,hRaw,hChoose⟩ :=
    coherent_actual_named_DOne_pair hν hων hGCH M₀ Fld D hD hDisj (fun i c t x z h => hLegal i c t x z h)
      owner base p
  have hbL := (hChoose.trans inf_le_left).trans ((hRead i c).trans inf_le_left)
  have hbR := (hChoose.trans inf_le_right).trans ((hRead j d).trans inf_le_left)
  have hL : b ∈ roSet (condition (a c).earlier.1) :=
    (condition_le_iff _ _).1 (hbL.trans inf_le_right)
  obtain ⟨b₁,hb₁,hbc⟩ := (lower_mem_double (principalDown Q (a c).earlier.1) b).1 hL b le_rfl
  have hR' : b ∈ roSet (condition (a d).earlier.1) :=
    (condition_le_iff _ _).1 (hbR.trans inf_le_right)
  obtain ⟨b₂,hb₂,hbd⟩ := (lower_mem_double (principalDown Q (a d).earlier.1) b).1 hR' b₁ hb₁
  have hbb := hb₂.trans hb₁
  have hNon (p : Q) : ¬condition p ≤ (⊥ : B) := fun h => roSet_bot p ((condition_le_iff _ _).1 h)
  have hOldL : FirstLiteralRaw.ofSigned (a c) ≤ c.1 := by
    by_contra hn
    have h := (hChoose.trans inf_le_left).trans (hRead i c)
    rw [ite_eq_right hn,inf_bot_eq] at h
    exact hNon b h
  have hOldR : FirstLiteralRaw.ofSigned (a d) ≤ d.1 := by
    by_contra hn
    have h := (hChoose.trans inf_le_right).trans (hRead j d)
    rw [ite_eq_right hn,inf_bot_eq] at h
    exact hNon b h
  obtain ⟨q,hqL,hqR,hq,_⟩ := firstLiteral_common_of_marked_raw_pair hν (a c) (a d)
    c.2.property.1 d.2.property.1 c.2.property.2 d.2.property.2
    (firstLiteralFields_pair_noConflict hν a hRaw) hRaw.edgeAgree hSym hRef hDecision b₂ (hb₂.trans hbc) hbd
  have hq' := hq.trans hbb
  exact ⟨q.earlier.1,hq'.trans hb,i,j,hij,c.1,d.1,FirstLiteralRaw.ofSigned q,
    (FirstLiteralRaw.ofSigned_mono hqL).trans hOldL,(FirstLiteralRaw.ofSigned_mono hqR).trans hOldR,
    le_inf (le_inf ((condition_mono hq').trans (hbL.trans inf_le_left))
      ((condition_mono hq').trans (hbR.trans inf_le_left))) (FirstLiteralRaw.ofSigned_is_valid q)⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν

def FirstLiteralRaw.empty (hν : ν.IsRegular) : FirstLiteralRaw ν :=
  ⟨emptyFirstGraph hν,∅,by
    rw [show #(∅ : Set (ExactAtom V)) = 0 from Cardinal.mk_eq_zero_iff.2 ⟨fun x => x.property⟩]
    exact aleph0_pos.trans_le hν.aleph0_le⟩

set_option maxHeartbeats 700000 in
theorem FirstLiteralRaw.empty_valid (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))} :
    (FirstLiteralRaw.empty hν).valid M R = ⊤ := by
  apply eq_top_of_all_roSet
  intro p
  apply (condition_le_iff _ _).1
  apply productGate_pos
  apply (condition_le_iff _ _).1
  apply le_inf
  · apply le_iInf
    intro a
    exact a.property.elim
  · apply le_iInf
    intro a
    exact a.property.elim

noncomputable def firstLiteralRawName {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (ℓ : FirstLiteralRaw ν → PSet.{u}) : N :=
  ⟨FirstLiteralRaw ν, (fun c => check (ℓ c)),fun c => c.valid M R⟩

set_option maxHeartbeats 1200000 in
theorem firstLiteral_actual_names_no_antichain (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν)
    (owner : Rows) (base : V) (R : Name (PosetRO (Q × G)))
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ (ℓ : FirstLiteralRaw ν → PSet.{u}) (F : V → N) (p : Q),
        (∀ i, condition p ≤ mem (F i) (firstLiteralRawName M R ℓ)) →
        ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ u v w : FirstLiteralRaw ν,
          w ≤ u ∧ w ≤ v ∧
          condition q ≤ (beq (F i) (check (ℓ u)) ⊓ beq (F j) (check (ℓ v))) ⊓ w.valid M R := by
  classical
  obtain ⟨H,M,hH,hM,hPure,hDense⟩ :=
    firstLiteral_joint_station_and_marked_dense hν hων hGCH hAt owner base R
  refine ⟨H,M,hH,hM,?_⟩
  intro ℓ F p hF
  let zero := FirstLiteralRaw.empty hν
  let C := condition p
  let read (i : V) (c : FirstLiteralRaw ν) := beq (F i) (check (ℓ c))
  let D (i : V) (c : FirstLiteralRaw ν) : B := (C ⊓ read i c) ⊔ (if c = zero then Cᶜ else ⊥)
  have hCover (i : V) : (⨆ c, D i c ⊓ c.valid M R) = ⊤ := by
    apply top_unique
    have hPos : C ≤ ⨆ c, D i c ⊓ c.valid M R := by
      have h := hF i
      change C ≤ ⨆ c, c.valid M R ⊓ read i c at h
      calc
        C = C ⊓ C := (inf_idem C).symm
        _ ≤ C ⊓ (⨆ c, c.valid M R ⊓ read i c) := inf_le_inf le_rfl h
        _ = ⨆ c, C ⊓ (c.valid M R ⊓ read i c) := inf_iSup_eq _ _
        _ ≤ _ := iSup_le fun c => le_iSup_of_le c (by
          exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans le_sup_left)
            (inf_le_right.trans inf_le_left))
    have hNeg : Cᶜ ≤ ⨆ c, D i c ⊓ c.valid M R := by
      apply le_iSup_of_le zero
      have hv : zero.valid M R = ⊤ := FirstLiteralRaw.empty_valid hν
      exact le_inf (show Cᶜ ≤ D i zero from by
        unfold D
        rw [ite_eq_left rfl]
        exact le_sup_right) (le_top.trans hv.symm.le)
    exact sup_compl_eq_top.symm.trans_le (sup_le hPos hNeg)
  have hOn (i : V) (c : FirstLiteralRaw ν) : C ⊓ D i c ≤ read i c := by
    unfold D
    rw [inf_sup_left,inf_left_idem]
    apply sup_le inf_le_right
    by_cases h : c = zero
    · rw [ite_eq_left h,inf_compl_eq_bot]
      exact bot_le
    · rw [ite_eq_right h,inf_bot_eq]
      exact bot_le
  obtain ⟨q,hq,i,j,hij,u,v,w,hwu,hwv,hRec⟩ :=
    firstLiteral_internal_raw_chain_condition hν hων hGCH owner base hPure hDense hSym hRef D hCover p
  have hCap : condition q ≤ C := condition_mono hq
  exact ⟨q,hq,i,j,hij,u,v,w,hwu,hwv,
    le_inf (le_inf ((le_inf hCap (hRec.trans (inf_le_left.trans inf_le_left))).trans (hOn i u))
      ((le_inf hCap (hRec.trans (inf_le_left.trans inf_le_right))).trans (hOn j v)))
      (hRec.trans inf_le_right)⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "G" => FirstGraph V ν

theorem firstLiteralAlphabet_card_le (hν : ν.IsRegular) :
    #(ExactAtom V) ≤ succ ν := by
  let f : ExactAtom V → (V × V) ⊕ V
    | .image x z => .inl (x,z)
    | .outside z => .inr z
  have hi : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  refine (mk_le_of_injective hi).trans ?_
  have hτ : ℵ₀ ≤ succ ν := hν.aleph0_le.trans (le_succ ν)
  simp only [mk_sum,mk_prod,Cardinal.lift_id,show #V = succ ν from mk_ord_toType _]
  rw [mul_eq_max hτ hτ,max_self,add_eq_max hτ,max_self]

theorem firstLiteralRaw_card_le (hν : ν.IsRegular) (hAt : (2 : Cardinal) ^ ν = succ ν) :
    #(FirstLiteralRaw ν) ≤ succ ν := by
  let U := {s : Set (ExactAtom V) // #s ≤ ν}
  let f (c : FirstLiteralRaw ν) : G × U := (c.host,⟨c.atoms,c.small.le⟩)
  have hi : Function.Injective f := by
    intro a b h
    have h₁ : a.host = b.host := congrArg Prod.fst h
    have h₂ : a.atoms = b.atoms := congrArg (fun (x : G × U) => x.2.val) h
    cases a
    cases b
    cases h₁
    cases h₂
    rfl
  have hτ : ℵ₀ ≤ succ ν := hν.aleph0_le.trans (le_succ ν)
  have hU : #U ≤ succ ν := by
    refine (mk_bounded_set_le (ExactAtom V) ν).trans ?_
    calc
      (max #(ExactAtom V) ℵ₀) ^ ν ≤ (succ ν) ^ ν :=
        power_le_power_right (max_le (firstLiteralAlphabet_card_le hν) hτ)
      _ = succ ν := by
        rw [← hAt,← power_mul,mul_eq_max hν.aleph0_le hν.aleph0_le,max_self]
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' (firstGraph_card_le hν hAt) hU).trans_eq ((mul_eq_max hτ hτ).trans (max_self _))

def FirstLiteralRaw.support (c : FirstLiteralRaw ν) : Set V :=
  c.host.vertices ∪ (atomSourceOrTarget '' c.atoms ∪ ExactAtom.targetVertex '' c.atoms)

theorem FirstLiteralRaw.support_small (hν : ν.IsRegular) (c : FirstLiteralRaw ν) :
    #c.support < ν :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le c.host.small
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le
      (mk_image_le.trans_lt c.small) (mk_image_le.trans_lt c.small))))

theorem firstLiteralRaw_ordinal_codes_above_support (hν : ν.IsRegular) (hAt : (2 : Cardinal) ^ ν = succ ν) :
    ∃ an : FirstLiteralRaw ν ↪ V, ∀ c v, v ∈ c.support → v < an c := by
  have hτ := isRegular_succ hν.aleph0_le
  have : Nonempty V := mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (zero_lt_one.trans_le (one_lt_aleph0.trans_le hτ.aleph0_le).le).ne')
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hτ]
    exact one_lt_aleph0.trans_le hτ.aleph0_le))
  have he : #(FirstLiteralRaw ν) ≤ #V := (firstLiteralRaw_card_le hν hAt).trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 he
  exact ordinal_codes_above_support e FirstLiteralRaw.support
    (fun v => (DeltaCount.stage_initial_small v).trans_eq (DeltaCount.stage_cof hτ).symm)
    (fun c => ((FirstLiteralRaw.support_small hν c).trans (lt_succ ν)).trans_eq (DeltaCount.stage_cof hτ).symm)

end LockedRows


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V U : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V] [Preorder U]
local notation "B" => PosetRO P

/-- Compare two genuinely named candidates through an internally
valid common refinement. Compatibility of the raw syntax by itself
is deliberately insufficient. -/
def ActivatedNamedComparable (V U : Type u) [LinearOrder V] [Preorder U] (live : U → B) : Prop :=
  ∀ (A : V → U → B) (p : P), (∀ i, condition p ≤ ⨆ g, A i g ⊓ live g) →
    ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ g h w : U, w ≤ g ∧ w ≤ h ∧
      condition q ≤ (A i g ⊓ A j h) ⊓ live w

set_option maxHeartbeats 1200000 in
theorem activated_antichain_bounded_by_alphabet {ν : Cardinal.{u}} (hP : Protects P V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν) {live : U → B} (hCC : ActivatedNamedComparable V U live)
    (ord : U → V) (M : U → B) (p₀ : P) (base : V)
    (hM : ∀ g, M g ≤ live g)
    (hA : ∀ g h w : U, g ≠ h → w ≤ g → w ≤ h →
      (condition p₀ ⊓ (M g ⊓ M h)) ⊓ live w ≤ ⊥) :
    ∃ q ≤ p₀, ∃ b : V, ∀ g, b < ord g → condition q ≤ (M g)ᶜ := by
  classical
  let T (z : V) : B := ⨆ g : {g : U // ord g = z}, M g.val
  by_contra! hn
  have hUnb (b : V) : condition p₀ ≤ ⨆ x : Ioi b, T x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    let X : B := ⨆ x : Ioi b, T x.val
    have hNo : ¬ condition r ≤ Xᶜ := by
      intro hc
      obtain ⟨g,hg,hnG⟩ := hn r hr b
      have h : M g ≤ X := le_iSup_of_le (⟨ord g,hg⟩ : Ioi b)
        (le_iSup_of_le (⟨g,rfl⟩ : {g' : U // ord g' = ord g}) le_rfl)
      exact hnG (hc.trans (compl_le_compl h))
    rw [condition_le_iff] at hNo
    change r ∉ ((X : LowerSet P)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (X : LowerSet P) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hX⟩ := hNeg
    have hRead : condition s ≤ X := (condition_le_iff _ _).2 hX
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let R (i x : V) := namedIncreasingRead T i x
  let A (i : V) (g : U) := R i (ord g) ⊓ M g
  have hTot (i : V) : condition p₀ ≤ ⨆ g, A i g ⊓ live g := by
    apply (namedIncreasingRead_total hP hSize T p₀ base hUnb i).trans
    apply iSup_le
    intro z
    have h := namedIncreasingRead_le T i z
    change R i z ≤ ⨆ g : {g : U // ord g = z}, M g.val at h
    change R i z ≤ ⨆ g, A i g ⊓ live g
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    apply le_iSup_of_le g.val
    refine le_inf ?_ (inf_le_right.trans (hM g.val))
    change R i z ⊓ M g.val ≤ R i (ord g.val) ⊓ M g.val
    rw [g.property]
  obtain ⟨r,hr,i,j,hij,g,h,w,hwg,hwh,hRead⟩ := hCC A p₀ hTot
  have hRead' := hRead.trans inf_le_left
  have hlt : ord g < ord h := by
    apply lt_of_not_ge
    intro hn'
    have hd := namedIncreasingRead_increasing T hij hn'
    exact roSet_bot r ((condition_le_iff _ _).1 ((hRead'.trans (inf_le_inf inf_le_left inf_le_left)).trans
      (disjoint_iff_inf_le.1 hd)))
  have hne : g ≠ h := fun he => hlt.ne (congrArg ord he)
  exact roSet_bot r ((condition_le_iff _ _).1
    ((le_inf (le_inf (condition_mono hr) (hRead'.trans (inf_le_inf inf_le_right inf_le_right)))
      (hRead.trans inf_le_right)).trans (hA g h w hne hwg hwh)))

end EastonGround


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P V U : Type u} [Preorder P] [LinearOrder V] [Preorder U]
local notation "B" => PosetRO P

set_option maxHeartbeats 850000 in
theorem activated_comparable_of_global_cover (live : U → B) (z : U) (hz : live z = ⊤)
    (hGlobal : ∀ (A : V → U → B) (p : P), (∀ i, (⨆ g, A i g ⊓ live g) = ⊤) →
      ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ g h w : U, w ≤ g ∧ w ≤ h ∧
        condition q ≤ (A i g ⊓ A j h) ⊓ live w) :
    ActivatedNamedComparable V U live := by
  classical
  intro A p hA
  let C := condition p
  let D (i : V) (c : U) : B := (C ⊓ A i c) ⊔ (if c = z then Cᶜ else ⊥)
  have hCover (i : V) : (⨆ c, D i c ⊓ live c) = ⊤ := by
    apply top_unique
    have hPos : C ≤ ⨆ c, D i c ⊓ live c := by
      calc
        C = C ⊓ C := (inf_idem C).symm
        _ ≤ C ⊓ (⨆ c, A i c ⊓ live c) := inf_le_inf le_rfl (hA i)
        _ = ⨆ c, C ⊓ (A i c ⊓ live c) := inf_iSup_eq _ _
        _ ≤ _ := iSup_le fun c => le_iSup_of_le c
          (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans le_sup_left)
            (inf_le_right.trans inf_le_right))
    have hNeg : Cᶜ ≤ ⨆ c, D i c ⊓ live c := by
      apply le_iSup_of_le z
      exact le_inf (show Cᶜ ≤ D i z from by
        unfold D
        rw [ite_eq_left rfl]
        exact le_sup_right) (le_top.trans hz.symm.le)
    exact sup_compl_eq_top.symm.trans_le (sup_le hPos hNeg)
  have hOn (i : V) (c : U) : C ⊓ D i c ≤ A i c := by
    unfold D
    rw [inf_sup_left,inf_left_idem]
    apply sup_le inf_le_right
    by_cases h : c = z
    · rw [ite_eq_left h,inf_compl_eq_bot]
      exact bot_le
    · rw [ite_eq_right h,inf_bot_eq]
      exact bot_le
  obtain ⟨q,hq,i,j,hij,u,v,w,hwu,hwv,hRec⟩ := hGlobal D p hCover
  have hCap : condition q ≤ C := condition_mono hq
  exact ⟨q,hq,i,j,hij,u,v,w,hwu,hwv,
    le_inf (le_inf ((le_inf hCap (hRec.trans (inf_le_left.trans inf_le_left))).trans (hOn i u))
      ((le_inf hCap (hRec.trans (inf_le_left.trans inf_le_right))).trans (hOn j v)))
      (hRec.trans inf_le_right)⟩

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1050000 in
theorem firstLiteral_activated_CC_and_alphabet (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν) (owner : Rows) (base : V)
    (R : Name (PosetRO (Q × G))) (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ActivatedNamedComparable V (FirstLiteralRaw ν) (fun c => c.valid M R) ∧
      ∃ code : FirstLiteralRaw ν ↪ V, (∀ c v, v ∈ c.support → v < code c) ∧
        ∀ (A : FirstLiteralRaw ν → B) (p : Q), (∀ g, A g ≤ g.valid M R) →
          (∀ g h w, g ≠ h → w ≤ g → w ≤ h →
            (condition p ⊓ (A g ⊓ A h)) ⊓ w.valid M R ≤ ⊥) →
          ∃ q ≤ p, ∃ d : V, ∀ g, d < code g → condition q ≤ (A g)ᶜ := by
  obtain ⟨H,M,hH,hM,hPure,hDense⟩ := firstLiteral_joint_station_and_marked_dense hν hων hGCH hAt owner base R
  let live (c : FirstLiteralRaw ν) := c.valid M R
  have hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) live :=
    activated_comparable_of_global_cover live (FirstLiteralRaw.empty hν) (FirstLiteralRaw.empty_valid hν)
      (fun A p hA => firstLiteral_internal_raw_chain_condition hν hων hGCH owner base hPure hDense hSym hRef A hA p)
  obtain ⟨code,hcode⟩ := firstLiteralRaw_ordinal_codes_above_support hν hAt
  refine ⟨H,M,hH,hM,hCC,code,hcode,?_⟩
  intro A p hA hp
  exact activated_antichain_bounded_by_alphabet (coherent_preparation_middle_protection_gch hν hGCH)
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i)) hCC code A p base hA hp

end LockedRows



namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

noncomputable def oldNextStationHeight (hν : ν.IsRegular) {H : N} (M : V → ActualStation H) (x : V) : N :=
  (M (printedBlockNext hν.aleph0_le x)).top

set_option maxHeartbeats 950000 in
/-- A later elementary station containing the old actual height
lookup fixes every earlier target below its height in the literal
strict station cut. No numerical replacement of the cut is made. -/
theorem oldStrictCut_contains_all_below_later_height (hν : ν.IsRegular)
    {H H' : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (J : ActualStation H')
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (p : Q) (x d : V) (hx : x < d)
    (hd : condition p ≤ beq J.top (check (L d))) :
    condition p ≤ strictNamedStationCut (printedHeightTest M) x d := by
  classical
  let e := printedBlockNext hν.aleph0_le x
  let Å := oldNextStationHeight hν M x
  have hOld : mem (check (L x) : N) Å = ⊤ :=
    ((hM e).atNonlimit (printedBlockNext_nonlimit hν.aleph0_le x)).2.2 x
      (printedBlockNext_gt hν.aleph0_le x).le
  have hb (z : V) : condition p ⊓ mem (check (L z) : N) J.top =
      condition p ⊓ mem (check (L z) : N) (check (L d)) := name_mem_context hd _
  have hX : condition p ≤ ordinalTrace L J.hull x := by
    have h := hb x
    rw [check_ordLabel_mem_exact,ite_eq_left hx,inf_top_eq] at h
    exact (inf_eq_left.1 h).trans (J.trace x).le
  have hÅ : condition p ≤ mem Å J.hull := hX.trans (hCaptured x)
  have hCover : (⨆ z : V, beq Å (check (L z))) = ⊤ :=
    ordinal_name_cover (succ ν).ord Å (M e).ordinal
  rw [← inf_top_eq (condition p),← hCover,inf_iSup_eq]
  apply iSup_le
  intro z
  let c : B := condition p ⊓ beq Å (check (L z))
  have hZ := (name_mem_context (show c ≤ beq Å (check (L z)) from inf_le_right) (check (L x))).le
  rw [hOld,inf_top_eq] at hZ
  have hBelow : c ≤ mem (check (L x) : N) (check (L z)) := hZ.trans inf_le_right
  by_cases xz : x < z
  · have hIn : c ≤ ordinalTrace L J.hull z := by
      change c ≤ mem (check (L z) : N) J.hull
      exact (le_inf inf_le_right (inf_le_left.trans hÅ)).trans (mem_congr_item _ _ _)
    have hd' : c ≤ mem (check (L z) : N) (check (L d)) := by
      exact ((le_inf inf_le_left (hIn.trans (J.trace z).ge)).trans (hb z).le).trans inf_le_right
    by_cases zd : z < d
    · exact (show c ≤ printedHeightTest M e z from inf_le_right).trans
        (strictNamedStationCut_witness (printedHeightTest M) e x z d xz zd)
    · rw [check_ordLabel_mem_exact,ite_eq_right zd] at hd'
      exact hd'.trans bot_le
  · rw [check_ordLabel_mem_exact,ite_eq_right xz] at hBelow
    exact hBelow.trans bot_le

set_option maxHeartbeats 850000 in
theorem actual_later_stations_capture_old_crossing_lookup (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    {H : N} (M : V → ActualStation H) (owner : Rows) (base : V)
    {E : Type u} (extra : E → N) (hE : #E ≤ ν) :
    ∃ H' : N, ∃ J : V → ActualStation H',
      NamedTransitive H' ∧
      (∃ (I : Type u) (params : I → N),
        ∀ i : V, ActualStationExtension H' params owner i (fun j => J j.val) (J i)) ∧
      (∀ e j, mem (extra j) (J e).hull = ⊤) ∧
      ∀ e x, ordinalTrace L (J e).hull x ≤ mem (oldNextStationHeight hν M x) (J e).hull := by
  let F := oldNextStationHeight hν M
  let K := E ⊕ ULift.{u} Bool
  let params (i : K) : N := match i with
    | .inl j => extra j
    | .inr t => if t.down then namedFamilyValues F else namedFamilyGraph L F
  have hBool : #(ULift.{u} Bool) ≤ ν := by
    rw [mk_uLift,Cardinal.mk_fintype,show Fintype.card Bool = 2 from rfl,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans hν.aleph0_le
  have hK : #K ≤ ν := by
    change #(E ⊕ ULift.{u} Bool) ≤ ν
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (add_le_add hE hBool).trans_eq ((add_eq_max hν.aleph0_le).trans (max_self _))
  obtain ⟨H',J,hT,_,hTop,hJ⟩ := actual_full_station_sequence_constructed_ambient hν hGCH params hK owner base
  have hp (e : V) (i : K) : mem (params i) (J e).hull = ⊤ :=
    top_unique ((hTop i).ge.trans ((hJ e).original i))
  refine ⟨H',J,hT,⟨K,params,hJ⟩,fun e j => hp e (.inl j),?_⟩
  intro e x
  exact station_lookup_namedFamily (J e).elementary hT L F (ordLabel_inj _) x
    (ordinalTrace L (J e).hull x) le_rfl (le_top.trans (hp e (.inr (ULift.up true))).ge)
      (le_top.trans (hp e (.inr (ULift.up false))).ge)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralStrictAtoms {H : N} (M : V → ActualStation H) (p : Q) (A : Set (ExactAtom V)) (d : V) :=
  {a ∈ A | condition p ≤ strictNamedStationCut (printedHeightTest M) a.targetVertex d}

def FirstLiteralCutDense {H : N} (M : V → ActualStation H) (R : Name (PosetRO (Q × G))) : Prop :=
  ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p,
    ∀ d : V, ∃ r : LiteralSignedStage ID M R,
      r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
      r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d

set_option maxHeartbeats 800000 in
theorem firstLiteral_source_complete_of_same_positive_refinement {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} {p q : LiteralSignedStage ID M R}
    (hP : q ≤ p) (hA : ∀ x z, ExactAtom.image x z ∈ q.atoms → ExactAtom.image x z ∈ p.atoms)
    (hD : FirstLiteralSourceComplete M R p) : FirstLiteralSourceComplete M R q := by
  intro x y z w hx hy e d b hb hd hx' hy'
  have h := hD x y z w (hA x z hx) (hA y w hy) e d b (hb.trans hP.1.1) hd hx' hy'
  have hle : (b,firstGraphRestrict q.earlier.2 d) ≤ (b,firstGraphRestrict p.earlier.2 d) :=
    ⟨le_rfl,firstGraphRestrict_mono d hP.1.2⟩
  exact h.imp (fun g => ((firstLiteralGuestBit R x y) : LowerSet (Q × G)).lower hle g)
    (fun g => (((firstLiteralGuestBit R x y)ᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower hle g)

set_option maxHeartbeats 1100000 in
theorem firstLiteral_cut_dense_of_source_dense (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G)))
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q) :
    FirstLiteralCutDense M R := by
  classical
  intro p
  obtain ⟨b,hb,hD⟩ := hDense p
  let target (a : b.atoms) := a.val.targetVertex
  let S := range target
  have hS : #S < ν := mk_range_le.trans_lt b.small
  obtain ⟨a,ha,e,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν M hM target b.small b.earlier.1
  let g := firstGraphEnsureVertices hν S hS b.earlier.2
  obtain ⟨q,hq,hCode,hAtoms⟩ := SignedStage.prefix_complete b (a,g)
    ⟨ha,firstGraphEnsureVertices_le hν S hS b.earlier.2⟩
  have hD' : FirstLiteralSourceComplete M R q :=
    firstLiteral_source_complete_of_same_positive_refinement hq
      (fun x z h => by simpa only [hAtoms] using h) hD
  let f (t : q.atoms) : b.atoms := ⟨t.val,by simpa only [← hAtoms] using t.property⟩
  let eqn (t : q.atoms) := e (f t)
  let depth (t : q.atoms) := δ (f t)
  have hSlot (t : q.atoms) : t.val.targetVertex < depth t ∧
      condition q.earlier.1 ≤ printedHeightTest M (eqn t) (depth t) := by
    rw [hCode]
    exact hδ (f t)
  have hHost : ∀ t ∈ q.atoms, t.targetVertex ∈ q.earlier.2.vertices := by
    intro t ht
    rw [hCode]
    exact Or.inr ⟨f ⟨t,ht⟩,rfl⟩
  refine ⟨q,hq.trans hb,?_⟩
  intro d
  obtain ⟨r,hr,hA⟩ := firstLiteral_all_cuts_legal q eqn depth hSlot hHost
    (fun x y z w hx hy i d hi hx' hy' => hD' x y z w hx hy i d q.earlier.1 le_rfl hi hx' hy') d
  refine ⟨r,hr,hA.trans ?_⟩
  ext t
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨h,?_⟩
    rw [hCode]
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_left hd] at ht
    exact inf_eq_left.1 ht
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    rw [hCode] at hs
    by_contra hd
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_right hd] at ht
    exact roSet_bot a ((condition_le_iff _ _).1 ((le_inf le_rfl hs).trans ht.le))

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralPhysicallyBelow {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) (d : V) : Prop :=
  (∀ v ∈ p.earlier.2.vertices, v < d) ∧ ∀ a ∈ p.atoms, a.targetVertex < d

set_option maxHeartbeats 1300000 in
/-- A genuinely compatible pair of earlier signed conditions lying
below a later station has a genuinely compatible strict-cut
refinement. Reusing its induced graph by merely deleting target
indices below d would not establish the required strict test. -/
theorem firstLiteral_common_strict_cut_below_later_station (hν : ν.IsRegular)
    {H H' : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G))) (hDense : FirstLiteralCutDense M R)
    (J : ActualStation H')
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (d : V) (p l r : LiteralSignedStage ID M R)
    (hpL : p ≤ l) (hpR : p ≤ r)
    (hL : FirstLiteralPhysicallyBelow l d) (hR : FirstLiteralPhysicallyBelow r d)
    (hd : condition p.earlier.1 ≤ beq J.top (check (L d))) :
    ∃ q ≤ p, ∃ s : LiteralSignedStage ID M R,
      q ≤ s ∧ s ≤ l ∧ s ≤ r ∧ FirstLiteralPhysicallyBelow s d ∧
      s.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
      s.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d := by
  obtain ⟨q,hq,hAll⟩ := hDense p
  obtain ⟨s,hs,hA⟩ := hAll d
  have hδ := (condition_mono hq.1.1).trans hd
  have below (x : V) (hx : x < d) :
      condition q.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) x d :=
    oldStrictCut_contains_all_below_later_height hν M hM J hCaptured q.earlier.1 x d hx hδ
  have extend (t : LiteralSignedStage ID M R) (ht : q ≤ t) (hPure : FirstLiteralPhysicallyBelow t d) :
      s ≤ t := by
    refine ⟨?_,?_⟩
    · rw [hs]
      refine ⟨ht.1.1,?_⟩
      have h := firstGraphRestrict_mono d ht.1.2
      rw [firstGraphRestrict_of_pure t.earlier.2 d hPure.1] at h
      exact h
    · rw [hA]
      intro a ha
      exact ⟨ht.2 ha,below a.targetVertex (hPure.2 a ha)⟩
  refine ⟨q,hq,s,?_,extend l (hq.trans hpL) hL,extend r (hq.trans hpR) hR,?_,hs,hA⟩
  · refine ⟨?_,?_⟩
    · rw [hs]
      exact ⟨le_rfl,firstGraphRestrict_weaker _ _⟩
    · rw [hA]
      exact fun _ h => h.1
  · constructor
    · rw [hs]
      exact firstGraphRestrict_pure _ _
    · rw [hA]
      intro a ha
      by_contra hn
      have hZero : strictNamedStationCut (printedHeightTest M) a.targetVertex d = ⊥ := by
        unfold strictNamedStationCut
        apply bot_unique
        apply iSup_le
        intro z
        exact (hn (z.property.1.trans z.property.2)).elim
      exact roSet_bot q.earlier.1 ((condition_le_iff _ _).1 (ha.2.trans hZero.le))

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1000000 in
theorem firstLiteral_lift_prep_keep_raw {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (s : LiteralSignedStage ID M R) (a : Q) (ha : a ≤ s.earlier.1) :
    ∃ t ≤ s, t.earlier.1 = a ∧ FirstLiteralRaw.ofSigned t = FirstLiteralRaw.ofSigned s := by
  obtain ⟨t,ht,hE,hA⟩ := SignedStage.prefix_complete s (a,s.earlier.2) ⟨ha,le_rfl⟩
  refine ⟨t,ht,congrArg Prod.fst hE,?_⟩
  have hG : t.earlier.2 = s.earlier.2 := by rw [hE]
  have hU (g h : FirstLiteralRaw ν) (hg : g.host = h.host) (ha : g.atoms = h.atoms) : g = h := by
    cases g
    cases h
    cases hg
    cases ha
    rfl
  exact hU _ _ hG hA

theorem firstLiteral_order_precisely_raw_and_prep {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (s t : LiteralSignedStage ID M R) :
    s ≤ t ↔ s.earlier.1 ≤ t.earlier.1 ∧ FirstLiteralRaw.ofSigned s ≤ FirstLiteralRaw.ofSigned t := by
  constructor
  · exact fun h => ⟨h.1.1,FirstLiteralRaw.ofSigned_mono h⟩
  · rintro ⟨h,hr⟩
    exact ⟨⟨h,hr.1⟩,hr.2⟩

noncomputable def firstLiteralRawLowerGate {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : PosetRO (LiteralSignedStage ID M R)) (g : FirstLiteralRaw ν) : LowerSet Q :=
  ⟨{a | ∃ s : LiteralSignedStage ID M R,
       s.earlier.1 = a ∧ FirstLiteralRaw.ofSigned s = g ∧ s ∈ roSet D},
    fun _ a ha => by
      rintro ⟨s,hs,hG,hD⟩
      obtain ⟨t,ht,htE,hCode⟩ := firstLiteral_lift_prep_keep_raw s a (hs.symm ▸ ha)
      exact ⟨t,htE,hCode.trans hG,(D : LowerSet (LiteralSignedStage ID M R)).lower ht hD⟩⟩

noncomputable def firstLiteralRawGate {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : PosetRO (LiteralSignedStage ID M R)) (g : FirstLiteralRaw ν) : B :=
  Heyting.Regular.toRegular (firstLiteralRawLowerGate D g)

set_option maxHeartbeats 1100000 in
theorem firstLiteralRawGate_exact_at_actual {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : PosetRO (LiteralSignedStage ID M R)) (s : LiteralSignedStage ID M R) :
    condition s.earlier.1 ≤ firstLiteralRawGate D (FirstLiteralRaw.ofSigned s) ↔ condition s ≤ D := by
  rw [condition_le_iff,condition_le_iff]
  constructor
  · intro h
    apply (regularize_roSet D s).1
    intro t ht
    have hT := (lower_mem_double (firstLiteralRawLowerGate D (FirstLiteralRaw.ofSigned s)) s.earlier.1).1 h
    obtain ⟨a,ha,u,hu,hG,hU⟩ := hT t.earlier.1 ht.1.1
    obtain ⟨t',ht',hE,hT'⟩ := firstLiteral_lift_prep_keep_raw t a ha
    have hLe : t' ≤ u := by
      apply (firstLiteral_order_precisely_raw_and_prep t' u).2
      rw [hE,hu,hT',hG]
      exact ⟨le_rfl,FirstLiteralRaw.ofSigned_mono ht⟩
    exact ⟨t',ht',(D : LowerSet (LiteralSignedStage ID M R)).lower hLe hU⟩
  · intro h
    apply (lower_mem_double (firstLiteralRawLowerGate D (FirstLiteralRaw.ofSigned s)) s.earlier.1).2
    intro a ha
    obtain ⟨t,ht,hE,hG⟩ := firstLiteral_lift_prep_keep_raw s a ha
    exact ⟨a,le_rfl,t,hE,hG,(D : LowerSet (LiteralSignedStage ID M R)).lower ht h⟩

set_option maxHeartbeats 900000 in
theorem firstLiteralRawGate_live {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : PosetRO (LiteralSignedStage ID M R)) (g : FirstLiteralRaw ν) :
    firstLiteralRawGate D g ≤ g.valid M R := by
  intro p hp
  apply (regularize_roSet (g.valid M R) p).1
  intro a ha
  obtain ⟨b,hb,s,he,hG,_⟩ := (lower_mem_double (firstLiteralRawLowerGate D g) p).1 hp a ha
  refine ⟨b,hb,(condition_le_iff _ _).1 ?_⟩
  rw [← he,← hG]
  exact FirstLiteralRaw.ofSigned_is_valid s

end LockedRows


namespace EastonGround
open Set Cardinal Ordinal Order
variable {P U V : Type u} [Preorder P] [Preorder U] [LinearOrder V] [WellFoundedLT V]
local notation "B" => PosetRO P

def activatedComp (live : U → B) (g h : U) : B := ⨆ w : {w : U // w ≤ g ∧ w ≤ h}, live w.val

theorem activatedComp_symm (live : U → B) (g h : U) :
    activatedComp live g h = activatedComp live h g := by
  unfold activatedComp
  apply le_antisymm
  · apply iSup_le
    intro w
    exact le_iSup (fun v : {v : U // v ≤ h ∧ v ≤ g} => live v.val) ⟨w.val,w.property.2,w.property.1⟩
  · apply iSup_le
    intro w
    exact le_iSup (fun v : {v : U // v ≤ g ∧ v ≤ h} => live v.val) ⟨w.val,w.property.2,w.property.1⟩

theorem activatedComp_self (live : U → B) (g : U) : live g ≤ activatedComp live g g :=
  le_iSup (fun w : {w : U // w ≤ g ∧ w ≤ g} => live w.val) ⟨g,le_rfl,le_rfl⟩

noncomputable def greedyActivatedAntichain (code : U → V) (live eligible : U → B) : U → B :=
  (InvImage.wf code wellFounded_lt).fix
    (fun g f => eligible g ⊓ (⨆ h : {h : U // code h < code g},
       f h.val h.property ⊓ activatedComp live h.val g)ᶜ)

theorem greedyActivatedAntichain_step (code : U → V) (live eligible : U → B) (g : U) :
    greedyActivatedAntichain code live eligible g =
      eligible g ⊓ (⨆ h : {h : U // code h < code g},
        greedyActivatedAntichain code live eligible h.val ⊓ activatedComp live h.val g)ᶜ := by
  unfold greedyActivatedAntichain
  exact WellFounded.fix_eq _ _ _

theorem greedyActivatedAntichain_eligible (code : U → V) (live eligible : U → B) (g : U) :
    greedyActivatedAntichain code live eligible g ≤ eligible g := by
  rw [greedyActivatedAntichain_step]
  exact inf_le_left

theorem greedyActivatedAntichain_guarded_disjoint (code : U → V) (hi : Function.Injective code)
    (live eligible : U → B) (g h w : U) (hne : g ≠ h) (hwg : w ≤ g) (hwh : w ≤ h) :
    (greedyActivatedAntichain code live eligible g ⊓ greedyActivatedAntichain code live eligible h) ⊓ live w ≤ ⊥ := by
  let A := greedyActivatedAntichain code live eligible
  have hl (g h : U) (hwg : w ≤ g) (hwh : w ≤ h) (hlt : code g < code h) :
      (A g ⊓ A h) ⊓ live w ≤ ⊥ := by
    have h₀ : A h ≤ (A g ⊓ activatedComp live g h)ᶜ := by
      rw [show A h = _ from greedyActivatedAntichain_step code live eligible h]
      exact inf_le_right.trans (compl_le_compl
        (le_iSup (fun x : {x : U // code x < code h} => A x.val ⊓ activatedComp live x.val h) ⟨g,hlt⟩))
    have h₁ : live w ≤ activatedComp live g h :=
      le_iSup (fun a : {a : U // a ≤ g ∧ a ≤ h} => live a.val) ⟨w,hwg,hwh⟩
    exact (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans h₁))
      (inf_le_left.trans (inf_le_right.trans h₀))).trans inf_compl_eq_bot.le
  rcases lt_or_gt_of_ne (fun h' => hne (hi h')) with h' | h'
  · exact hl g h hwg hwh h'
  · rw [inf_comm (A g) (A h)]
    exact hl h g hwh hwg h'

theorem greedyActivatedAntichain_covers_eligible (code : U → V) (live eligible : U → B)
    (hLive : ∀ g, eligible g ≤ live g) (g : U) :
    eligible g ≤ ⨆ h, greedyActivatedAntichain code live eligible h ⊓ activatedComp live g h := by
  let A := greedyActivatedAntichain code live eligible
  let S := ⨆ h : {h : U // code h < code g}, A h.val ⊓ activatedComp live h.val g
  have hA : A g = eligible g ⊓ Sᶜ := greedyActivatedAntichain_step code live eligible g
  calc
    eligible g = eligible g ⊓ (S ⊔ Sᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
    _ = (eligible g ⊓ S) ⊔ A g := by rw [inf_sup_left,hA]
    _ ≤ _ := by
      apply sup_le
      · refine inf_le_right.trans (iSup_le (fun h => le_iSup_of_le h.val ?_))
        rw [activatedComp_symm live h.val g]
      · exact le_iSup_of_le g (le_inf le_rfl
          ((greedyActivatedAntichain_eligible code live eligible g).trans
            ((hLive g).trans (activatedComp_self live g))))

end EastonGround


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows U : Type u} {ν : Cardinal.{u}} [Preorder U]
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

set_option maxHeartbeats 1150000 in
theorem activated_bank_bound_at_later_station (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (base : V) {H : N} (hH : NamedTransitive H) (J : ActualStation H) (d : V)
    {live : U → B} (hCC : ActivatedNamedComparable V U live)
    (code : U ↪ V) (A : U → B) (hLive : ∀ a, A a ≤ live a)
    (hAnti : ∀ g h w : U, g ≠ h → w ≤ g → w ≤ h → (A g ⊓ A h) ⊓ live w ≤ ⊥)
    (p : Q) (hd : condition p ≤ beq J.top (check (L d)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) J.hull)
    (hA : condition p ≤ mem (earlierMaskName (L ∘ code) A) J.hull) :
    ∃ q ≤ p, ∀ a, d ≤ code a → condition q ≤ (A a)ᶜ := by
  classical
  let W := earlierMaskName (L ∘ code) A
  have hν' := isRegular_succ hν.aleph0_le
  have : Nonempty V := ⟨base⟩
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hν']
    exact one_lt_aleph0.trans_le hν'.aleph0_le))
  obtain ⟨q,hq,b,hb⟩ := activated_antichain_bounded_by_alphabet
    (coherent_preparation_middle_protection_gch hν hGCH)
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i)) hCC code A p base hLive
    (fun g h w hne hwg hwh => (inf_le_inf inf_le_right le_rfl).trans (hAnti g h w hne hwg hwh))
  obtain ⟨c,hc⟩ := exists_gt b
  have hSub : condition q ≤ sub W (check (L c)) := by
    apply le_iInf
    intro k
    apply le_himp_iff.2
    change condition q ⊓ A k ≤ mem (check (L (code k)) : N) (check (L c))
    rw [check_ordLabel_mem_exact]
    by_cases hlt : code k < c
    · rw [ite_eq_left hlt]
      exact le_top
    · rw [ite_eq_right hlt]
      exact (le_inf (inf_le_right : condition q ⊓ A k ≤ A k)
        (inf_le_left.trans (hb k (hc.trans_le (le_of_not_gt hlt))))).trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  have hAnt : Antitone (fun j : V => mem (check (L j)) J.hull) := by
    intro x y hxy
    change ordinalTrace L J.hull y ≤ ordinalTrace L J.hull x
    rw [← J.trace x,← J.trace y]
    exact ordinal_name_antitone (succ ν).ord J.top J.ordinal hxy
  have hCap := station_capture_bounded_ordinal_bank J.elementary hH (succ ν).ord W (condition q)
    ((condition_mono hq).trans hA) ((condition_mono hq).trans hJ) hAnt c hSub
  refine ⟨q,hq,fun a ha => ?_⟩
  let e : B := condition q ⊓ A a
  have hWA : e ≤ mem (check (L (code a))) W :=
    inf_le_right.trans (earlierMaskName_read (P := Q) (L ∘ code)
      (fun i j he => code.injective (ordLabel_inj _ _ _ he)) A a).ge
  have hIn : e ≤ mem (check (L (code a))) J.hull := (le_inf inf_le_left hWA).trans (hCap _)
  have heq : e ≤ beq J.top (check (L d)) := inf_le_left.trans ((condition_mono hq).trans hd)
  have hMem := (le_inf le_rfl (hIn.trans (J.trace (code a)).ge)).trans
    (mem_congr_set (z := check (L (code a))) (heq.trans (by rw [beq_iff]; exact inf_le_left)))
  rw [check_ordLabel_mem_exact,ite_eq_right (not_lt_of_ge ha)] at hMem
  exact le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 hMem)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows I : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

noncomputable def firstLiteralPartitionEligible {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : I → PosetRO (LiteralSignedStage ID M R))
    (c : FirstLiteralRaw ν) : B :=
  ⨆ i, firstLiteralRawGate (D i) c

theorem firstLiteralPartitionEligible_live {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : I → PosetRO (LiteralSignedStage ID M R))
    (c : FirstLiteralRaw ν) : firstLiteralPartitionEligible D c ≤ c.valid M R :=
  iSup_le (fun i => firstLiteralRawGate_live (D i) c)

noncomputable def firstLiteralPartitionBank {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : I → PosetRO (LiteralSignedStage ID M R)) (code : FirstLiteralRaw ν ↪ V) : N :=
  earlierMaskName (L ∘ code) (greedyActivatedAntichain code (fun c => c.valid M R) (firstLiteralPartitionEligible D))

set_option maxHeartbeats 1400000 in
theorem firstLiteral_activated_partition_member {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (D : I → PosetRO (LiteralSignedStage ID M R))
    (hD : (⨆ i, D i) = ⊤) (code : FirstLiteralRaw ν ↪ V) (d : V)
    (p : LiteralSignedStage ID M R)
    (hBound : ∀ c, d ≤ code c → condition p.earlier.1 ≤
      (greedyActivatedAntichain code (fun c => c.valid M R) (firstLiteralPartitionEligible D) c)ᶜ) :
    ∃ q ≤ p, ∃ t : LiteralSignedStage ID M R, q ≤ t ∧ code (FirstLiteralRaw.ofSigned t) < d ∧
      ∃ i, condition t ≤ D i := by
  let alive (c : FirstLiteralRaw ν) := c.valid M R
  let E := firstLiteralPartitionEligible D
  let A := greedyActivatedAntichain code alive E
  obtain ⟨q,hq,i,hi⟩ := condition_choose (p := p) (D := D) (hD.symm ▸ le_top)
  let c := FirstLiteralRaw.ofSigned q
  have hE : condition q.earlier.1 ≤ E c :=
    ((firstLiteralRawGate_exact_at_actual (D i) q).2 hi).trans
      (le_iSup (fun i => firstLiteralRawGate (D i) c) i)
  obtain ⟨a,ha,h,hh⟩ := condition_choose
    (hE.trans (greedyActivatedAntichain_covers_eligible code alive E (firstLiteralPartitionEligible_live D) c))
  have hlt : code h < d := by
    by_contra! hn
    have hh' := hh.trans inf_le_left
    have hN := (condition_mono (ha.trans hq.1.1)).trans (hBound h hn)
    exact incompatible_decided_signs a (A h) hh' hN
  obtain ⟨b,hb,w,hw⟩ := condition_choose (show condition a ≤
    ⨆ w : {u : FirstLiteralRaw ν // u ≤ c ∧ u ≤ h}, alive w.val from hh.trans inf_le_right)
  have hRight : condition b ≤ E h :=
    (condition_mono hb).trans (hh.trans (inf_le_left.trans (greedyActivatedAntichain_eligible code alive E h)))
  obtain ⟨s,hs,j,hj⟩ := condition_choose (show condition b ≤ ⨆ i, firstLiteralRawGate (D i) h from hRight)
  obtain ⟨q',hqP,hqShape⟩ := FirstLiteralRaw.valid_gives_signed w.val s ((condition_mono hs).trans hw)
  obtain ⟨t,htP,htShape⟩ := FirstLiteralRaw.valid_gives_signed h s
    (hj.trans (firstLiteralRawGate_live (D j) h))
  have hqp : q' ≤ q := by
    apply (firstLiteral_order_precisely_raw_and_prep q' q).2
    rw [hqP,hqShape]
    exact ⟨hs.trans (hb.trans ha),w.property.1⟩
  have hqt : q' ≤ t := by
    apply (firstLiteral_order_precisely_raw_and_prep q' t).2
    rw [hqP,htP,hqShape,htShape]
    exact ⟨le_rfl,w.property.2⟩
  refine ⟨q',hqp.trans hq,t,hqt,htShape.symm ▸ hlt,j,?_⟩
  apply (firstLiteralRawGate_exact_at_actual (D j) t).1
  rw [htP,htShape]
  exact hj

set_option maxHeartbeats 1550000 in
/-- A true pure decision on the whole first-signed earlier forcing,
at the actual height of a later station. Arbitrary real partitions
are permitted, and the output is an actual condition, not a
comparison inside a Boolean quotient. -/
theorem firstLiteral_pure_named_partition_at_later_station (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (base : V) {H H' : N} (hH' : NamedTransitive H') (J : ActualStation H') (d : V)
    {J₀ : Type u} {params : J₀ → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (R : Name (PosetRO (Q × G))) (hDense : FirstLiteralCutDense M R)
    (hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) (fun c => c.valid M R))
    (code : FirstLiteralRaw ν ↪ V) (hCode : ∀ c v, v ∈ c.support → v < code c)
    (D : I → PosetRO (LiteralSignedStage ID M R)) (hD : (⨆ i, D i) = ⊤)
    (p : LiteralSignedStage ID M R) (hp : FirstLiteralPhysicallyBelow p d)
    (hd : condition p.earlier.1 ≤ beq J.top (check (L d)))
    (hJ : condition p.earlier.1 ≤ mem (check (ordPreset (succ ν).ord)) J.hull)
    (hA : condition p.earlier.1 ≤ mem (firstLiteralPartitionBank D code) J.hull) :
    ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧ ∃ i, condition q ≤ D i := by
  let live (c : FirstLiteralRaw ν) := c.valid M R
  let E := firstLiteralPartitionEligible D
  let A := greedyActivatedAntichain code live E
  have hL (c : FirstLiteralRaw ν) : A c ≤ live c :=
    (greedyActivatedAntichain_eligible code live E c).trans (firstLiteralPartitionEligible_live D c)
  obtain ⟨a,ha,hBound⟩ := activated_bank_bound_at_later_station hν hGCH base hH' J d hCC code A hL
    (greedyActivatedAntichain_guarded_disjoint code code.injective live E) p.earlier.1 hd hJ hA
  obtain ⟨p',hp',hpA,_⟩ := firstLiteral_lift_prep_keep_raw p a ha
  have hpA' : ∀ c, d ≤ code c → condition p'.earlier.1 ≤ (A c)ᶜ := by
    rw [hpA]
    exact hBound
  obtain ⟨q,hq,t,hqt,hlt,i,hi⟩ := firstLiteral_activated_partition_member D hD code d p' hpA'
  have hqp := hq.trans hp'
  have ht : FirstLiteralPhysicallyBelow t d := by
    constructor
    · intro v hv
      exact (hCode (FirstLiteralRaw.ofSigned t) v (Or.inl hv)).trans hlt
    · intro c hc
      exact (hCode (FirstLiteralRaw.ofSigned t) c.targetVertex (Or.inr (Or.inr ⟨c,hc,rfl⟩))).trans hlt
  obtain ⟨w,hw,s,hs,hsP,hsT,hsδ,_,_⟩ :=
    firstLiteral_common_strict_cut_below_later_station hν M hM R hDense J hCaptured d q p t hqp hqt hp ht
      ((condition_mono hqp.1.1).trans hd)
  exact ⟨s,hsP,hsδ,i,(condition_mono hsT).trans hi⟩

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1300000 in
/-- For any original earlier guest graph name, construct its actual
station history before receiving the arbitrary partition on its
signed prior forcing. Then construct the next station history where
pure decisions are always possible. -/
theorem actual_second_station_pure_partition (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (hAt : (2 : Cardinal) ^ ν = succ ν) (owner : Rows) (base : V)
    (R : Name (PosetRO (Q × G))) (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (K : Type u) (params : K → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      FirstLiteralCutDense M R ∧
      ∀ {I : Type u} (later : Rows) (D : I → PosetRO (LiteralSignedStage ID M R)), (⨆ i, D i) = ⊤ →
        ∃ H' : N, ∃ J : V → ActualStation H', NamedTransitive H' ∧
          (∃ (K : Type u) (params : K → N), ∀ i : V,
            ActualStationExtension H' params later i (fun j => J j.val) (J i)) ∧
          ∀ (e d : V) (p : LiteralSignedStage ID M R), FirstLiteralPhysicallyBelow p d →
              condition p.earlier.1 ≤ printedHeightTest J e d →
                ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧ ∃ i, condition q ≤ D i := by
  obtain ⟨H,M,hH,⟨K,params,hM⟩,hPure,hDense⟩ :=
    firstLiteral_joint_station_and_marked_dense hν hων hGCH hAt owner base R
  have hCut := firstLiteral_cut_dense_of_source_dense hν M hM R (fun p => by
    obtain ⟨q,hq,hS,_⟩ := hDense p
    exact ⟨q,hq,hS⟩)
  let live (c : FirstLiteralRaw ν) := c.valid M R
  have hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) live :=
    activated_comparable_of_global_cover live (FirstLiteralRaw.empty hν) (FirstLiteralRaw.empty_valid hν)
      (fun A p hA => firstLiteral_internal_raw_chain_condition hν hων hGCH owner base hPure hDense hSym hRef A hA p)
  obtain ⟨code,hCode⟩ := firstLiteralRaw_ordinal_codes_above_support hν hAt
  refine ⟨H,M,hH,⟨K,params,hM⟩,hCut,?_⟩
  intro I later D hD
  let Label := ULift.{u} Bool
  let pars (i : Label) : N := if i.down then firstLiteralPartitionBank D code else check (ordPreset (succ ν).ord)
  have hLabel : #Label ≤ ν := by
    change #(ULift.{u} Bool) ≤ ν
    rw [mk_uLift,Cardinal.mk_fintype,show Fintype.card Bool = 2 from rfl,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans hν.aleph0_le
  obtain ⟨H',J,hH',hJ,hPar,hLookup⟩ :=
    actual_later_stations_capture_old_crossing_lookup hν hGCH M later base pars hLabel
  refine ⟨H',J,hH',hJ,?_⟩
  intro e d p hPhys hHeight
  exact firstLiteral_pure_named_partition_at_later_station hν hGCH base hH' (J e) d
    M hM (hLookup e) R hCut hCC code hCode D hD p hPhys hHeight
      (le_top.trans (hPar e (ULift.up false)).ge) (le_top.trans (hPar e (ULift.up true)).ge)

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows T E : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

set_option maxHeartbeats 1000000 in
/-- Arbitrarily many old owner-height banks can coexist in four
actual parent names. A later station accesses exactly the row whose
old stage label belongs to the station; the stage alphabet need not
fit the checked local cut. -/
theorem actual_later_stations_capture_indexed_old_crossings (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (encode : T → PSet.{u}) (hEncode : ∀ t u, PSet.Equiv (encode t) (encode u) → t = u)
    (H : T → N) (M : ∀ t, V → ActualStation (H t))
    (owner : Rows) (base : V) (extra : E → N) (hE : #E ≤ ν) :
    ∃ H' : N, ∃ J : V → ActualStation H', NamedTransitive H' ∧
      (∃ (I : Type u) (params : I → N),
        ∀ i : V, ActualStationExtension H' params owner i (fun j => J j.val) (J i)) ∧
      (∀ e j, mem (extra j) (J e).hull = ⊤) ∧
      ∀ e t x, mem (check (encode t)) (J e).hull ⊓ ordinalTrace L (J e).hull x ≤
        mem (oldNextStationHeight hν (M t) x) (J e).hull := by
  let F (t : T) := oldNextStationHeight hν (M t)
  let Values (t : T) := namedFamilyValues (F t)
  let Graph (t : T) := namedFamilyGraph L (F t)
  let Four := ULift.{u} (Fin 4)
  let K := E ⊕ Four
  let params (i : K) : N := match i with
    | .inl e => extra e
    | .inr k => match k.down.val with
      | 0 => namedFamilyValues Values
      | 1 => namedFamilyGraph encode Values
      | 2 => namedFamilyValues Graph
      | _ => namedFamilyGraph encode Graph
  have hf : #Four ≤ ν := by
    change #(ULift.{u} (Fin 4)) ≤ ν
    rw [mk_uLift,mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans hν.aleph0_le
  have hK : #K ≤ ν := by
    change #(E ⊕ Four) ≤ ν
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add hE hf).trans_eq ((add_eq_max hν.aleph0_le).trans (max_self _))
  obtain ⟨H',J,hT,_,hTop,hJ⟩ := actual_full_station_sequence_constructed_ambient hν hGCH params hK owner base
  have hp (e : V) (i : K) : mem (params i) (J e).hull = ⊤ :=
    top_unique ((hTop i).ge.trans ((hJ e).original i))
  refine ⟨H',J,hT,⟨K,params,hJ⟩,fun e a => hp e (.inl a),?_⟩
  intro e t x
  let c : B := mem (check (encode t)) (J e).hull ⊓ ordinalTrace L (J e).hull x
  have hV : c ≤ mem (Values t) (J e).hull :=
    station_lookup_namedFamily (J e).elementary hT encode Values hEncode t c inf_le_left
      (le_top.trans (hp e (.inr (ULift.up 0))).ge) (le_top.trans (hp e (.inr (ULift.up 1))).ge)
  have hG : c ≤ mem (Graph t) (J e).hull :=
    station_lookup_namedFamily (J e).elementary hT encode Graph hEncode t c inf_le_left
      (le_top.trans (hp e (.inr (ULift.up 2))).ge) (le_top.trans (hp e (.inr (ULift.up 3))).ge)
  exact station_lookup_namedFamily (J e).elementary hT L (F t) (ordLabel_inj _) x c inf_le_right hV hG

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1250000 in
theorem firstLiteral_disjoint_gates_with_active_comp {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} {X Y : PosetRO (LiteralSignedStage ID M R)} (hXY : Disjoint X Y)
    {g h w : FirstLiteralRaw ν} (hwg : w ≤ g) (hwh : w ≤ h) :
    (firstLiteralRawGate X g ⊓ firstLiteralRawGate Y h) ⊓ w.valid M R ≤ ⊥ := by
  intro p hp
  have hP := (condition_le_iff _ _).2 hp
  have hg := hP.trans (inf_le_left.trans inf_le_left)
  have hh := hP.trans (inf_le_left.trans inf_le_right)
  have hw := hP.trans inf_le_right
  obtain ⟨a,ha,hA⟩ := FirstLiteralRaw.valid_gives_signed g p (hg.trans (firstLiteralRawGate_live X g))
  obtain ⟨b,hb,hB⟩ := FirstLiteralRaw.valid_gives_signed h p (hh.trans (firstLiteralRawGate_live Y h))
  obtain ⟨c,hc,hC⟩ := FirstLiteralRaw.valid_gives_signed w p hw
  have hCA : c ≤ a := by
    apply (firstLiteral_order_precisely_raw_and_prep c a).2
    rw [hc,ha,hC,hA]
    exact ⟨le_rfl,hwg⟩
  have hCB : c ≤ b := by
    apply (firstLiteral_order_precisely_raw_and_prep c b).2
    rw [hc,hb,hC,hB]
    exact ⟨le_rfl,hwh⟩
  have hXA : condition a ≤ X := (firstLiteralRawGate_exact_at_actual X a).1 (by rwa [ha,hA])
  have hYB : condition b ≤ Y := (firstLiteralRawGate_exact_at_actual Y b).1 (by rwa [hb,hB])
  exact (roSet_bot c ((condition_le_iff _ _).1
    ((le_inf ((condition_mono hCA).trans hXA) ((condition_mono hCB).trans hYB)).trans
      (disjoint_iff_inf_le.1 hXY)))).elim

noncomputable def firstLiteralRawPossibility {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (X : PosetRO (LiteralSignedStage ID M R)) : B :=
  ⨆ g, firstLiteralRawGate X g

theorem firstLiteralRawPossibility_pos {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} {X : PosetRO (LiteralSignedStage ID M R)}
    (p : LiteralSignedStage ID M R) (hp : condition p ≤ X) :
    condition p.earlier.1 ≤ firstLiteralRawPossibility X :=
  ((firstLiteralRawGate_exact_at_actual X p).2 hp).trans
    (le_iSup (fun g => firstLiteralRawGate X g) (FirstLiteralRaw.ofSigned p))

set_option maxHeartbeats 1250000 in
theorem firstLiteral_bounds_raw_possibility {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (hP : Protects Q V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) (fun c => c.valid M R))
    (F : V → PosetRO (LiteralSignedStage ID M R))
    (hDis : ∀ x y, x ≠ y → Disjoint (F x) (F y)) (p₀ : Q) (base : V) :
    ∃ p ≤ p₀, ∃ b : V, ∀ z > b, condition p ≤ (firstLiteralRawPossibility (F z))ᶜ := by
  classical
  let T (x : V) := firstLiteralRawPossibility (F x)
  by_contra! hn
  have hUnb (b : V) : condition p₀ ≤ ⨆ x : Ioi b, T x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    have hNo : ¬ condition r ≤ (⨆ x : Ioi b, T x.val)ᶜ := by
      intro h
      obtain ⟨z,hz,hnz⟩ := hn r hr b
      exact hnz (h.trans (compl_le_compl (le_iSup_of_le (⟨z,hz⟩ : Ioi b) le_rfl)))
    rw [condition_le_iff] at hNo
    let U : B := ⨆ x : Ioi b, T x.val
    change r ∉ ((U : LowerSet Q)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (U : LowerSet Q) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hsT⟩ := hNeg
    have hRead : condition s ≤ U := (condition_le_iff s U).2 hsT
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let D (i x : V) := namedIncreasingRead T i x
  have hD (i : V) : condition p₀ ≤ ⨆ x, D i x := namedIncreasingRead_total hP hSize T p₀ base hUnb i
  let A (i : V) (g : FirstLiteralRaw ν) := ⨆ x, D i x ⊓ firstLiteralRawGate (F x) g
  have hTot (i : V) : condition p₀ ≤ ⨆ g, A i g ⊓ g.valid M R := by
    apply (hD i).trans
    apply iSup_le
    intro x
    have h := namedIncreasingRead_le T i x
    change D i x ≤ ⨆ g : FirstLiteralRaw ν, firstLiteralRawGate (F x) g at h
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    exact le_iSup_of_le g (le_inf (le_iSup (fun x => D i x ⊓ firstLiteralRawGate (F x) g) x)
      (inf_le_right.trans (firstLiteralRawGate_live (F x) g)))
  obtain ⟨r,hr,i,j,hij,g,h,w,hwg,hwh,hRead⟩ := hCC A p₀ hTot
  obtain ⟨s,hs,x,hx⟩ := condition_choose (show condition r ≤ A i g from hRead.trans (inf_le_left.trans inf_le_left))
  obtain ⟨t,ht,y,hy⟩ := condition_choose (show condition s ≤ A j h from
    (condition_mono hs).trans (hRead.trans (inf_le_left.trans inf_le_right)))
  have h1 := (condition_mono ht).trans hx
  have hlt : x < y := by
    apply lt_of_not_ge
    intro hn
    have hd := namedIncreasingRead_increasing T hij hn
    exact roSet_bot t ((condition_le_iff _ _).1 ((le_inf (h1.trans inf_le_left)
      (hy.trans inf_le_left)).trans (disjoint_iff_inf_le.1 hd)))
  exact roSet_bot t ((condition_le_iff _ _).1
    ((le_inf (le_inf (h1.trans inf_le_right) (hy.trans inf_le_right))
        ((condition_mono (ht.trans hs)).trans (hRead.trans inf_le_right))).trans
      (firstLiteral_disjoint_gates_with_active_comp (hDis x y hlt.ne) hwg hwh)))

set_option maxHeartbeats 1400000 in
theorem firstLiteral_protects_middle {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (hP : Protects Q V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) (fun c => c.valid M R))
    (base : V) : Protects (LiteralSignedStage ID M R) V ν := by
  intro I hI F _ hDis
  let E (i : I) (b : V) : B := (⨆ x : Ioi b, firstLiteralRawPossibility (F i x.val))ᶜ
  have hE (i : I) : (⨆ b, E i b) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,b,hb⟩ := firstLiteral_bounds_raw_possibility hP hSize hCC (F i) (hDis i) r base
    refine ⟨s,hs,b,(condition_le_iff _ _).1 ?_⟩
    unfold E
    rw [compl_iSup]
    exact le_iInf fun x => hb x.val x.property
  have hMono (i : I) : Monotone (E i) := by
    intro b c hbc
    apply compl_le_compl
    apply iSup_le
    intro x
    exact le_iSup_of_le (⟨x.val,hbc.trans_lt x.property⟩ : Ioi b) le_rfl
  apply bot_unique
  intro w hw
  obtain ⟨a,ha,b,hb⟩ := joint_witness_bound hP hI E w.earlier.1 hE
  have hBound (i : I) : condition a ≤ E i b :=
    (hb i).trans (iSup_le fun z => hMono i z.property)
  obtain ⟨w',hw',hA,_⟩ := firstLiteral_lift_prep_keep_raw w a ha
  have hw'' := ((CofEvent F : PosetRO (LiteralSignedStage ID M R)) :
    LowerSet (LiteralSignedStage ID M R)).lower hw' hw
  have hPos : condition w' ≤ ⨆ i : I, ⨆ x : Ioi b, F i x.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 hw'' b)
  obtain ⟨s,hs,i,hi⟩ := condition_choose hPos
  obtain ⟨t,ht,x,hx⟩ := condition_choose hi
  have hTrue := firstLiteralRawPossibility_pos t hx
  have hta : t.earlier.1 ≤ a := by
    rw [← hA]
    exact (ht.trans hs).1.1
  have hn : condition t.earlier.1 ≤ (firstLiteralRawPossibility (F i x.val))ᶜ :=
    ((condition_mono hta).trans (hBound i)).trans
      (compl_le_compl (le_iSup (fun x : Ioi b => firstLiteralRawPossibility (F i x.val)) x))
  exact (incompatible_decided_signs t.earlier.1 (firstLiteralRawPossibility (F i x.val)) hTrue hn).elim

end LockedRows




namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)

theorem printedBlock_separated (i j : V) (hij : i < j) :
    printedBlockBase i + ν.ord ≤ printedBlockBase j := by
  unfold printedBlockBase
  have hs : i.toOrd.val + 1 ≤ j.toOrd.val := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.2 hij
  calc
    ν.ord * i.toOrd.val + ν.ord = ν.ord * (i.toOrd.val + 1) := by rw [mul_add,mul_one]
    _ ≤ ν.ord * j.toOrd.val := mul_le_mul_right hs ν.ord

theorem printedBlock_gamma_separated (hν : ℵ₀ ≤ ν) (i j : V) (hij : i < j) (k l : K) :
    printedBlockGamma hν i k < printedBlockGamma hν j l := by
  change (printedBlockGamma hν i k).toOrd.val < (printedBlockGamma hν j l).toOrd.val
  rw [printedBlockGamma_ord,printedBlockGamma_ord]
  have h := (add_lt_add_iff_left (printedBlockBase i)).2 (Set.mem_Iio.1 k.toOrd.property)
  have h'' : printedBlockBase j ≤ printedBlockBase j + l.toOrd.val := by
    simpa only [add_zero] using ((add_le_add_iff_left (printedBlockBase j)).2
      (show (0 : Ordinal.{u}) ≤ l.toOrd.val from zero_le))
  exact h.trans_le ((printedBlock_separated i j hij).trans h'')

theorem printedBlock_distinct_source_keys {H : N} (hν : ℵ₀ ≤ ν)
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (i j : V) (hne : i ≠ j) (k l : K) (z : N) :
    Disjoint (printedWindowKey hν M i z k) (printedWindowKey hν M j z l) := by
  let s (i : V) (k : K) := printedBlockNext hν (printedBlockGamma hν i k)
  have hSep (i j : V) (hij : i < j) (k l : K) :
      beq (M (s i k)).top (M (s j l)).top = ⊥ :=
    strictStation_distinct _ _ (M (s j l)).ordinal
      ((good (s j l)).strictlyAbove ⟨s i k,printedBlockNext_mono hν (printedBlock_gamma_separated hν i j hij k l)⟩)
  have hDiff : beq (M (s i k)).top (M (s j l)).top = ⊥ := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hSep i j h k l
    · rw [beq_symm]
      exact hSep j i h l k
  apply disjoint_iff_inf_le.2
  exact ((le_inf ((inf_le_left.trans (inf_le_right : printedWindowKey hν M i z k ≤
      beq z (M (s i k)).top)).trans (beq_symm _ _).le)
    (inf_le_right.trans (inf_le_right : printedWindowKey hν M j z l ≤
      beq z (M (s j l)).top))).trans (beq_trans _ _ _)).trans_eq hDiff

theorem printedAllowed_distinct_source {H : N} (hν : ℵ₀ ≤ ν)
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (i j : V) (hne : i ≠ j) (z : N) :
    Disjoint (printedAllowedValue M i z) (printedAllowedValue M j z) := by
  rw [← printedWindowKey_all hν M i z,← printedWindowKey_all hν M j z]
  apply disjoint_iff_inf_le.2
  rw [iSup_inf_eq]
  apply iSup_le
  intro k
  rw [inf_iSup_eq]
  apply iSup_le
  intro l
  exact disjoint_iff_inf_le.1 (printedBlock_distinct_source_keys hν M good i j hne k l z)

end LockedRows

#print axioms LockedRows.printedAllowed_distinct_source

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- The exact use of the repaired padding in §1.16 Point (ii).
A marked earlier candidate of the same source must be an outside
promise, not a positive move of any source. -/
theorem printedMarkedEarlierCandidate_negative (hν : ℵ₀ ≤ ν) {H : N}
    {I : Type u} {p : I → N} {a : Rows} (M : V → ActualStation H)
    (good : ∀ i, ActualStationExtension H p a i (fun j => M j.val) (M i))
    (f : Set (V × V)) (ban : Set V) (r : Q) (i y z : V)
    (hFunction : ∀ x u v, (x,u) ∈ f → (x,v) ∈ f → u = v)
    (hLegal : ∀ x u, (x,u) ∈ f → condition r ≤ printedAllowedValue M x (check (L u)))
    (hMove : (i,z) ∈ f) (hEarlier : y < z)
    (hCandidate : condition r ≤ printedAllowedValue M i (check (L y)))
    (hMark : y ∈ ban ∨ ∃ x, (x,y) ∈ f) : y ∈ ban := by
  rcases hMark with h | ⟨x,hx⟩
  · exact h
  have ex : x = i := by
    by_contra hne
    have hDis := printedAllowed_distinct_source hν M good x i hne (check (L y))
    exact roSet_bot r ((condition_le_iff _ _).1
      ((le_inf (hLegal x y hx) hCandidate).trans (disjoint_iff_inf_le.1 hDis)))
  subst x
  exact (hEarlier.ne (hFunction i y z hx hMove)).elim

end LockedRows


namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralSameBlockPad (hν : ν.IsRegular) {H : N} {M : V → ActualStation H}
    {R : Name (PosetRO (Q × G))} (p : LiteralSignedStage ID M R) : Prop :=
  ∀ x z, ExactAtom.image x z ∈ p.atoms → ∃ k : K,
    condition p.earlier.1 ≤ printedWindowKey hν.aleph0_le M x (check (L z)) k ∧
      ∀ l : Iio k, ∃ w ∈ p.earlier.2.vertices,
        condition p.earlier.1 ≤ printedHeightTest M
          (printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le x l.val)) w

set_option maxHeartbeats 1450000 in
set_option maxHeartbeats 1450000 in
/-- The dense repaired §1.16(e),(f): only actual earlier candidates
in the SAME source block are loaded, not the stronger false numeric
interval. Positive source and target pairs stay exactly unchanged. -/
theorem firstLiteral_same_block_pad_dense (hν : ν.IsRegular)
    {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (p : LiteralSignedStage ID M R) :
    ∃ q ≤ p, FirstLiteralSameBlockPad hν q ∧ firstLiteralMarked q ∧
      ∀ x z, ExactAtom.image x z ∈ q.atoms ↔ ExactAtom.image x z ∈ p.atoms := by
  classical
  obtain ⟨a,ha,hSlots⟩ := firstLiteral_choose_positive_station_heights hν p p p.earlier.1 le_rfl le_rfl
  let T := {t : V × V | ExactAtom.image t.1 t.2 ∈ p.atoms}
  let f (t : T) : p.atoms := ⟨ExactAtom.image t.val.1 t.val.2,t.property⟩
  have hi : Function.Injective f := by
    intro t u h
    have he := congrArg Subtype.val h
    change ExactAtom.image t.val.1 t.val.2 = ExactAtom.image u.val.1 u.val.2 at he
    obtain ⟨h₁,h₂⟩ := ExactAtom.image.inj he
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hT : #T < ν := (mk_le_of_injective hi).trans_lt p.small
  choose k hk using fun t : T => hSlots t.val.1 t.val.2 (Or.inl t.property)
  let J := Σ t : T, Iio (k t)
  have hJ : #J < ν := by
    change #(Σ t : T, Iio (k t)) < ν
    rw [mk_sigma]
    exact sum_lt_of_isRegular hν hT (fun i => DeltaCount.stage_initial_small (k i))
  let station (t : J) := printedBlockNext hν.aleph0_le (printedBlockGamma hν.aleph0_le t.1.val.1 t.2.val)
  let height (t : J) := (M (station t)).top
  have hOrd (t : J) : condition a ≤ mem (height t) (check (.mk V L)) := by
    have h := (M (station t)).ordinal
    rw [check_ordPreset] at h
    exact h.symm ▸ le_top
  obtain ⟨b,hb,w,hw⟩ := coherent_capture_small_name_array hν hJ L height a hOrd
  let S := range w
  have hS : #S < ν := mk_range_le.trans_lt hJ
  let graph := firstGraphEnsureVertices hν S hS p.earlier.2
  obtain ⟨r,hr,hrP,hrA⟩ := SignedStage.prefix_complete p (b,graph)
    ⟨hb.trans ha,firstGraphEnsureVertices_le hν S hS p.earlier.2⟩
  obtain ⟨q,hq,hQ,hMark,hA⟩ := firstLiteral_mark_all_vertices hν r
  have hPos (x z : V) : ExactAtom.image x z ∈ q.atoms ↔ ExactAtom.image x z ∈ p.atoms := by
    rw [hA x z,hrA]
  refine ⟨q,hq.trans hr,?_,hMark,hPos⟩
  intro x z hz
  let t : T := ⟨(x,z),(hPos x z).1 hz⟩
  refine ⟨k t,?_,?_⟩
  · have hx := firstLiteral_atom_source_lt p t.property
    rw [hQ,hrP,printedWindowKey]
    refine le_inf ?_ (((condition_mono hb).trans (hk t)).trans (beq_symm _ _).le)
    rw [check_ordLabel_mem_exact,ite_eq_left hx]
    exact le_top
  · intro l
    let j : J := ⟨t,l⟩
    refine ⟨w j,?_,?_⟩
    · rw [hQ,hrP]
      exact Or.inr ⟨j,rfl⟩
    · rw [hQ,hrP]
      exact hw j

end LockedRows

#print axioms LockedRows.firstLiteral_same_block_pad_dense

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "K" => DeltaCount.Stage ν
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1300000 in
/-- Actual marked-cut version of §1.16 Point (ii): an earlier
competitor is in the same source block and its retained old outside
mark rules it out. -/
theorem firstLiteral_repaired_pad_blocks_earlier_competitor (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    {M : V → ActualStation H}
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    {R : Name (PosetRO (Q × G))} (p s : LiteralSignedStage ID M R)
    (hPrep : s.earlier.1 ≤ p.earlier.1)
    (hPad : FirstLiteralSameBlockPad hν p) (hMark : firstLiteralMarked p)
    (x w z : V) (hp : ExactAtom.image x z ∈ p.atoms)
    (hs : ExactAtom.image x w ∈ s.atoms) (hwz : w < z)
    (hTransfer : ExactAtom.outside w ∈ p.atoms → ExactAtom.outside w ∈ s.atoms) : False := by
  classical
  obtain ⟨k,hk,hPast⟩ := hPad x z hp
  have h := firstLiteral_positive_earlier_prep s hs
  rw [← printedWindowKey_all hν.aleph0_le M x (check (L w))] at h
  obtain ⟨b,hb,l,hl⟩ := condition_choose h
  have hbOld : b ≤ p.earlier.1 := hb.trans hPrep
  have hlt := printedCheckedTargets_earlier_slot hν.aleph0_le M hM x b hl
    ((condition_mono hbOld).trans hk) hwz
  obtain ⟨t,ht,hSlot⟩ := hPast ⟨l,hlt⟩
  have hCompare : condition b ≤ beq (check (L w) : N) (check (L t)) :=
    (le_inf (hl.trans inf_le_right) ((condition_mono hbOld).trans hSlot)).trans (beq_trans _ _ _)
  have heq : w = t := by
    by_contra hn
    rw [check_beq,ite_eq_right (fun e => hn (ordLabel_inj _ _ _ e))] at hCompare
    exact roSet_bot b ((condition_le_iff _ _).1 hCompare)
  rw [← heq] at ht
  let f : Set (V × V) := {a | ExactAtom.image a.1 a.2 ∈ p.atoms}
  let ban : Set V := {y | ExactAtom.outside y ∈ p.atoms}
  have hFunction : ∀ x u v, (x,u) ∈ f → (x,v) ∈ f → u = v := by
    intro a u v hu hv
    exact ((stageTwoTest_maps ID R p.earlier a a u v).1 (p.together _ hu _ hv)).1.1 rfl
  have hLegal : ∀ x u, (x,u) ∈ f → condition b ≤ printedAllowedValue M x (check (L u)) :=
    fun _ _ h => (condition_mono hbOld).trans (firstLiteral_positive_earlier_prep p h)
  have hCandidate : condition b ≤ printedAllowedValue M x (check (L w)) := by
    rw [← printedWindowKey_all hν.aleph0_le M x (check (L w))]
    exact hl.trans (le_iSup (fun l => printedWindowKey hν.aleph0_le M x (check (L w)) l) l)
  have hOutside := printedMarkedEarlierCandidate_negative hν.aleph0_le M hM f ban b x w z
    hFunction hLegal hp hwz hCandidate ((hMark w ht).elim Or.inr Or.inl)
  have hx := s.together (ExactAtom.image x w) hs (ExactAtom.outside w) (hTransfer hOutside)
  rw [stageTwoTest,ite_eq_left rfl] at hx
  exact roSet_bot s.earlier ((condition_le_iff _ _).1 hx)

end LockedRows

#print axioms LockedRows.firstLiteral_repaired_pad_blocks_earlier_competitor

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1300000 in
/-- The real raw union after a refinement on the strict old cut.
All below-height tags are transported; the only case not supplied
by this transport is an earlier competing target against a higher
old image, discharged by the repaired same-block guard. -/
theorem firstLiteral_padded_cut_union_noConflict (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    {M : V → ActualStation H}
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    {R : Name (PosetRO (Q × G))} (d : V) (p s : LiteralSignedStage ID M R)
    (hPrep : s.earlier.1 ≤ p.earlier.1)
    (hPad : FirstLiteralSameBlockPad hν p) (hMark : firstLiteralMarked p)
    (hPure : FirstLiteralPhysicallyBelow s d)
    (hCarry : ∀ a ∈ p.atoms, a.targetVertex < d → a ∈ s.atoms) :
    FirstLiteralUnionNoConflict (p.atoms ∪ s.atoms) := by
  classical
  have one (p : LiteralSignedStage ID M R) (x y z w : V)
      (hx : ExactAtom.image x z ∈ p.atoms) (hy : ExactAtom.image y w ∈ p.atoms) :
      x = y ↔ z = w :=
    ((stageTwoTest_maps ID R p.earlier x y z w).1 (p.together _ hx _ hy)).1
  have cross (x y z w : V) (hx : ExactAtom.image x z ∈ p.atoms)
      (hy : ExactAtom.image y w ∈ s.atoms) : x = y ↔ z = w := by
    have hw : w < d := hPure.2 _ hy
    constructor
    · intro hxy
      subst y
      by_cases hd : z < d
      · exact (one s x x z w (hCarry _ hx hd) hy).1 rfl
      · exact (firstLiteral_repaired_pad_blocks_earlier_competitor hν hM p s hPrep hPad hMark
          x w z hx hy (hw.trans_le (le_of_not_gt hd)) (fun h => hCarry _ h hw)).elim
    · intro hzw
      subst w
      exact (one s x y z z (hCarry _ hx hw) hy).2 rfl
  have exclusions (p : LiteralSignedStage ID M R) (x z : V)
      (hx : ExactAtom.image x z ∈ p.atoms) (hy : ExactAtom.outside z ∈ p.atoms) : False := by
    have hn := p.together _ hx _ hy
    rw [stageTwoTest,ite_eq_left rfl] at hn
    exact roSet_bot p.earlier ((condition_le_iff _ _).1 hn)
  refine ⟨?_,?_⟩
  · rintro x y z w (hx|hx) (hy|hy)
    · exact one p x y z w hx hy
    · exact cross x y z w hx hy
    · exact ⟨fun e => ((cross y x w z hy hx).1 e.symm).symm,
        fun e => ((cross y x w z hy hx).2 e.symm).symm⟩
    · exact one s x y z w hx hy
  · rintro x z (hx|hx) (hz|hz)
    · exact exclusions p x z hx hz
    · exact exclusions s x z (hCarry (ExactAtom.image x z) hx (hPure.2 (ExactAtom.outside z) hz)) hz
    · exact exclusions s x z hx (hCarry (ExactAtom.outside z) hz (hPure.2 (ExactAtom.image x z) hx))
    · exact exclusions s x z hx hz

end LockedRows

#print axioms LockedRows.firstLiteral_padded_cut_union_noConflict

namespace ShelahActual
open Set Cardinal Order
variable {V : Type u} [LinearOrder V] {ν : Cardinal.{u}}

theorem firstGraphRestrict_twice (g : FirstGraph V ν) (d e : V) :
    firstGraphRestrict (firstGraphRestrict g d) e = firstGraphRestrict g (min d e) := by
  apply firstGraph_ext_edge
  funext x y
  apply propext
  change (x < e ∧ y < e ∧ x < d ∧ y < d ∧ g.edge x y) ↔
    (x < min d e ∧ y < min d e ∧ g.edge x y)
  rw [lt_min_iff,lt_min_iff]
  exact ⟨fun h => ⟨⟨h.2.2.1,h.1⟩,⟨h.2.2.2.1,h.2.1⟩,h.2.2.2.2⟩,
    fun h => ⟨h.1.2,h.2.1.2,h.1.1,h.2.1.1,h.2.2⟩⟩

end ShelahActual

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1650000 in
/-- A strict later-station cut can be made independently
source-complete by strengthening only the preparation. The full
graph and every signed atom of the cut are preserved. -/
theorem firstLiteral_recover_source_complete_on_later_cut (hν : ν.IsRegular)
    {H H' : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G))) (J : ActualStation H')
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (d : V) (p s : LiteralSignedStage ID M R)
    (hD : FirstLiteralSourceComplete M R p)
    (hd : condition p.earlier.1 ≤ beq J.top (check (L d)))
    (hE : s.earlier = (p.earlier.1,firstGraphRestrict p.earlier.2 d))
    (hA : s.atoms = FirstLiteralStrictAtoms M p.earlier.1 p.atoms d)
    (hPure : FirstLiteralPhysicallyBelow s d) :
    ∃ q ≤ s, FirstLiteralRaw.ofSigned q = FirstLiteralRaw.ofSigned s ∧ FirstLiteralSourceComplete M R q := by
  classical
  let f (j : s.atoms × s.atoms) := max (atomSourceOrTarget j.1.val) (atomSourceOrTarget j.2.val)
  have hF : #(s.atoms × s.atoms) < ν := by
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le s.small s.small
  have hBelow (a : s.atoms) : atomSourceOrTarget a.val < d := by
    obtain ⟨a,ha⟩ := a
    cases a with
    | outside t =>
      exact hPure.2 _ ha
    | image x t =>
      exact (firstLiteral_atom_source_lt s ha).trans (hPure.2 _ ha)
  obtain ⟨b,hb,i,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν M hM f hF s.earlier.1
  have hBd (j : s.atoms × s.atoms) : δ j < d := by
    by_contra hn
    have hOld : condition s.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) (f j) d := by
      rw [hE]
      exact oldStrictCut_contains_all_below_later_height hν M hM J hCaptured p.earlier.1 (f j) d
        (max_lt (hBelow j.1) (hBelow j.2)) hd
    have h := hRead j d
    rw [ite_eq_right hn] at h
    exact roSet_bot b ((condition_le_iff _ _).1 ((le_inf (le_rfl : condition b ≤ condition b)
      ((condition_mono hb).trans hOld)).trans h.le))
  obtain ⟨q,hq,hQ,hRaw⟩ := firstLiteral_lift_prep_keep_raw s b hb
  refine ⟨q,hq,hRaw,?_⟩
  have hQA : q.atoms = s.atoms := congrArg FirstLiteralRaw.atoms hRaw
  have hG₀ : q.earlier.2 = s.earlier.2 := congrArg FirstLiteralRaw.host hRaw
  have hG : q.earlier.2 = firstGraphRestrict p.earlier.2 d := hG₀.trans (by rw [hE])
  intro x y z w hx hy e d' a ha hd' hx' hy'
  have hxa : ExactAtom.image x z ∈ s.atoms := by simpa only [hQA] using hx
  have hya : ExactAtom.image y w ∈ s.atoms := by simpa only [hQA] using hy
  have hxb : ExactAtom.image x z ∈ p.atoms := by
    rw [hA] at hxa
    exact hxa.1
  have hyb : ExactAtom.image y w ∈ p.atoms := by
    rw [hA] at hya
    exact hya.1
  have ha' : a ≤ b := by simpa only [hQ] using ha
  have hap : a ≤ p.earlier.1 := by
    have h := ha'.trans hb
    rw [hE] at h
    exact h
  change (a,firstGraphRestrict q.earlier.2 d') ∈ roSet (firstLiteralGuestBit R x y) ∨
    (a,firstGraphRestrict q.earlier.2 d') ∈ roSet (firstLiteralGuestBit R x y)ᶜ
  rw [hG,firstGraphRestrict_twice]
  rcases le_total d' d with h | h
  · rw [min_eq_right h]
    exact hD x y z w hxb hyb e d' a hap hd' hx' hy'
  · rw [min_eq_left h]
    let j : s.atoms × s.atoms := (⟨ExactAtom.image x z,hxa⟩,⟨ExactAtom.image y w,hya⟩)
    have hTest := hD x y z w hxb hyb (i j) (δ j) a hap ((condition_mono ha').trans (hδ j).2)
      ((le_max_left _ _).trans_lt (hδ j).1) ((le_max_right _ _).trans_lt (hδ j).1)
    have hle : (a,firstGraphRestrict p.earlier.2 d) ≤ (a,firstGraphRestrict p.earlier.2 (δ j)) :=
      ⟨le_rfl,firstGraphRestrict_nested p.earlier.2 (hBd j).le⟩
    exact hTest.imp (fun h => ((firstLiteralGuestBit R x y) : LowerSet (Q × G)).lower hle h)
      (fun h => (((firstLiteralGuestBit R x y)ᶜ : PosetRO (Q × G)) : LowerSet (Q × G)).lower hle h)

end LockedRows

#print axioms LockedRows.firstLiteral_recover_source_complete_on_later_cut

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1100000 in
theorem firstLiteral_cut_source_marked_dense (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G)))
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (p : LiteralSignedStage ID M R) :
    ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q ∧
      ∀ d : V, ∃ r : LiteralSignedStage ID M R,
        r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
        r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d := by
  classical
  obtain ⟨b,hb,hD,hMark⟩ := hDense p
  let target (a : b.atoms) := a.val.targetVertex
  let S := range target
  have hS : #S < ν := mk_range_le.trans_lt b.small
  obtain ⟨a,ha,e,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν M hM target b.small b.earlier.1
  let g := firstGraphEnsureVertices hν S hS b.earlier.2
  obtain ⟨q,hq,hCode,hAtoms⟩ := SignedStage.prefix_complete b (a,g)
    ⟨ha,firstGraphEnsureVertices_le hν S hS b.earlier.2⟩
  have hD' : FirstLiteralSourceComplete M R q :=
    firstLiteral_source_complete_of_same_positive_refinement hq
      (fun x z h => by simpa only [hAtoms] using h) hD
  let f (t : q.atoms) : b.atoms := ⟨t.val,by simpa only [← hAtoms] using t.property⟩
  let eqn (t : q.atoms) := e (f t)
  let depth (t : q.atoms) := δ (f t)
  have hSlot (t : q.atoms) : t.val.targetVertex < depth t ∧
      condition q.earlier.1 ≤ printedHeightTest M (eqn t) (depth t) := by
    rw [hCode]
    exact hδ (f t)
  have hHost : ∀ t ∈ q.atoms, t.targetVertex ∈ q.earlier.2.vertices := by
    intro t ht
    rw [hCode]
    exact Or.inr ⟨f ⟨t,ht⟩,rfl⟩
  have hMark' : firstLiteralMarked q := by
    intro z hz
    rw [hCode] at hz
    change z ∈ b.earlier.2.vertices ∪ S at hz
    rw [hAtoms]
    rcases hz with hz | ⟨u,hu⟩
    · exact hMark z hz
    · obtain ⟨u,hm⟩ := u
      change u.targetVertex = z at hu
      cases u with
      | outside t =>
        change t = z at hu
        exact Or.inr (hu ▸ hm)
      | image x t =>
        change t = z at hu
        exact Or.inl ⟨x,hu ▸ hm⟩
  refine ⟨q,hq.trans hb,hD',hMark',?_⟩
  intro d
  obtain ⟨r,hr,hA⟩ := firstLiteral_all_cuts_legal q eqn depth hSlot hHost
    (fun x y z w hx hy i d hi hx' hy' => hD' x y z w hx hy i d q.earlier.1 le_rfl hi hx' hy') d
  refine ⟨r,hr,hA.trans ?_⟩
  ext t
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨h,?_⟩
    rw [hCode]
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_left hd] at ht
    exact inf_eq_left.1 ht
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    rw [hCode] at hs
    by_contra hd
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_right hd] at ht
    exact roSet_bot a ((condition_le_iff _ _).1 ((le_inf le_rfl hs).trans ht.le))

end LockedRows

#print axioms LockedRows.firstLiteral_cut_source_marked_dense

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1650000 in
/-- Pure interpolation through a physically bounded first-signed
prefix, using the repaired same-block condition to keep every
original signed move. Both conclusions are actual order statements. -/
theorem firstLiteral_lift_pure_from_later_cut (hν : ν.IsRegular)
    {H H' : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G))) (J : ActualStation H')
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (d : V) (p t : LiteralSignedStage ID M R)
    (hp : FirstLiteralSourceComplete M R p) (hpMark : firstLiteralMarked p)
    (hpPad : FirstLiteralSameBlockPad hν p)
    (ht : FirstLiteralPhysicallyBelow t d) (htP : t.earlier.1 ≤ p.earlier.1)
    (htG : t.earlier.2 ≤ firstGraphRestrict p.earlier.2 d)
    (htA : ∀ a ∈ p.atoms, a.targetVertex < d → a ∈ t.atoms)
    (hd : condition p.earlier.1 ≤ beq J.top (check (L d))) :
    ∃ w : LiteralSignedStage ID M R, w ≤ p ∧ w ≤ t := by
  classical
  obtain ⟨b,hb,hSource,hMark,hAll⟩ := firstLiteral_cut_source_marked_dense hν M hM R hDense t
  obtain ⟨s,hs,hA⟩ := hAll d
  have hd' := (condition_mono (hb.1.1.trans htP)).trans hd
  have below (x : V) (hx : x < d) :
      condition b.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) x d :=
    oldStrictCut_contains_all_below_later_height hν M hM J hCaptured b.earlier.1 x d hx hd'
  have hst : s ≤ t := by
    refine ⟨?_,?_⟩
    · rw [hs]
      have h := firstGraphRestrict_mono d hb.1.2
      rw [firstGraphRestrict_of_pure t.earlier.2 d ht.1] at h
      exact ⟨hb.1.1,h⟩
    · intro a ha
      rw [hA]
      exact ⟨hb.2 ha,below a.targetVertex (ht.2 a ha)⟩
  have hsPure : FirstLiteralPhysicallyBelow s d := by
    constructor
    · rw [hs]
      exact firstGraphRestrict_pure _ _
    · rw [hA]
      intro a ha
      by_contra hn
      have hZero : strictNamedStationCut (printedHeightTest M) a.targetVertex d = ⊥ := by
        unfold strictNamedStationCut
        apply bot_unique
        apply iSup_le
        intro z
        exact (hn (z.property.1.trans z.property.2)).elim
      exact roSet_bot b.earlier.1 ((condition_le_iff _ _).1 (ha.2.trans hZero.le))
  have hsm : firstLiteralMarked s := by
    intro z hz
    rw [hs] at hz
    rw [hA]
    rcases hMark z hz.1 with ⟨x,hx⟩ | hx
    · exact Or.inl ⟨x,hx,below z hz.2⟩
    · exact Or.inr ⟨hx,below z hz.2⟩
  obtain ⟨q,hqs,hRaw,hD⟩ :=
    firstLiteral_recover_source_complete_on_later_cut hν M hM R J hCaptured d b s hSource hd' hs hA hsPure
  have hqA : q.atoms = s.atoms := congrArg FirstLiteralRaw.atoms hRaw
  have hqG : q.earlier.2 = s.earlier.2 := congrArg FirstLiteralRaw.host hRaw
  have hqt := hqs.trans hst
  have hqP := hqt.1.1.trans htP
  have hqPure : FirstLiteralPhysicallyBelow q d := (by
    unfold FirstLiteralPhysicallyBelow
    rw [hqA,hqG]
    exact hsPure)
  have hqM : firstLiteralMarked q := (by
    unfold firstLiteralMarked
    rw [hqA,hqG]
    exact hsm)
  have hCarry : ∀ a ∈ p.atoms, a.targetVertex < d → a ∈ q.atoms :=
    fun a ha h => hqt.2 (htA a ha h)
  have hA' := firstLiteral_padded_cut_union_noConflict hν hM d p q hqP hpPad hpMark hqPure hCarry
  have hCommon : ∀ x ∈ p.earlier.2.vertices ∩ q.earlier.2.vertices,
      ∀ y ∈ p.earlier.2.vertices ∩ q.earlier.2.vertices, p.earlier.2.edge x y ↔ q.earlier.2.edge x y := by
    intro x hx y hy
    have hx' := hqPure.1 x hx.2
    have hy' := hqPure.1 y hy.2
    have e := graph_edge_iff (hqt.1.2.trans htG) (show x ∈ (firstGraphRestrict p.earlier.2 d).vertices from
      ⟨hx.1,hx'⟩) (show y ∈ (firstGraphRestrict p.earlier.2 d).vertices from ⟨hy.1,hy'⟩)
    exact ⟨fun g => e.2 ⟨hx',hy',g⟩,fun g => (e.1 g).2.2⟩
  obtain ⟨w,hwP,hwQ,_,_⟩ := firstLiteral_common_of_marked_raw_pair hν p q hp hD hpMark hqM hA'
    hCommon hSym hRef hDecision q.earlier.1 hqP le_rfl
  exact ⟨w,hwP,hwQ.trans hqt⟩

end LockedRows

#print axioms LockedRows.firstLiteral_lift_pure_from_later_cut

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual SparseSpectrum
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

abbrev FirstLiteralPureOrder {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (d : V) :=
  {p : LiteralSignedStage ID M R // FirstLiteralPhysicallyBelow p d}

set_option maxHeartbeats 1050000 in
theorem firstLiteralPureOrder_closed (hν : ν.IsRegular) {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (d : V) :
    ClosedBelow ν (FirstLiteralPureOrder M R d) := by
  intro o ho p hp
  have ho' : #(o.ToType) < ν := (mk_toType o).trans_lt ho
  obtain ⟨a,ha⟩ := coherent_rows_closed_short hν o ho (fun i => (p i).val.earlier.1)
    (fun i j hij => (hp hij).1.1)
  let f (i : o.ToType) := (p i).val.earlier.2
  let g := graphUnion hν ho' f
  have hg (i : o.ToType) : g ≤ f i :=
    graphUnion_stronger hν ho' f (fun j k => ⟨max j k,(hp (le_max_left j k)).1.2,
      (hp (le_max_right j k)).1.2⟩) i
  let A : Set (ExactAtom V) := ⋃ i : o.ToType, (p i).val.atoms
  have hA : #A < ν := (card_iUnion_lt_iff_forall_of_isRegular hν ho').2 (fun i => (p i).val.small)
  have hEarlier (i : o.ToType) : (a,g) ≤ (p i).val.earlier := ⟨ha i,hg i⟩
  have hOne : ∀ x ∈ A, condition (a,g) ≤ stageOneTest ID M x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact (condition_mono (hEarlier i)).trans ((p i).val.allowed _ hi)
  have hTwo : ∀ x ∈ A, ∀ y ∈ A, condition (a,g) ≤ stageTwoTest ID R x y := by
    intro x hx y hy
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    obtain ⟨j,hj⟩ := mem_iUnion.1 hy
    exact (condition_mono (hEarlier (max i j))).trans ((p (max i j)).val.together _
      ((hp (le_max_left i j)).2 hi) _ ((hp (le_max_right i j)).2 hj))
  let s : LiteralSignedStage ID M R := ⟨(a,g),A,hA,hOne,hTwo⟩
  have hPure : FirstLiteralPhysicallyBelow s d := by
    constructor
    · intro v hv
      obtain ⟨i,hi⟩ := mem_iUnion.1 hv
      exact (p i).property.1 v hi
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      exact (p i).property.2 x hi
  exact ⟨⟨s,hPure⟩,fun i => ⟨hEarlier i,fun _ hx => mem_iUnion.2 ⟨i,hx⟩⟩⟩

end LockedRows

#print axioms LockedRows.firstLiteralPureOrder_closed

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual SparseSpectrum
variable {Rows T : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1200000 in
theorem firstLiteral_pure_short_family (hν : ν.IsRegular) {H : N} (M : V → ActualStation H)
    (R : Name (PosetRO (Q × G))) (d : V)
    (K : T → Type u) (W : (i : T) → K i → PosetRO (LiteralSignedStage ID M R))
    (p : LiteralSignedStage ID M R) (hp : FirstLiteralPhysicallyBelow p d) (hT : #T < ν)
    (hOne : ∀ i s, s ≤ p → FirstLiteralPhysicallyBelow s d →
      ∃ t ≤ s, FirstLiteralPhysicallyBelow t d ∧ ∃ j, condition t ≤ W i j) :
    ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧ ∀ i, ∃ j, condition q ≤ W i j := by
  let p₀ : FirstLiteralPureOrder M R d := ⟨p,hp⟩
  let U := Iic p₀
  let D (i : T) (u : U) : Prop := ∃ j, condition u.val.val ≤ W i j
  have hClosed := ShelahDensity.below_closed (firstLiteralPureOrder_closed hν M R d) p₀
  have hDense (i : T) (u : U) : ∃ v ≤ u, D i v := by
    obtain ⟨t,ht,hPhy,j,hj⟩ := hOne i u.val.val u.property u.val.property
    have h' : (⟨t,hPhy⟩ : FirstLiteralPureOrder M R d) ≤ u.val := ht
    exact ⟨⟨⟨t,hPhy⟩,h'.trans u.property⟩,h',j,hj⟩
  have hOpen (i : T) (u v : U) (h : v ≤ u) : D i u → D i v := by
    rintro ⟨j,hj⟩
    exact ⟨j,(condition_mono (show v.val.val ≤ u.val.val from h)).trans hj⟩
  obtain ⟨q,_,h⟩ := meet_small_dense hClosed hT D hDense hOpen ⟨p₀,Set.mem_Iic.2 le_rfl⟩
  exact ⟨q.val.val,q.property,q.val.property,h⟩

end LockedRows

#print axioms LockedRows.firstLiteral_pure_short_family

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
/-- One later station history for an arbitrary real two-key family
of first-signed prefix partitions, with simultaneous actual pure
decisions for each small bank whose source keys lie in the cut. -/
theorem firstLiteral_pure_source_family_at_later_stations (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (base : V) {H : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G))) (hDense : FirstLiteralCutDense M R)
    (hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) (fun c => c.valid M R))
    (code : FirstLiteralRaw ν ↪ V) (hCode : ∀ c v, v ∈ c.support → v < code c)
    (later : Rows) (A : V × V → Type u)
    (W : (t : V × V) → A t → PosetRO (LiteralSignedStage ID M R)) (hW : ∀ t, (⨆ i, W t i) = ⊤) :
    ∃ H' : N, ∃ J : V → ActualStation H', NamedTransitive H' ∧
      (∃ (C : Type u) (params : C → N), ∀ i : V,
        ActualStationExtension H' params later i (fun j => J j.val) (J i)) ∧
      (∀ e x, ordinalTrace L (J e).hull x ≤ mem (oldNextStationHeight hν M x) (J e).hull) ∧
      ∀ (e d : V) (p : LiteralSignedStage ID M R),
        condition p.earlier.1 ≤ printedHeightTest J e d → FirstLiteralPhysicallyBelow p d →
        ∀ (T : Set (V × V)), #T < ν → (∀ t ∈ T, t.1 < d ∧ t.2 < d) →
          ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧
            ∀ t ∈ T, ∃ j, condition q ≤ W t j := by
  let F (x y : V) := firstLiteralPartitionBank (W (x,y)) code
  let T₀ (x : V) := namedFamilyValues (F x)
  let T₁ (x : V) := namedFamilyGraph L (F x)
  let Five := ULift.{u} (Fin 5)
  let extras (i : Five) : N := match i.down.val with
    | 0 => check (ordPreset (succ ν).ord)
    | 1 => namedFamilyValues T₀
    | 2 => namedFamilyGraph L T₀
    | 3 => namedFamilyValues T₁
    | _ => namedFamilyGraph L T₁
  have hFive : #Five ≤ ν := by
    change #(ULift.{u} (Fin 5)) ≤ ν
    rw [mk_uLift,mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans hν.aleph0_le
  obtain ⟨H',J,hH',hJ,hEx,hOld⟩ :=
    actual_later_stations_capture_old_crossing_lookup hν hGCH M later base extras hFive
  have hX (e x y : V) : ordinalTrace L (J e).hull x ⊓ ordinalTrace L (J e).hull y ≤ mem (F x y) (J e).hull := by
    let c := ordinalTrace L (J e).hull x ⊓ ordinalTrace L (J e).hull y
    have hA : c ≤ mem (T₀ x) (J e).hull :=
      station_lookup_namedFamily (J e).elementary hH' L T₀ (ordLabel_inj _) x c inf_le_left
        (le_top.trans (hEx e (ULift.up 1)).ge) (le_top.trans (hEx e (ULift.up 2)).ge)
    have hB : c ≤ mem (T₁ x) (J e).hull :=
      station_lookup_namedFamily (J e).elementary hH' L T₁ (ordLabel_inj _) x c inf_le_left
        (le_top.trans (hEx e (ULift.up 3)).ge) (le_top.trans (hEx e (ULift.up 4)).ge)
    exact station_lookup_namedFamily (J e).elementary hH' L (F x) (ordLabel_inj _) y c inf_le_right hA hB
  refine ⟨H',J,hH',hJ,hOld,?_⟩
  intro e d p hp hPhys T hT hSrc
  have hSingle (t : T) (s : LiteralSignedStage ID M R) (hs : s ≤ p) (hS : FirstLiteralPhysicallyBelow s d) :
      ∃ q ≤ s, FirstLiteralPhysicallyBelow q d ∧ ∃ j, condition q ≤ W t.val j := by
    have hd : condition s.earlier.1 ≤ beq (J e).top (check (L d)) := (condition_mono hs.1.1).trans hp
    have ht (x : V) (hx : x < d) : condition s.earlier.1 ≤ ordinalTrace L (J e).hull x := by
      have h := name_mem_context hd (check (L x))
      rw [check_ordLabel_mem_exact,ite_eq_left hx,inf_top_eq] at h
      exact (inf_eq_left.1 h).trans ((J e).trace x).le
    have hBank := (le_inf (ht t.val.1 (hSrc t.val t.property).1)
      (ht t.val.2 (hSrc t.val t.property).2)).trans (hX e t.val.1 t.val.2)
    exact firstLiteral_pure_named_partition_at_later_station hν hGCH base hH' (J e) d
      M hM (hOld e) R hDense hCC code hCode (W t.val) (hW t.val) s hS hd
      (le_top.trans (hEx e (ULift.up 0)).ge) hBank
  
  obtain ⟨q,hq,hqPhy,hqW⟩ := firstLiteral_pure_short_family hν M R d (fun t : T => A t.val)
    (fun t => W t.val) p hPhys hT hSingle
  exact ⟨q,hq,hqPhy,fun t ht => hqW ⟨t,ht⟩⟩

end LockedRows

#print axioms LockedRows.firstLiteral_pure_source_family_at_later_stations

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name EastonBV.SetFormula ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1100000 in
theorem firstLiteral_cuts_of_marked_padded_ready (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G)))
    (b : LiteralSignedStage ID M R) (hD : FirstLiteralSourceComplete M R b)
    (hMark : firstLiteralMarked b) (hPad : FirstLiteralSameBlockPad hν b) :
    ∃ q ≤ b, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q ∧ FirstLiteralSameBlockPad hν q ∧
      (∀ a ∈ q.atoms, ∀ d : V,
        condition q.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) a.targetVertex d ∨
        condition q.earlier.1 ≤ (strictNamedStationCut (printedHeightTest M) a.targetVertex d)ᶜ) ∧
      ∀ d : V, ∃ r : LiteralSignedStage ID M R,
        r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
        r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d := by
  classical
  let target (a : b.atoms) := a.val.targetVertex
  let S := range target
  have hS : #S < ν := mk_range_le.trans_lt b.small
  obtain ⟨a,ha,e,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν M hM target b.small b.earlier.1
  let g := firstGraphEnsureVertices hν S hS b.earlier.2
  obtain ⟨q,hq,hCode,hAtoms⟩ := SignedStage.prefix_complete b (a,g)
    ⟨ha,firstGraphEnsureVertices_le hν S hS b.earlier.2⟩
  have hD' : FirstLiteralSourceComplete M R q :=
    firstLiteral_source_complete_of_same_positive_refinement hq
      (fun x z h => by simpa only [hAtoms] using h) hD
  let f (t : q.atoms) : b.atoms := ⟨t.val,by simpa only [← hAtoms] using t.property⟩
  let eqn (t : q.atoms) := e (f t)
  let depth (t : q.atoms) := δ (f t)
  have hSlot (t : q.atoms) : t.val.targetVertex < depth t ∧
      condition q.earlier.1 ≤ printedHeightTest M (eqn t) (depth t) := by
    rw [hCode]
    exact hδ (f t)
  have hHost : ∀ t ∈ q.atoms, t.targetVertex ∈ q.earlier.2.vertices := by
    intro t ht
    rw [hCode]
    exact Or.inr ⟨f ⟨t,ht⟩,rfl⟩
  have hMark' : firstLiteralMarked q := by
    intro z hz
    rw [hCode] at hz
    change z ∈ b.earlier.2.vertices ∪ S at hz
    rw [hAtoms]
    rcases hz with hz | ⟨u,hu⟩
    · exact hMark z hz
    · obtain ⟨u,hm⟩ := u
      change u.targetVertex = z at hu
      cases u with
      | outside t =>
        change t = z at hu
        exact Or.inr (hu ▸ hm)
      | image x t =>
        change t = z at hu
        exact Or.inl ⟨x,hu ▸ hm⟩
  have hPad' : FirstLiteralSameBlockPad hν q := by
    intro x z hx
    have hxb : ExactAtom.image x z ∈ b.atoms := by simpa only [hAtoms] using hx
    obtain ⟨k,hK,hSlots⟩ := hPad x z hxb
    refine ⟨k,(condition_mono hq.1.1).trans hK,?_⟩
    intro l
    obtain ⟨w,hw,hW⟩ := hSlots l
    exact ⟨w,hq.1.2.1 hw,(condition_mono hq.1.1).trans hW⟩
  have hStable (t : ExactAtom V) (ht : t ∈ q.atoms) (d : V) :
      condition q.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) t.targetVertex d ∨
      condition q.earlier.1 ≤ (strictNamedStationCut (printedHeightTest M) t.targetVertex d)ᶜ := by
    rw [hCode]
    have h := hRead (f ⟨t,ht⟩) d
    by_cases hd : depth ⟨t,ht⟩ < d
    · rw [ite_eq_left hd] at h
      exact Or.inl (inf_eq_left.1 h)
    · rw [ite_eq_right hd] at h
      exact Or.inr (le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 h.le))
  refine ⟨q,hq,hD',hMark',hPad',hStable,?_⟩
  intro d
  obtain ⟨r,hr,hA⟩ := firstLiteral_all_cuts_legal q eqn depth hSlot hHost
    (fun x y z w hx hy i d hi hx' hy' => hD' x y z w hx hy i d q.earlier.1 le_rfl hi hx' hy') d
  refine ⟨r,hr,hA.trans ?_⟩
  ext t
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨h,?_⟩
    rw [hCode]
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_left hd] at ht
    exact inf_eq_left.1 ht
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    rw [hCode] at hs
    by_contra hd
    have ht := hRead (f ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest M) t.targetVertex d =
      (if depth ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_right hd] at ht
    exact roSet_bot a ((condition_le_iff _ _).1 ((le_inf le_rfl hs).trans ht.le))

set_option maxHeartbeats 950000 in
theorem firstLiteral_prepared_full_dense (hν : ν.IsRegular)
    {H : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G)))
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q)
    (p : LiteralSignedStage ID M R) :
    ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q ∧ FirstLiteralSameBlockPad hν q ∧
      (∀ a ∈ q.atoms, ∀ d : V,
        condition q.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) a.targetVertex d ∨
        condition q.earlier.1 ≤ (strictNamedStationCut (printedHeightTest M) a.targetVertex d)ᶜ) ∧
      ∀ d : V, ∃ r : LiteralSignedStage ID M R,
        r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
        r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d := by
  obtain ⟨b,hb,hB⟩ := hDense p
  obtain ⟨c,hc,hPad,hMark,hF⟩ := firstLiteral_same_block_pad_dense hν b
  have hC := firstLiteral_source_complete_of_same_positive_refinement hc (fun x z h => (hF x z).1 h) hB
  obtain ⟨d,hd,hD,hDM,hDP,hStable,hCuts⟩ := firstLiteral_cuts_of_marked_padded_ready hν M hM R c hC hMark hPad
  exact ⟨d,hd.trans (hc.trans hb),hD,hDM,hDP,hStable,hCuts⟩

end LockedRows

#print axioms LockedRows.firstLiteral_prepared_full_dense

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralStableCuts {H : N} (M : V → ActualStation H) {R : Name (PosetRO (Q × G))}
    (q : LiteralSignedStage ID M R) : Prop :=
  ∀ a ∈ q.atoms, ∀ d : V,
    condition q.earlier.1 ≤ strictNamedStationCut (printedHeightTest M) a.targetVertex d ∨
      condition q.earlier.1 ≤ (strictNamedStationCut (printedHeightTest M) a.targetVertex d)ᶜ

set_option maxHeartbeats 1050000 in
theorem firstLiteral_cut_under_further_preparation {H : N} (M : V → ActualStation H)
    {R : Name (PosetRO (Q × G))} (q : LiteralSignedStage ID M R)
    (hStable : FirstLiteralStableCuts M q)
    (d : V) (a : Q) (ha : a ≤ q.earlier.1)
    (r : LiteralSignedStage ID M R)
    (hr : r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d))
    (hR : r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d) :
    ∃ s : LiteralSignedStage ID M R,
      s.earlier = (a,firstGraphRestrict q.earlier.2 d) ∧
      s.atoms = FirstLiteralStrictAtoms M a q.atoms d ∧ FirstLiteralPhysicallyBelow s d := by
  have hBefore : (a,firstGraphRestrict q.earlier.2 d) ≤ r.earlier := by
    rw [hr]
    exact ⟨ha,le_rfl⟩
  obtain ⟨s,_,hs,hA⟩ := SignedStage.prefix_complete r (a,firstGraphRestrict q.earlier.2 d) hBefore
  have hSame : FirstLiteralStrictAtoms M q.earlier.1 q.atoms d = FirstLiteralStrictAtoms M a q.atoms d := by
    ext t
    constructor
    · rintro ⟨h,hcut⟩
      exact ⟨h,(condition_mono ha).trans hcut⟩
    · rintro ⟨h,hcut⟩
      rcases hStable t h d with hcut' | hN
      · exact ⟨h,hcut'⟩
      · exact (incompatible_decided_signs a _ hcut ((condition_mono ha).trans hN)).elim
  have hAtoms := hA.trans (hR.trans hSame)
  refine ⟨s,hs,hAtoms,?_⟩
  constructor
  · rw [hs]
    exact firstGraphRestrict_pure _ _
  · rw [hAtoms]
    intro t ht
    by_contra hn
    have hz : strictNamedStationCut (printedHeightTest M) t.targetVertex d = ⊥ := by
      unfold strictNamedStationCut
      apply bot_unique
      apply iSup_le
      intro z
      exact (hn (z.property.1.trans z.property.2)).elim
    exact roSet_bot a ((condition_le_iff _ _).1 (ht.2.trans hz.le))

end LockedRows

#print axioms LockedRows.firstLiteral_cut_under_further_preparation

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 1500000 in
theorem firstLiteral_lift_one_pure_requirement (hν : ν.IsRegular)
    {H H' : N} {I : Type u} {params : I → N} {owner : Rows}
    (M : V → ActualStation H)
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (R : Name (PosetRO (Q × G))) (J : ActualStation H')
    (hCaptured : ∀ x, ordinalTrace L J.hull x ≤ mem (oldNextStationHeight hν M x) J.hull)
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    {K : Type u} (W : K → PosetRO (LiteralSignedStage ID M R))
    (d : V) (p : LiteralSignedStage ID M R) (hd : condition p.earlier.1 ≤ beq J.top (check (L d)))
    (hPure : ∀ r : LiteralSignedStage ID M R, condition r.earlier.1 ≤ beq J.top (check (L d)) →
      FirstLiteralPhysicallyBelow r d → ∃ s ≤ r, FirstLiteralPhysicallyBelow s d ∧ ∃ k, condition s ≤ W k) :
    ∃ q ≤ p, ∃ s : LiteralSignedStage ID M R,
      q ≤ s ∧ FirstLiteralPhysicallyBelow s d ∧ ∃ k, condition s ≤ W k := by
  obtain ⟨q,hq,hD,hMark,hPad,hStable,hCuts⟩ := firstLiteral_prepared_full_dense hν M hM R (fun p => by
    obtain ⟨q,hq,hqD,_⟩ := hDense p
    exact ⟨q,hq,hqD⟩) p
  obtain ⟨r,hr,hA⟩ := hCuts d
  obtain ⟨t,ht,hTA,hPhy⟩ :=
    firstLiteral_cut_under_further_preparation M q hStable d q.earlier.1 le_rfl r hr hA
  have hd' := (condition_mono hq.1.1).trans hd
  have hd'' : condition t.earlier.1 ≤ beq J.top (check (L d)) := by
    rw [ht]
    exact hd'
  obtain ⟨s,hs,hS,k,hk⟩ := hPure t hd'' hPhy
  have hsPrep : s.earlier.1 ≤ q.earlier.1 := by
    have h := hs.1.1
    rw [ht] at h
    exact h
  have hsGraph : s.earlier.2 ≤ firstGraphRestrict q.earlier.2 d := by
    have h := hs.1.2
    rw [ht] at h
    exact h
  have carry : ∀ a ∈ q.atoms, a.targetVertex < d → a ∈ s.atoms := by
    intro a ha hlt
    apply hs.2
    rw [hTA]
    exact ⟨ha,oldStrictCut_contains_all_below_later_height hν M hM J hCaptured q.earlier.1
      a.targetVertex d hlt hd'⟩
  obtain ⟨w,hw,hwS⟩ := firstLiteral_lift_pure_from_later_cut hν M hM R J hCaptured
    hDense hDecision hSym hRef d q s hD hMark hPad hS hsPrep hsGraph carry hd'
  exact ⟨w,hw.trans hq,s,hwS,hS,k,hk⟩

end LockedRows

#print axioms LockedRows.firstLiteral_lift_one_pure_requirement

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 2150000 in
set_option maxHeartbeats 2150000 in
/-- Full small-bank second-station source readout on actual genuine
first-signed prefix cuts. No unrelated new graph or tag is discarded
by numerical approximation of the original cutoff. -/
theorem firstLiteral_all_later_cut_source_partitions (hν : ν.IsRegular)
    {H H' : N} {I I' : Type u} {params : I → N} {params' : I' → N} {owner owner' : Rows}
    (M : V → ActualStation H) (J : V → ActualStation H')
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (hJ : ∀ i, ActualStationExtension H' params' owner' i (fun j => J j.val) (J i))
    (hCaptured : ∀ e x, ordinalTrace L (J e).hull x ≤ mem (oldNextStationHeight hν M x) (J e).hull)
    (R : Name (PosetRO (Q × G)))
    (hDense : ∀ p : LiteralSignedStage ID M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (K : V × V → Type u) (D : (t : V × V) → K t → PosetRO (LiteralSignedStage ID M R))
    (hSingle : ∀ (t : V × V) (e d : V) (p : LiteralSignedStage ID M R),
      condition p.earlier.1 ≤ printedHeightTest J e d → FirstLiteralPhysicallyBelow p d →
      t.1 < d → t.2 < d → ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧ ∃ k, condition q ≤ D t k)
    (T : Set (V × V)) (hT : #T < ν) (p : LiteralSignedStage ID M R) :
    ∃ q ≤ p, (∀ d : V, ∃ r : LiteralSignedStage ID M R,
      r.earlier = (q.earlier.1,firstGraphRestrict q.earlier.2 d) ∧
      r.atoms = FirstLiteralStrictAtoms M q.earlier.1 q.atoms d) ∧
      ∀ (e d : V) (a : Q), a ≤ q.earlier.1 → condition a ≤ printedHeightTest J e d →
        ∃ r : LiteralSignedStage ID M R,
          r.earlier = (a,firstGraphRestrict q.earlier.2 d) ∧
          r.atoms = FirstLiteralStrictAtoms M a q.atoms d ∧
          ∀ t ∈ T, t.1 < d → t.2 < d → ∃ k, condition r ≤ D t k := by
  classical
  let source (t : T) := max t.val.1 t.val.2
  obtain ⟨a,ha,i,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν J hJ source hT p.earlier.1
  obtain ⟨p₀,hp₀,hP,_⟩ := firstLiteral_lift_prep_keep_raw p a ha
  let U := Iic p₀
  let C (t : T) (q : U) : Prop := ∃ s : LiteralSignedStage ID M R,
    q.val ≤ s ∧ FirstLiteralPhysicallyBelow s (δ t) ∧ ∃ k, condition s ≤ D t.val k
  have hOpen (t : T) (u v : U) (h : v ≤ u) : C t u → C t v := by
    rintro ⟨s,hs,hPhys,k,hk⟩
    exact ⟨s,(show v.val ≤ u.val from h).trans hs,hPhys,k,hk⟩
  have hDenseC (t : T) (q : U) : ∃ u ≤ q, C t u := by
    have hQa : q.val.earlier.1 ≤ a := by
      rw [← hP]
      exact q.property.1.1
    have hQaδ : condition q.val.earlier.1 ≤ printedHeightTest J (i t) (δ t) :=
      (condition_mono hQa).trans (hδ t).2
    have hPure (r : LiteralSignedStage ID M R) (hr : condition r.earlier.1 ≤ printedHeightTest J (i t) (δ t))
        (hPhys : FirstLiteralPhysicallyBelow r (δ t)) :
        ∃ s ≤ r, FirstLiteralPhysicallyBelow s (δ t) ∧ ∃ k, condition s ≤ D t.val k :=
      hSingle t.val (i t) (δ t) r hr hPhys ((le_max_left _ _).trans_lt (hδ t).1)
        ((le_max_right _ _).trans_lt (hδ t).1)
    obtain ⟨u,hu,s,hus,hPhys,k,hK⟩ := firstLiteral_lift_one_pure_requirement hν M hM R (J (i t))
      (hCaptured (i t)) hDense hDecision hSym hRef (D t.val) (δ t) q.val hQaδ hPure
    exact ⟨⟨u,hu.trans q.property⟩,hu,s,hus,hPhys,k,hK⟩
  have hClosed := literal_signed_stage_short_closed hν
    (prep_firstGraph_closed hν (coherent_rows_closed_short hν)) ID M R
  obtain ⟨r,_,hAt⟩ := meet_small_dense (ShelahDensity.below_closed hClosed p₀)
    hT C hDenseC hOpen ⟨p₀,Set.mem_Iic.2 le_rfl⟩
  obtain ⟨q,hq,_,_,_,hStable,hCuts⟩ := firstLiteral_prepared_full_dense hν M hM R (fun p => by
    obtain ⟨q,hq,hS,_⟩ := hDense p
    exact ⟨q,hq,hS⟩) r.val
  refine ⟨q,hq.trans (r.property.trans hp₀),hCuts,?_⟩
  intro e d s hs hd
  obtain ⟨b,hb,bb⟩ := hCuts d
  obtain ⟨u,hu,hUA,_⟩ := firstLiteral_cut_under_further_preparation M q hStable d s hs b hb bb
  refine ⟨u,hu,hUA,?_⟩
  intro t ht hx hy
  let j : T := ⟨t,ht⟩
  have hsa : s ≤ a := by
    rw [← hP]
    exact hs.trans (hq.1.1.trans r.property.1.1)
  let d' := printedBlockNext hν.aleph0_le d
  have hTest : condition s ≤ strictNamedStationCut (printedHeightTest J) (source j) d' :=
    hd.trans (strictNamedStationCut_witness (printedHeightTest J) e (source j) d d' (max_lt hx hy)
      (printedBlockNext_gt hν.aleph0_le d))
  have hB : δ j ≤ d := by
    by_contra hbad
    have hn : ¬ δ j < d' := fun h => hbad ((printedBlockNext_lt_iff hν.aleph0_le d (δ j)).1 h)
    have h := hRead j d'
    rw [ite_eq_right hn] at h
    exact roSet_bot s ((condition_le_iff _ _).1 ((le_inf (condition_mono hsa) hTest).trans h.le))
  obtain ⟨v,hv,hV,k,hK⟩ := hAt j
  have hQv : q ≤ v := hq.trans hv
  have hUv : u ≤ v := by
    refine ⟨?_,?_⟩
    · rw [hu]
      refine ⟨hs.trans hQv.1.1,?_⟩
      have hg := firstGraphRestrict_mono d hQv.1.2
      rw [firstGraphRestrict_of_pure v.earlier.2 d (fun x hx => (hV.1 x hx).trans_le hB)] at hg
      exact hg
    · rw [hUA]
      intro z hz
      exact ⟨hQv.2 hz,oldStrictCut_contains_all_below_later_height hν M hM (J e) (hCaptured e) s
        z.targetVertex d ((hV.2 z hz).trans_le hB) hd⟩
  exact ⟨k,(condition_mono hUv).trans hK⟩

end LockedRows

#print axioms LockedRows.firstLiteral_all_later_cut_source_partitions

namespace ShelahActual
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name LockedRows
variable {Rows P : Type u} [Preorder P] {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

set_option maxHeartbeats 1200000 in
theorem literalSigned_piece_of_lower_decisions (C : PrefixHead Rows P ν) {H : N}
    (M : V → ActualStation H) (R : Name (PosetRO P))
    (p : LiteralSignedStage C M R) (r : P) (hp : p.earlier ≤ r)
    (hPrep : (C.read r).1 = (C.read p.earlier).1) (S : Set (ExactAtom V))
    (hS : S ⊆ p.atoms)
    (hHost : ∀ a ∈ S, a.targetVertex ∈ (C.read r).2.vertices)
    (hSrc : ∀ x y z w, ExactAtom.image x z ∈ S → ExactAtom.image y w ∈ S →
      let A := mem (pair (check (L x)) (check (L y))) R
      condition r ≤ A ∨ condition r ≤ Aᶜ) :
    ∃ q : LiteralSignedStage C M R, q.earlier = r ∧ q.atoms = S := by
  classical
  have hSmall : #S < ν := (mk_le_mk_of_subset hS).trans_lt p.small
  have hOne : ∀ a ∈ S, condition r ≤ stageOneTest C M a := by
    intro a ha
    cases a with
    | outside _ =>
      rw [stageOneTest]
      exact le_top
    | image x z =>
      have h := p.allowed _ (hS ha)
      have hLt : x < z := by
        by_contra hn
        rw [stageOneTest,ite_eq_right hn] at h
        exact roSet_bot p.earlier ((condition_le_iff _ _).1 h)
      rw [stageOneTest,ite_eq_left hLt] at h ⊢
      apply (PrefixHead.prepPull_forces C _ r).2
      rw [hPrep]
      exact (PrefixHead.prepPull_forces C _ p.earlier).1 h
  have hTwo : ∀ a ∈ S, ∀ b ∈ S, condition r ≤ stageTwoTest C R a b := by
    intro a ha b hb
    cases a with
    | outside z =>
      cases b with
      | outside w =>
        rw [stageTwoTest]
        exact le_top
      | image y w =>
        have h := p.together _ (hS ha) _ (hS hb)
        have hne : z ≠ w := by
          intro he
          rw [stageTwoTest,ite_eq_left he] at h
          exact roSet_bot p.earlier ((condition_le_iff _ _).1 h)
        rw [stageTwoTest,ite_eq_right hne]
        exact le_top
    | image x z =>
      cases b with
      | outside w =>
        have h := p.together _ (hS ha) _ (hS hb)
        have hne : z ≠ w := by
          intro he
          rw [stageTwoTest,ite_eq_left he] at h
          exact roSet_bot p.earlier ((condition_le_iff _ _).1 h)
        rw [stageTwoTest,ite_eq_right hne]
        exact le_top
      | image y w =>
        have h := (stageTwoTest_maps C R p.earlier x y z w).1 (p.together _ (hS ha) _ (hS hb))
        have hB : condition r ≤ PrefixHead.edge C z w ∨ condition r ≤ (PrefixHead.edge C z w)ᶜ := by
          have hz := hHost _ ha
          have hw := hHost _ hb
          by_cases he : (C.read r).2.edge z w
          · exact Or.inl (PrefixHead.edge_pos C r he)
          · exact Or.inr (PrefixHead.edge_neg C r hz hw he)
        exact (stageTwoTest_maps C R r x y z w).2
          ⟨h.1,equal_decided_bits_of_extension p.earlier r _ _ hp h.2 (hSrc x y z w ha hb) hB⟩
  exact ⟨⟨r,S,hSmall,hOne,hTwo⟩,rfl,rfl⟩

end ShelahActual

#print axioms ShelahActual.literalSigned_piece_of_lower_decisions

namespace EastonGround
open Set Order
variable {P V E : Type u} [Preorder P] [LinearOrder V]

theorem strictNamedStationCut_mono (H : E → V → PosetRO P) (x : V) :
    Monotone (strictNamedStationCut H x) := by
  intro d e hde
  unfold strictNamedStationCut
  apply iSup_le
  intro z
  exact le_iSup_of_le (⟨z.val,z.property.1,z.property.2.trans_le hde⟩ : {v : V // x < v ∧ v < e}) le_rfl

end EastonGround

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

def FirstLiteralCutAt {H : N} (M : V → ActualStation H) {R : Name (PosetRO (Q × G))}
    (q r : LiteralSignedStage ID M R) (a : Q) (d : V) : Prop :=
  r.earlier = (a,firstGraphRestrict q.earlier.2 d) ∧ r.atoms = FirstLiteralStrictAtoms M a q.atoms d

theorem firstLiteralCutAt_weaker {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    {q r : LiteralSignedStage ID M R} {a : Q} {d : V}
    (h : FirstLiteralCutAt M q r a d) (ha : q.earlier.1 ≤ a) : q ≤ r := by
  refine ⟨?_,?_⟩
  · rw [h.1]
    exact ⟨ha,firstGraphRestrict_weaker _ _⟩
  · rw [h.2]
    exact fun _ g => g.1

theorem firstLiteralCutAt_nested {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    {q r s : LiteralSignedStage ID M R} {a b : Q} {d e : V}
    (hr : FirstLiteralCutAt M q r a d) (hs : FirstLiteralCutAt M q s b e)
    (hab : b ≤ a) (hde : d ≤ e) : s ≤ r := by
  refine ⟨?_,?_⟩
  · rw [hs.1,hr.1]
    exact ⟨hab,firstGraphRestrict_nested _ hde⟩
  · rw [hs.2,hr.2]
    rintro t ⟨h,hCut⟩
    exact ⟨h,((condition_mono hab).trans hCut).trans
      (strictNamedStationCut_mono (printedHeightTest M) t.targetVertex hde)⟩

end LockedRows

#print axioms LockedRows.firstLiteralCutAt_nested

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

abbrev FirstSignedOrder {H : N} (M : V → ActualStation H) (R : Name (PosetRO (Q × G))) :=
  LiteralSignedStage ID M R

noncomputable def firstSignedHead {H : N} (M : V → ActualStation H) (R : Name (PosetRO (Q × G))) :
    PrefixHead Rows (FirstSignedOrder M R) ν :=
  literal_signed_stage_head ID M R

abbrev SecondSignedOrder {H H' : N} (M : V → ActualStation H) (J : V → ActualStation H')
    (R : Name (PosetRO (Q × G))) (Z : Name (PosetRO (FirstSignedOrder M R))) :=
  LiteralSignedStage (firstSignedHead M R) J Z

noncomputable def secondLiteralGuestBit {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (Z : Name (PosetRO (FirstSignedOrder M R))) (x y : V) : PosetRO (FirstSignedOrder M R) :=
  mem (pair (check (L x)) (check (L y))) Z

noncomputable def secondLiteralGuestPartition {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (Z : Name (PosetRO (FirstSignedOrder M R))) (t : V × V) (b : ULift.{u} Bool) :
    PosetRO (FirstSignedOrder M R) :=
  if b.down then secondLiteralGuestBit Z t.1 t.2 else (secondLiteralGuestBit Z t.1 t.2)ᶜ

theorem secondLiteralGuestPartition_top {H : N} {M : V → ActualStation H} {R : Name (PosetRO (Q × G))}
    (Z : Name (PosetRO (FirstSignedOrder M R))) (t : V × V) :
    (⨆ b, secondLiteralGuestPartition Z t b) = ⊤ := by
  apply top_unique
  rw [← (sup_compl_eq_top : secondLiteralGuestBit Z t.1 t.2 ⊔ (secondLiteralGuestBit Z t.1 t.2)ᶜ = ⊤)]
  exact sup_le
    (le_iSup_of_le (ULift.up true) (show secondLiteralGuestBit Z t.1 t.2 ≤
      secondLiteralGuestPartition Z t (ULift.up true) from le_rfl))
    (le_iSup_of_le (ULift.up false) (show (secondLiteralGuestBit Z t.1 t.2)ᶜ ≤
      secondLiteralGuestPartition Z t (ULift.up false) from le_rfl))

set_option maxHeartbeats 1600000 in
theorem secondLiteral_atom_source_lt {H H' : N} {M : V → ActualStation H} {J : V → ActualStation H'}
    {R : Name (PosetRO (Q × G))} {Z : Name (PosetRO (FirstSignedOrder M R))}
    (p : SecondSignedOrder M J R Z) {x z : V} (h : ExactAtom.image x z ∈ p.atoms) : x < z := by
  classical
  by_contra hn
  have hp := p.allowed _ h
  rw [stageOneTest,ite_eq_right hn] at hp
  exact roSet_bot p.earlier ((condition_le_iff _ _).1 hp)

set_option maxHeartbeats 1900000 in
theorem secondLiteral_prefix_cut_legal {H H' : N} {M : V → ActualStation H} {J : V → ActualStation H'}
    {R : Name (PosetRO (Q × G))} {Z : Name (PosetRO (FirstSignedOrder M R))}
    (p : SecondSignedOrder M J R Z) (e δ : p.atoms → V)
    (hδ : ∀ a : p.atoms, a.val.targetVertex < δ a ∧
      condition p.earlier.earlier.1 ≤ printedHeightTest J (e a) (δ a))
    (hHost : ∀ a ∈ p.atoms, a.targetVertex ∈ p.earlier.earlier.2.vertices)
    (hSrc : ∀ x y z w : V, ExactAtom.image x z ∈ p.atoms → ExactAtom.image y w ∈ p.atoms →
      ∀ i d : V, condition p.earlier.earlier.1 ≤ printedHeightTest J i d → x < d → y < d →
        ∃ r, FirstLiteralCutAt M p.earlier r p.earlier.earlier.1 d ∧
          (condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ))
    (d : V) (r : FirstSignedOrder M R) (hr : FirstLiteralCutAt M p.earlier r p.earlier.earlier.1 d) :
    ∃ q : SecondSignedOrder M J R Z, q.earlier = r ∧ q.atoms = firstLiteralKeptAtoms p.atoms δ d := by
  let S := firstLiteralKeptAtoms p.atoms δ d
  have hS := firstLiteralKeptAtoms_subset p.atoms δ d
  have hPrep : ((firstSignedHead M R).read r).1 = ((firstSignedHead M R).read p.earlier).1 := by
    change r.earlier.1 = p.earlier.earlier.1
    rw [hr.1]
  refine literalSigned_piece_of_lower_decisions (firstSignedHead M R) J Z p r
    (firstLiteralCutAt_weaker hr le_rfl) hPrep S hS ?_ ?_
  · intro a ha
    obtain ⟨h,ht⟩ := ha
    change a.targetVertex ∈ r.earlier.2.vertices
    rw [hr.1]
    exact ⟨hHost a h,(hδ ⟨a,h⟩).1.trans ht⟩
  · intro x y z w hx hy
    obtain ⟨hx,hdx⟩ := hx
    obtain ⟨hy,hdy⟩ := hy
    let u : p.atoms := ⟨ExactAtom.image x z,hx⟩
    let v : p.atoms := ⟨ExactAtom.image y w,hy⟩
    have hxu := secondLiteral_atom_source_lt p hx
    have hyv := secondLiteral_atom_source_lt p hy
    change condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ
    rcases le_total (δ u) (δ v) with h | h
    · obtain ⟨s,hs,hsD⟩ := hSrc x y z w hx hy (e v) (δ v) (hδ v).2
        (hxu.trans ((hδ u).1.trans_le h)) (hyv.trans (hδ v).1)
      have hle := condition_mono (firstLiteralCutAt_nested hs hr le_rfl hdy.le)
      exact hsD.imp (fun e => hle.trans e) (fun e => hle.trans e)
    · obtain ⟨s,hs,hsD⟩ := hSrc x y z w hx hy (e u) (δ u) (hδ u).2
        (hxu.trans (hδ u).1) (hyv.trans ((hδ v).1.trans_le h))
      have hle := condition_mono (firstLiteralCutAt_nested hs hr le_rfl hdx.le)
      exact hsD.imp (fun e => hle.trans e) (fun e => hle.trans e)

end LockedRows

#print axioms LockedRows.secondLiteral_prefix_cut_legal

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν
local notation "ID" => (PrefixHead.identity (Rows := Rows) (ν := ν))

set_option maxHeartbeats 2400000 in
theorem secondLiteral_D_two_from_actual_later_family (hν : ν.IsRegular)
    {H H' : N} {I I' : Type u} {params : I → N} {params' : I' → N} {owner owner' : Rows}
    (M : V → ActualStation H) (J : V → ActualStation H')
    (hM : ∀ i, ActualStationExtension H params owner i (fun j => M j.val) (M i))
    (hJ : ∀ i, ActualStationExtension H' params' owner' i (fun j => J j.val) (J i))
    (hCaptured : ∀ e x, ordinalTrace (ordLabel (Cardinal.ord (succ ν))) (J e).hull x ≤
      mem (oldNextStationHeight hν M x) (J e).hull)
    (R : Name (PosetRO (Q × G))) (Z : Name (PosetRO (FirstSignedOrder M R)))
    (hDense : ∀ p : FirstSignedOrder M R, ∃ q ≤ p, FirstLiteralSourceComplete M R q ∧ firstLiteralMarked q)
    (hDecision : FirstLiteralPureSourceDecision M R)
    (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤)
    (hPureFamily : ∀ (t : V × V) (e d : V) (p : FirstSignedOrder M R),
      condition p.earlier.1 ≤ printedHeightTest J e d → FirstLiteralPhysicallyBelow p d →
      t.1 < d → t.2 < d → ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧
        ∃ k : ULift.{u} Bool, condition q ≤ secondLiteralGuestPartition Z t k)
    (p : SecondSignedOrder M J R Z) :
    ∃ q ≤ p, q.atoms = p.atoms ∧
      (∀ d : V, ∃ r : SecondSignedOrder M J R Z,
        FirstLiteralCutAt M q.earlier r.earlier q.earlier.earlier.1 d ∧
        r.atoms = FirstLiteralStrictAtoms J q.earlier.earlier.1 q.atoms d) ∧
      ∀ x y z w : V, ExactAtom.image x z ∈ q.atoms → ExactAtom.image y w ∈ q.atoms →
        ∀ (e d : V) (a : Q), a ≤ q.earlier.earlier.1 →
          condition a ≤ printedHeightTest J e d → x < d → y < d →
            ∃ r, FirstLiteralCutAt M q.earlier r a d ∧
              (condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ) := by
  classical
  let target (a : p.atoms) := a.val.targetVertex
  let S := range target
  have hS : #S < ν := mk_range_le.trans_lt p.small
  obtain ⟨a,ha,e,δ,hδ,hRead⟩ := printed_strict_cut_small_table hν J hJ target p.small p.earlier.earlier.1
  let g := firstGraphEnsureVertices hν S hS p.earlier.earlier.2
  obtain ⟨v,hv,hvP,_⟩ := SignedStage.prefix_complete p.earlier (a,g)
    ⟨ha,firstGraphEnsureVertices_le hν S hS p.earlier.earlier.2⟩
  obtain ⟨p₀,hp₀,hpP,hAtoms₀⟩ := SignedStage.prefix_complete p v hv
  let f (t : p₀.atoms × p₀.atoms) := (atomSourceOrTarget t.1.val,atomSourceOrTarget t.2.val)
  let T := range f
  have hT : #T < ν := mk_range_le.trans_lt (by
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hν.aleph0_le p₀.small p₀.small)
  obtain ⟨b,hb,hCuts,hFront⟩ := firstLiteral_all_later_cut_source_partitions hν M J hM hJ hCaptured
    R hDense hDecision hSym hRef (fun _ => ULift.{u} Bool) (secondLiteralGuestPartition Z) hPureFamily T hT p₀.earlier
  obtain ⟨q,hq,hqE,hAtoms₁⟩ := SignedStage.prefix_complete p₀ b hb
  have hAtoms := hAtoms₁.trans hAtoms₀
  have hQv : q.earlier ≤ v := by
    rw [hqE,← hpP]
    exact hb
  have hPrep : q.earlier.earlier.1 ≤ a := by
    have h := hQv.1.1
    rw [hvP] at h
    exact h
  have hGraph : q.earlier.earlier.2 ≤ g := by
    have h := hQv.1.2
    rw [hvP] at h
    exact h
  let lift (u : q.atoms) : p.atoms := ⟨u.val,by simpa only [← hAtoms] using u.property⟩
  let idx (u : q.atoms) := e (lift u)
  let cut (u : q.atoms) := δ (lift u)
  have hSlot (u : q.atoms) : u.val.targetVertex < cut u ∧
      condition q.earlier.earlier.1 ≤ printedHeightTest J (idx u) (cut u) :=
    ⟨(hδ (lift u)).1,(condition_mono hPrep).trans (hδ (lift u)).2⟩
  have hHost : ∀ t ∈ q.atoms, t.targetVertex ∈ q.earlier.earlier.2.vertices := by
    intro t ht
    exact graph_vertices_mono hGraph (Or.inr ⟨lift ⟨t,ht⟩,rfl⟩)
  have hReadSrc (x y z w : V) (hx : ExactAtom.image x z ∈ q.atoms) (hy : ExactAtom.image y w ∈ q.atoms)
      (i d : V) (s : Q) (hs : s ≤ q.earlier.earlier.1) (hd : condition s ≤ printedHeightTest J i d)
      (hx' : x < d) (hy' : y < d) :
      ∃ r, FirstLiteralCutAt M q.earlier r s d ∧
        (condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ) := by
    rw [hAtoms₁] at hx hy
    have ht : (x,y) ∈ T := ⟨(⟨ExactAtom.image x z,hx⟩,⟨ExactAtom.image y w,hy⟩),rfl⟩
    have hs' : s ≤ b.earlier.1 := by simpa only [hqE] using hs
    obtain ⟨r,hP,hA,hD⟩ := hFront i d s hs' hd
    obtain ⟨k,hk⟩ := hD (x,y) ht hx' hy'
    refine ⟨r,?_,?_⟩
    · rw [hqE]
      exact ⟨hP,hA⟩
    · cases k with
      | up k =>
        cases k
        · exact Or.inr hk
        · exact Or.inl hk
  refine ⟨q,hq.trans hp₀,hAtoms,?_,hReadSrc⟩
  intro d
  obtain ⟨r,hR,hR'⟩ := hCuts d
  have hr : FirstLiteralCutAt M q.earlier r q.earlier.earlier.1 d := by
    rw [hqE]
    exact ⟨hR,hR'⟩
  obtain ⟨s,hs,hA⟩ := secondLiteral_prefix_cut_legal q idx cut hSlot hHost
    (fun x y z w hx hy i d hd hx' hy' => hReadSrc x y z w hx hy i d q.earlier.earlier.1 le_rfl hd hx' hy') d r hr
  refine ⟨s,by rw [hs]; exact hr,hA.trans ?_⟩
  ext t
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨h,(condition_mono hPrep).trans ?_⟩
    have ht := hRead (lift ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest J) t.targetVertex d =
      (if cut ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_left hd] at ht
    exact inf_eq_left.1 ht
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    by_contra hd
    have ht := hRead (lift ⟨t,h⟩) d
    change condition a ⊓ strictNamedStationCut (printedHeightTest J) t.targetVertex d =
      (if cut ⟨t,h⟩ < d then condition a else ⊥) at ht
    rw [ite_eq_right hd] at ht
    exact roSet_bot q.earlier.earlier.1 ((condition_le_iff _ _).1
      ((le_inf (condition_mono hPrep) hs).trans ht.le))

end LockedRows

#print axioms LockedRows.secondLiteral_D_two_from_actual_later_family

namespace LockedRows
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows : Type u} {ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "N" => Name (PosetRO Q)
local notation "G" => FirstGraph V ν

set_option maxHeartbeats 1800000 in
/-- The actual original D₂ for two signed guests, including the
independent source-pair clause at the second signed level. The next
guest is an arbitrary real name on the whole first-signed order. -/
theorem actual_second_literal_D_two_dense (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hAt : (2 : Cardinal) ^ ν = succ ν) (owner : Rows) (base : V)
    (R : Name (PosetRO (Q × G))) (hSym : ∀ x y, firstLiteralGuestBit R x y = firstLiteralGuestBit R y x)
    (hRef : ∀ x, firstLiteralGuestBit R x x = ⊤) :
    ∃ H : N, ∃ M : V → ActualStation H, NamedTransitive H ∧
      (∃ (I : Type u) (params : I → N), ∀ i : V,
        ActualStationExtension H params owner i (fun j => M j.val) (M i)) ∧
      ∀ (later : Rows) (Z : Name (PosetRO (FirstSignedOrder M R))),
        ∃ H' : N, ∃ J : V → ActualStation H', NamedTransitive H' ∧
          (∃ (I : Type u) (params : I → N), ∀ i : V,
            ActualStationExtension H' params later i (fun j => J j.val) (J i)) ∧
          ∀ p : SecondSignedOrder M J R Z, ∃ q ≤ p, q.atoms = p.atoms ∧
            (∀ d : V, ∃ r : SecondSignedOrder M J R Z,
              FirstLiteralCutAt M q.earlier r.earlier q.earlier.earlier.1 d ∧
              r.atoms = FirstLiteralStrictAtoms J q.earlier.earlier.1 q.atoms d) ∧
            ∀ x y z w : V, ExactAtom.image x z ∈ q.atoms → ExactAtom.image y w ∈ q.atoms →
              ∀ (e d : V) (a : Q), a ≤ q.earlier.earlier.1 →
                condition a ≤ printedHeightTest J e d → x < d → y < d →
                  ∃ r, FirstLiteralCutAt M q.earlier r a d ∧
                    (condition r ≤ secondLiteralGuestBit Z x y ∨ condition r ≤ (secondLiteralGuestBit Z x y)ᶜ) := by
  obtain ⟨H,M,hH,⟨I,params,hM⟩,hPure,hDense⟩ :=
    firstLiteral_joint_station_and_marked_dense hν hων hGCH hAt owner base R
  have hCut := firstLiteral_cut_dense_of_source_dense hν M hM R (fun p => by
    obtain ⟨q,hq,hS,_⟩ := hDense p
    exact ⟨q,hq,hS⟩)
  let live (c : FirstLiteralRaw ν) := c.valid M R
  have hCC : ActivatedNamedComparable V (FirstLiteralRaw ν) live :=
    activated_comparable_of_global_cover live (FirstLiteralRaw.empty hν) (FirstLiteralRaw.empty_valid hν)
      (fun A p hA => firstLiteral_internal_raw_chain_condition hν hων hGCH owner base hPure hDense hSym hRef A hA p)
  obtain ⟨code,hCode⟩ := firstLiteralRaw_ordinal_codes_above_support hν hAt
  refine ⟨H,M,hH,⟨I,params,hM⟩,?_⟩
  intro later Z
  obtain ⟨H',J,hH',⟨I',params',hJ⟩,hOld,hAll⟩ :=
    firstLiteral_pure_source_family_at_later_stations hν hGCH base M hM R hCut hCC code hCode later
      (fun _ => ULift.{u} Bool) (secondLiteralGuestPartition Z) (secondLiteralGuestPartition_top Z)
  have hOne (t : V × V) (e d : V) (p : FirstSignedOrder M R)
      (hp : condition p.earlier.1 ≤ printedHeightTest J e d) (hPhys : FirstLiteralPhysicallyBelow p d)
      (ha : t.1 < d) (hb : t.2 < d) :
      ∃ q ≤ p, FirstLiteralPhysicallyBelow q d ∧
        ∃ k : ULift.{u} Bool, condition q ≤ secondLiteralGuestPartition Z t k := by
    let T := ({t} : Set (V × V))
    have hT : #T < ν := by
      change #({t} : Set (V × V)) < ν
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le hν.aleph0_le
    obtain ⟨q,hq,hqPhy,hqW⟩ := hAll e d p hp hPhys T hT (fun u hu => by
      have e : u = t := hu
      simpa only [e] using And.intro ha hb)
    exact ⟨q,hq,hqPhy,hqW t (Set.mem_singleton t)⟩
  exact ⟨H',J,hH',⟨I',params',hJ⟩,
    secondLiteral_D_two_from_actual_later_family hν M J hM hJ hOld R Z hDense hPure hSym hRef hOne⟩

end LockedRows

#print axioms LockedRows.actual_second_literal_D_two_dense

end
