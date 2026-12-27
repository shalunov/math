import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Counting Boolean names for subsets and binary sequences

A subset name on a fixed set X gives a Boolean membership value for every
element of X. Real names below are names for subsets of ℕ, i.e. binary
sequences. All counts and Boolean values are computed in the ground model.
-/

namespace FixedCardinal

open Cardinal
open scoped Cardinal

universe u v

variable {B : Type u} {X : Type v}

/-- Boolean equality of subset names. -/
def eqVal [CompleteBooleanAlgebra B] (s t : X → B) : B :=
  ⨅ i, (s i ⇨ t i) ⊓ (t i ⇨ s i)

@[simp] theorem eqVal_self [CompleteBooleanAlgebra B] (s : X → B) : eqVal s s = ⊤ := by
  simp [eqVal]

/-- Include a ground subset with membership values ⊤ and ⊥. -/
noncomputable def checkSubset (B : Type u) [CompleteBooleanAlgebra B]
    (s : Set X) : X → B := by
  classical
  exact fun i => if i ∈ s then ⊤ else ⊥

/-- A single ground coordinate witnesses Boolean inequality. -/
theorem eqVal_checkSubset_ne (B : Type u) [CompleteBooleanAlgebra B]
    {s t : Set X} (hst : s ≠ t) :
    eqVal (checkSubset B s) (checkSubset B t) = ⊥ := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp (mt Set.ext hst)
  apply eq_bot_iff.mpr
  unfold eqVal
  refine iInf_le_of_le i ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, checkSubset] at hi ⊢

theorem checkSubset_injective (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B] :
    Function.Injective (checkSubset B (X := X)) := by
  intro s t h
  by_contra hst
  have he := eqVal_checkSubset_ne B hst
  rw [h, eqVal_self] at he
  exact top_ne_bot he

variable {κ : Cardinal.{u}}

/-- Binary sequences of Boolean values can be indexed by κ. -/
theorem realNames_le (hpow : κ ^ ℵ₀ = κ) (hB : #B ≤ κ) : #(ℕ → B) ≤ κ := by
  rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0]
  exact (power_le_power_right hB).trans_eq hpow

theorem realNames_enum [CompleteBooleanAlgebra B] (hpow : κ ^ ℵ₀ = κ) (hB : #B ≤ κ) :
    ∃ f : κ.out → ℕ → B, Function.Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((realNames_le hpow hB).trans_eq (mk_out κ).symm)
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- The checked ground subsets give the lower bound, even if some
other pairs of names have Boolean equality strictly between ⊥ and ⊤. -/
theorem subsetNames_card [CompleteBooleanAlgebra B] [Nontrivial B]
    (hpow : κ ^ ℵ₀ = κ) (hB : #B ≤ κ) : #(κ.out → B) = 2 ^ κ := by
  have hκ : ℵ₀ ≤ κ := by
    have h₂ : 2 ≤ #B := Cardinal.two_le_iff.mpr ⟨⊤, ⊥, top_ne_bot⟩
    exact ((cantor ℵ₀).le.trans (power_le_power_right (h₂.trans hB))).trans_eq hpow
  apply le_antisymm
  · rw [mk_arrow, lift_id, lift_id, mk_out]
    exact (power_le_power_right hB).trans_eq (power_self_eq hκ)
  · simpa only [mk_set, mk_out] using
      mk_le_of_injective (checkSubset_injective (X := κ.out) B)

theorem subsetNames_enum [CompleteBooleanAlgebra B] [Nontrivial B]
    (hpow : κ ^ ℵ₀ = κ) (hB : #B ≤ κ) :
    ∃ f : ((2 : Cardinal) ^ κ).out → κ.out → B, Function.Surjective f := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_out (2 ^ κ)).trans (subsetNames_card hpow hB).symm)
  exact ⟨e, e.surjective⟩

section ChainCondition

variable [CompleteBooleanAlgebra B] {A Y : Type u}

/-- Boolean value that a relation on checked domains is a total,
single-valued, injective map. -/
def injectionVal (R : A → Y → B) : B :=
  ((⨅ x, ⨆ y, R x y) ⊓
    (⨅ x, ⨅ y, ⨅ z, ⨅ _ : y ≠ z, (R x y ⊓ R x z)ᶜ)) ⊓
    (⨅ x, ⨅ z, ⨅ _ : x ≠ z, ⨅ y, (R x y ⊓ R z y)ᶜ)

/-- In a ccc algebra the value of an injection from an uncountable
checked family into a smaller checked set is zero. Indeed, below a
nonzero value every target admits only countably many possible sources. -/
theorem injectionVal_eq_bot
    (ccc : ∀ {I : Type u} (b : I → B), (∀ i, b i ≠ ⊥) →
      Pairwise (fun i j => Disjoint (b i) (b j)) → Countable I)
    (ha : ℵ₀ < #A) (hy : #Y < #A) (R : A → Y → B) :
    injectionVal R = ⊥ := by
  let p := injectionVal R
  by_contra hp
  let S (y : Y) := {x : A | p ⊓ R x y ≠ ⊥}
  have hc (y : Y) : #↥(S y) ≤ ℵ₀ := by
    have : Countable (S y) := by
      refine ccc (fun x : S y => p ⊓ R x.val y) (fun x => x.property) ?_
      intro x z hxz
      have hv : p ≤ (R x.val y ⊓ R z.val y)ᶜ := by
        unfold p injectionVal
        exact inf_le_right.trans (iInf_le_of_le x.val (iInf_le_of_le z.val
          (iInf_le_of_le (fun e => hxz (Subtype.ext e)) (iInf_le _ y))))
      apply disjoint_iff_inf_le.mpr
      refine le_trans ?_ (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp hv))
      exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    exact mk_le_aleph0
  have hu : (⋃ y, S y) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    by_contra h
    have hrow : p ≤ ⨆ y, R x y := inf_le_left.trans (inf_le_left.trans (iInf_le _ x))
    apply hp
    change p = ⊥
    rw [← inf_eq_left.mpr hrow, inf_iSup_eq, iSup_eq_bot]
    exact fun y => by_contradiction fun hn => h ⟨y, hn⟩
  have he := (mk_iUnion_le_sum_mk (f := S)).trans
    (sum_le_sum _ (fun _ => ℵ₀) hc)
  rw [hu, mk_univ, sum_const'] at he
  exact (max_lt hy ha).not_ge (he.trans (mul_le_max_of_aleph0_le_right le_rfl))

/-- Applied to the pairwise unequal ground subset names, the previous
bound rules out their injection into any smaller checked cardinal. -/
theorem ground_injectionVal_eq_bot
    (ccc : ∀ {I : Type u} (b : I → B), (∀ i, b i ≠ ⊥) →
      Pairwise (fun i j => Disjoint (b i) (b j)) → Countable I)
    (hκ : ℵ₀ ≤ κ) (hy : #Y < 2 ^ κ) (R : Set κ.out → Y → B) :
    injectionVal R = ⊥ := by
  apply injectionVal_eq_bot ccc _ _ R
  · simpa only [mk_set, mk_out] using hκ.trans_lt (cantor κ)
  · simpa only [mk_set, mk_out] using hy

end ChainCondition
end FixedCardinal
