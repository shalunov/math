import ActualSecondSignedDTwo
import NameBijection
import Cohen
import Arithmetic

/-!
# Powersets of checked ordinals in the Cohen algebra

Lift a Boolean-valued bijection of coefficient functions to a full
enumeration by well-founded names. The normalization lemma is applied
on the exact condition under which an arbitrary name is a subset.
-/

namespace FixedCardinal
open Cardinal EastonBV EastonBV.Name
universe u v w

variable {B : Type u} [CompleteBooleanAlgebra B]

def Enumeration (a b : Ordinal.{u}) (f : a.ToType → Name B) : Prop :=
  (∀ i, sub (f i) (check (ordPreset b)) = ⊤) ∧
  (∀ i j, i ≠ j → beq (f i) (f j) = ⊥) ∧
  (∀ x : Name B, sub x (check (ordPreset b)) ≤ ⨆ i, beq (f i) x)

namespace Coeff

variable {b : Ordinal.{u}}

noncomputable def subset (s : b.ToType → B) : Name B :=
  .sup b.ToType (fun j => check (ordLabel b j)) s

theorem bounded (s : b.ToType → B) : sub (subset s) (check (ordPreset b)) = ⊤ := by
  rw [check_ordPreset]
  change (⨅ i, s i ⇨ mem (check (ordLabel b i))
    (.sup b.ToType (fun j => check (ordLabel b j)) (fun _ => ⊤))) = ⊤
  simp only [ground_indicator_read (ordLabel b) (ordLabel_inj b), himp_top, iInf_top]

theorem eq (s t : b.ToType → B) : beq (subset s) (subset t) = eqVal s t := by
  rw [beq_iff]
  change (⨅ i, s i ⇨ mem (check (ordLabel b i)) (subset t)) ⊓
    (⨅ i, t i ⇨ mem (check (ordLabel b i)) (subset s)) = _
  simp only [subset, ground_indicator_read (ordLabel b) (ordLabel_inj b), eqVal, iInf_inf_eq]

theorem lift {a : Ordinal.{u}} {I : Type w} {X : Type v}
    (d : a.ToType ≃ I) (c : b.ToType ≃ X) {f : I → X → B}
    (hf : FullBijection f) : ∃ g : a.ToType → Name B, Enumeration a b g := by
  let g (i : a.ToType) := subset (fun j => f (d i) (c j))
  refine ⟨g,fun _ => bounded _, ?_, ?_⟩
  · intro i j h
    unfold g
    rw [eq]
    exact (c.iInf_comp (g := fun x => (f (d i) x ⇨ f (d j) x) ⊓
      (f (d j) x ⇨ f (d i) x))).trans (hf.1 _ _ (d.injective.ne h))
  · intro x
    let s (j : b.ToType) := mem (check (ordLabel b j)) x
    have h : sub x (check (ordPreset b)) ≤ beq (subset s) x := by
      rw [beq_symm]
      have hn := normalize_check_subset (B := B) (x := x) (ordPreset b) le_rfl
      rw [check_ordPreset] at hn ⊢
      exact hn
    have he : (⨆ i, beq (g i) (subset s)) = ⊤ := by
      have he' (i : a.ToType) :
          beq (g i) (subset s) = eqVal (f (d i)) (fun x => s (c.symm x)) := by
        unfold g
        rw [eq]
        unfold eqVal
        rw [← c.iInf_comp (g := fun x => (f (d i) x ⇨ s (c.symm x)) ⊓
          (s (c.symm x) ⇨ f (d i) x))]
        simp only [Equiv.symm_apply_apply]
      simp_rw [he']
      exact (d.iSup_comp (g := fun i => eqVal (f i) (fun x => s (c.symm x)))).trans (hf.2 _)
    apply h.trans
    rw [← top_inf_eq (beq (subset s) x), ← he, iSup_inf_eq]
    exact iSup_mono fun i => beq_trans (g i) (subset s) x

end Coeff

variable {κ : Cardinal.{u}}

theorem cohen_reals (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ∃ g : κ.ord.ToType → Name (Cohen.Algebra κ), Enumeration κ.ord Ordinal.omega0 g := by
  obtain ⟨e,he⟩ := realNames_enum hp (Cohen.algebra_le hκ hp)
  obtain ⟨f,hf⟩ := BV.bijection he (a := Cohen.coord (κ := κ))
    (fun _ _ hij => Cohen.coord_ne hij)
  obtain ⟨d⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans (mk_out κ).symm)
  have hc : Nonempty (Ordinal.omega0.{u}.ToType ≃ ℕ) := by
    apply Cardinal.lift_mk_eq'.mp
    rw [← ord_aleph0, mk_ord_toType, mk_nat, lift_aleph0, lift_aleph0]
  exact Coeff.lift d hc.some hf

theorem cohen_subsets (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ∃ g : ((2 : Cardinal) ^ κ).ord.ToType → Name (Cohen.Algebra κ),
      Enumeration ((2 : Cardinal) ^ κ).ord κ.ord g := by
  obtain ⟨e,he⟩ := subsetNames_enum hp (Cohen.algebra_le hκ hp)
  obtain ⟨a⟩ := Cardinal.eq.mp
    (show #((2 : Cardinal) ^ κ).out = #(Set κ.out) by rw [mk_out,mk_set,mk_out])
  obtain ⟨f,hf⟩ := BV.bijection he (a := fun i => checkSubset (Cohen.Algebra κ) (a i))
    (fun _ _ hij => eqVal_checkSubset_ne _ (a.injective.ne hij))
  obtain ⟨d⟩ := Cardinal.eq.mp ((mk_ord_toType (2 ^ κ)).trans (mk_out _).symm)
  obtain ⟨c⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans (mk_out κ).symm)
  exact Coeff.lift d c hf

end FixedCardinal
