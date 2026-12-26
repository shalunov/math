import MBV.TailEntry
import MBV.TailVectors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {θ b ρ k : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "I" => CardTail ρ k true
local notation "V" => DeltaCount.Stage

/-- A slot at b carries an actual function name θ → b. Repetitions are
allowed. The activity mask allows empty requests and unused slots. -/
def PoolCover (P J : Type u) [Preorder P] (ρ θ k : Cardinal.{u}) (c : PosetRO P) : Prop :=
  ∃ T : J → ∀ i : CardTail ρ k true, V (entry i) → V θ → V (entry i) → PosetRO P,
    (∀ j i x, Functional (T j i x)) ∧
    ∀ R : ∀ i : CardTail ρ k true, V (entry i) → V θ → V (entry i) → PosetRO P,
    (∀ i x, Functional (R i x)) →
    ∀ active : ∀ i : CardTail ρ k true, V (entry i) → PosetRO P,
      c ≤ ⨆ j, ⨅ i, ⨅ x, active i x ⇨
        ⨆ y, ⨅ a, ⨅ z, (R i x a z ⇨ T j i y a z) ⊓ (T j i y a z ⇨ R i x a z)

def poolNumber (ρ θ : Cardinal.{u}) (c : B) : Cardinal.{u} :=
  sInf {a | ∃ k, θ < k ∧ k < ρ ∧ ∃ J : Type u, #J = a ∧ PoolCover P J ρ θ k c}

/-- Joint selection at all successor coordinates, for both passes of the
construction. The same bank contains every request on both passes. -/
theorem full_pools (fb : ∀ i : I, FunctionBank P (V θ) (V (entry i)) (entry i)) :
    ∃ T : ∀ i : I, V (entry i) → V θ → V (entry i) → B,
      (∀ i x, Functional (T i x)) ∧
      ∀ i (f : V θ → V (entry i) → B), Functional f →
        (⨆ y, ⨅ a, ⨅ z, (f a z ⇨ T i y a z) ⊓ (T i y a z ⇨ f a z)) = ⊤ := by
  choose T ht cov using fun i => function_roster (aleph0_le_aleph _) (fb i)
  refine ⟨T,ht,?_⟩
  intro i f hf
  apply top_unique
  apply (cov i f hf).ge.trans
  apply iSup_mono
  intro y
  let e := ⨅ a, ⨅ z, f a z ⇨ T i y a z
  have le (a z) : e ⊓ f a z ≤ T i y a z :=
    le_himp_iff.mp ((iInf_le _ a).trans (iInf_le _ z))
  refine le_iInf fun a => le_iInf fun z => le_inf (le_himp_iff.mpr (le a z)) (le_himp_iff.mpr ?_)
  calc
    e ⊓ T i y a z = e ⊓ T i y a z ⊓ (⨆ x, f a x) := by rw [hf.1 a, inf_top_eq]
    _ ≤ f a z := by
      rw [inf_iSup_eq]
      apply iSup_le
      intro x
      rcases eq_or_ne x z with rfl | ne
      · exact inf_le_right
      rw [inf_right_comm]
      exact (inf_le_inf (le a x) le_rfl).trans
        (((ht i y).2 a x z ne).le_bot.trans bot_le)

theorem singleton_pools (fb : ∀ i : I, FunctionBank P (V θ) (V (entry i)) (entry i)) (c : B) :
    PoolCover P PUnit.{u+1} ρ θ k c := by
  obtain ⟨T,ht,cov⟩ := full_pools fb
  refine ⟨fun _ => T,fun _ => ht,?_⟩
  intro R hR active
  apply le_iSup_of_le PUnit.unit
  refine le_iInf fun i => le_iInf fun x => le_himp_iff.mpr ?_
  rw [cov i (R i x) (hR i x)]
  exact le_top

/-- A nonzero context needs at least one member, even for an empty request. -/
theorem PoolCover.nonempty {J : Type u} {c : B} (h : PoolCover P J ρ θ k c)
    (hc : c ≠ ⊥) : Nonempty J := by
  classical
  by_contra hn
  obtain ⟨_,_,cov⟩ := h
  have ex (i : I) : Nonempty (V (entry i)) := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType (entry i)).trans_ne (aleph0_pos.trans_le (aleph0_le_aleph _)).ne')
  let R (i : I) (_ : V (entry i)) (_ : V θ) (z : V (entry i)) : B :=
    if z = Classical.choice (ex i) then ⊤ else ⊥
  have hR (i : I) (x : V (entry i)) : Functional (R i x) := by
    refine ⟨fun _ => top_unique (le_iSup_of_le (Classical.choice (ex i)) (by simp [R])),?_⟩
    intro _ a b ne
    rcases eq_or_ne a (Classical.choice (ex i)) with rfl | ha
    · simp [R,ne.symm]
    · simp [R,ha]
  exact hc (bot_unique ((cov R hR (fun _ _ => ⊥)).trans (iSup_le fun j => (hn ⟨j⟩).elim)))

theorem pool_number (hθ : θ < k) (hk : k < ρ)
    (fb : ∀ i : I, FunctionBank P (V θ) (V (entry i)) (entry i))
    {c : B} (hc : c ≠ ⊥) : poolNumber ρ θ c = 1 := by
  have hit : 1 ∈ {a | ∃ t, θ < t ∧ t < ρ ∧ ∃ J : Type u, #J = a ∧ PoolCover P J ρ θ t c} :=
    ⟨k,hθ,hk,PUnit.{u+1},mk_punit,singleton_pools fb c⟩
  refine (csInf_le' hit).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨_,_,_,J,rfl,cov⟩
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr (cov.nonempty hc))

#print axioms full_pools
#print axioms singleton_pools
#print axioms PoolCover.nonempty
#print axioms pool_number
end MixedBV
end
