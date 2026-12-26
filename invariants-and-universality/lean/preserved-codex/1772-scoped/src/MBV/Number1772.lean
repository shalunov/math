import MBV.Upper1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- One family of capped hosts works for all capped guests below p.
The index and the valency-preserving map can be chosen after refinement. -/
def ValCover (l : Levels ρ) (J : Type u) (p : P) : Prop :=
  ∃ H : J → BooleanSimpleGraph B V, (∀ j, Capped l (H j)) ∧
    ∀ G, Capped l G → ∀ q ≤ p, ∃ r ≤ q, ∃ j, ∃ f, ValMapAt (condition r) G (H j) f

def valNumber (l : Levels ρ) (p : P) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ ValCover l J p}

/-- In the global version the family is fixed before the starting condition. -/
def GlobalValCover (l : Levels ρ) (J : Type u) : Prop :=
  ∃ H : J → BooleanSimpleGraph B V, (∀ j, Capped l (H j)) ∧
    ∀ G, Capped l G → ∀ p : P, ∃ q ≤ p, ∃ j, ∃ f, ValMapAt (condition q) G (H j) f

def globalValNumber (l : Levels ρ) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ GlobalValCover (P := P) l J}

variable (hr : ℵ₀ ≤ ρ) (l : Levels ρ) (bank : Bank P ρ (succ ρ))
    (low : ∀ (J : Type u), #J ≤ ρ → ∀ H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ),
      ∃ G, Capped l G ∧ ∀ j (p : P) (f : DeltaCount.Stage ρ → DeltaCount.Stage ρ → PosetRO P),
        ¬ValMapAt (condition p) G (H j) f)
include hr bank low

theorem val_number (p : P) : valNumber l p = succ ρ := by
  obtain ⟨J,hJ,H,hH,cover⟩ := bank.val_upper hr l
  let A := {k | ∃ M : Type u, #M = k ∧ ValCover l M p}
  have hit : #J ∈ A := ⟨J,rfl,H,hH,fun G hG q _ => cover G hG q⟩
  refine ((csInf_le' hit).trans hJ).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨M,rfl,K,_,cov⟩
  apply le_of_not_gt
  intro small
  obtain ⟨G,hG,miss⟩ := low M (Order.lt_succ_iff.1 small) K
  obtain ⟨q,_,j,f,map⟩ := cov G hG p le_rfl
  exact miss j q f map

theorem global_val_number (hp : Nonempty P) : globalValNumber (P := P) l = succ ρ := by
  obtain ⟨J,hJ,H,hH,cover⟩ := bank.val_upper hr l
  let A := {k | ∃ M : Type u, #M = k ∧ GlobalValCover (P := P) l M}
  have hit : #J ∈ A := ⟨J,rfl,H,hH,cover⟩
  refine ((csInf_le' hit).trans hJ).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨M,rfl,K,hK,cov⟩
  obtain ⟨p⟩ := hp
  have localHit : #M ∈ {k | ∃ N : Type u, #N = k ∧ ValCover l N p} :=
    ⟨M,rfl,K,hK,fun G hG q _ => cov G hG q⟩
  exact (val_number hr l bank low p).symm.trans_le (csInf_le' localHit)

#check val_number
#check global_val_number
#print axioms ValCover
#print axioms valNumber
#print axioms GlobalValCover
#print axioms globalValNumber
#print axioms val_number
#print axioms global_val_number
end MixedBV
end
