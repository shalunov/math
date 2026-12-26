import MBV.Bank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

def ExactPower (P : Type u) [Preorder P] (r a : Cardinal.{u}) : Prop :=
  (MixedNames.powerExactTruth r.ord a : PosetRO P) = ⊤

def FullPowers (a : GroundScale κ θ) (d : ∀ i, Factor (a.ν i)) : Prop :=
  (∀ i, ExactPower (ProductOrder d) (a.ν i) (succ (succ (a.ν i)))) ∧
  ∀ r, ℵ₀ ≤ r → (∀ i, a.ν i ≠ r) → ExactPower (ProductOrder d) r (succ r)

def Preserved (P : Type u) [Preorder P] : Prop :=
  (∀ r : Cardinal.{u}, (cardinalCollapseTruth r : PosetRO P) = ⊥) ∧
    ∀ a : Ordinal.{u}, (ordinalCofinalityDropTruth a : PosetRO P) = ⊥

theorem product_preserved (hκ : κ.IsSingular) (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    Preserved (ProductOrder d) :=
  groundScale_preserves_of_middle hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) (fun i => (d i).outer) gch (fun i => (d i).middle)

theorem bank_of_cover {P : Type u} [Preorder P] {r c : Cardinal.{u}}
    (h : MixedNames.Cover P r.ord.ToType c) : Bank P r c := by
  obtain ⟨K,hK,E,hE⟩ := h
  refine ⟨range E,mk_range_le.trans hK,fun G p => ?_⟩
  obtain ⟨q,hq,k,hk⟩ := hE G p
  exact ⟨q,hq,E k,mem_range_self _,fun x => MixedSupport.meet_of_forces (hk x)⟩

theorem Bank.enlarge {P : Type u} [Preorder P] {r a b : Cardinal.{u}}
    (h : Bank P r a) (hab : a ≤ b) : Bank P r b := by
  obtain ⟨T,ht,he⟩ := h
  exact ⟨T,ht.trans hab,he⟩

theorem selected_bank (hκ : κ.IsSingular) (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (j : Index κ) {r : Cardinal.{u}} (hr : r ≤ succ (A.ν j)) :
    Bank (ProductOrder d) r (succ (succ (A.ν j))) := by
  apply bank_of_cover
  apply MixedNames.cover_restrict (MixedNames.cover_tau hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) gch (fun i => (d i).outer) j)
  rwa [mk_ord_toType,mk_ord_toType]

theorem ordinary_bank (hκ : κ.IsSingular) (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (r : Cardinal.{u}) (hr : ℵ₀ ≤ r) (other : ∀ i, A.ν i ≠ r) :
    Bank (ProductOrder d) r (succ r) :=
  bank_of_cover (MixedNames.cover_off hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) gch (fun i => (d i).outer) hr other)

variable {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

theorem Mixed.full_powers (h : Mixed A S gch d) (hκ : κ.IsSingular) : FullPowers A d := by
  have hp := (product_preserved hκ d gch).1
  obtain ⟨ha,hb⟩ := MixedNames.full_product_continuum hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) gch (fun i => (d i).outer) h.newSubsets
  refine ⟨fun i => MixedNames.powerExactTruth_eq_top (ha i).1 (ha i).2 (hp _),?_⟩
  intro r hr hoff
  exact MixedNames.powerExactTruth_eq_top (hb r hr hoff).1 (hb r hr hoff).2 (hp _)

theorem Mixed.small_banks (_h : Mixed A S gch d) (hκ : κ.IsSingular) (k : Cardinal.{u}) :
    Bank (ProductOrder d) k (succ (succ (max ℵ₀ k))) := by
  rcases lt_or_ge k ℵ₀ with hf | hi
  · apply bank_of_cover
    exact MixedNames.cover_finite (((le_max_left _ _).trans (le_succ _)).trans (le_succ _))
      ((mk_ord_toType _).trans_lt hf)
  rw [max_eq_right hi]
  by_cases e : ∃ i, A.ν i = k
  · obtain ⟨i,rfl⟩ := e
    exact selected_bank hκ d gch i (le_succ _)
  exact (ordinary_bank hκ d gch k hi (not_exists.1 e)).enlarge (le_succ _)

theorem singular_powers (hp : FullPowers A d) {ρ : Cardinal.{u}} (hρ : ρ.IsSingular) :
    ExactPower (ProductOrder d) ρ (succ ρ) ∧
    ∀ r : Cardinal.{u}, ℵ₀ ≤ r → r < ρ → ∃ a < ρ, ExactPower (ProductOrder d) r a := by
  have ls (x : Cardinal.{u}) (hx : ℵ₀ ≤ x) (h : x < ρ) : succ x < ρ :=
    lt_of_le_of_ne (succ_le_of_lt h) (fun e => hρ.not_isRegular (e ▸ isRegular_succ hx))
  refine ⟨hp.2 _ hρ.aleph0_le (fun i e => hρ.not_isRegular (e ▸ A.regular i)),?_⟩
  intro r hr h
  by_cases he : ∃ i, A.ν i = r
  · obtain ⟨i,rfl⟩ := he
    exact ⟨_,ls _ (hr.trans (le_succ _)) (ls _ hr h),hp.1 i⟩
  · exact ⟨_,ls _ hr h,hp.2 _ hr (not_exists.1 he)⟩

end MixedBV
end
