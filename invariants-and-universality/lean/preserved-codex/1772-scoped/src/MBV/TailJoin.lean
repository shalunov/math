import MBV.TailCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ k : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- At this very cut the ordinary tuple has a single member exactly in
the bounded case. Every named valency cover gives the simultaneous reads
indexed by its own receiving hosts and their possible root images. -/
def TailAt (A : GroundScale κ 0) (S : Set (Index κ)) (P : Type u) [Preorder P]
    (ρ θ k : Cardinal.{u}) : Prop :=
  TailMinimum P ρ θ k ∧
  (¬BadCofinal A S ρ ↔ AddressedCover P PUnit.{u+1} ρ k ⊤) ∧
  (¬BadCofinal A S ρ ↔ TupleCover P PUnit.{u+1} (@entry ρ k false) ⊤) ∧
  (∀ c : PosetRO P, c ≠ ⊥ →
    ∃ J : Type u, #J = tailNumber ρ true c ∧ AddressedCover P J ρ k c) ∧
  ∀ (l : Levels ρ) (J : Type u) (c : PosetRO P), NamedValCover l J c →
    AddressedCover P (J × DeltaCount.Stage ρ) ρ k c ∧
    TupleCover P (J × DeltaCount.Stage ρ) (@entry ρ k false) c

open scoped Classical in
/-- Exact results for the tail computations in the given product. -/
def TailResults (A : GroundScale κ 0) (S : Set (Index κ)) (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular →
    (∀ s : Bool, ∀ c : PosetRO P, c ≠ ⊥ →
      tailNumber ρ s c = (if BadCofinal A S ρ then succ ρ else 1) ∧
      (¬BadCofinal A S ρ ↔ ∃ k < ρ, ∃ J : Type u, #J ≤ ρ ∧ TupleCover P J (@entry ρ k s) c) ∧
      ∀ l : Levels ρ,
        (tailNumber ρ s c ≤ namedValNumber l c ∧ namedValNumber l c ≤ succ ρ) ∧
        (BadCofinal A S ρ → tailNumber ρ s c = namedValNumber l c) ∧
        (namedValNumber l c ≤ ρ → ℵ_ ρ.ord ≠ ρ ∧ ¬BadCofinal A S ρ ∧
          tailNumber ρ s c = 1)) ∧
    (∀ θ, ℵ₀ ≤ θ → θ < ρ →
      ∃ b, θ < b ∧ b < ρ ∧ ExactPower P θ b ∧ BlockMenuBound P θ b) ∧
    (ℵ_ ρ.ord ≠ ρ → ∃ α : Ordinal.{u}, ℵ_ α = ρ ∧ α.card + ℵ₀ < ρ ∧
      ∃ t < ρ, α.card + ℵ₀ ≤ t ∧ succ t < ρ ∧ TailAt A S P ρ (α.card + ℵ₀) (succ t))

theorem Mixed.tail_results (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (pc : ProductConclusions A S d) (tf : TailFunctions (ProductOrder d))
    (root : RootValencies A S (ProductOrder d)) (fixed : FixedValencies (ProductOrder d)) :
    TailResults A S (ProductOrder d) := by
  intro ρ hr
  refine ⟨fun s c hc => ⟨h.tail_number hκ hr s hc,h.bounded_iff hκ hr s hc,
    fun l => h.val_comparison hκ root fixed hr l s hc⟩,
    fun _ hi ht => pc.block_menus hκ gch hr hi ht,?_⟩
  intro hn
  obtain ⟨α,he,hθ⟩ := nonfixed_index hr hn
  obtain ⟨t,ht,lo,hi,menu,one⟩ := h.common_cut hκ tf hr he hθ
  have hk := lo.trans_lt (lt_succ t)
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := pc.inhabited
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  have rev (s : Bool) (cov : TupleCover (ProductOrder d) PUnit.{u+1} (@entry ρ (succ t) s) ⊤) :
      ¬BadCofinal A S ρ :=
    (h.bounded_iff hκ hr s full).mpr ⟨_,hi,PUnit.{u+1},
      mk_punit.trans_le (one_lt_aleph0.le.trans hr.aleph0_le),cov⟩
  refine ⟨α,he,hθ,t,ht,lo,hi,menu,
    ⟨fun no => (menu.1.addressed hk.le).mp (one no true),
      fun cov => rev true ((menu.1.addressed hk.le).mpr cov)⟩,
    ⟨fun no => one no false,rev false⟩,?_,?_⟩
  · intro c hc
    obtain ⟨J,size,cov⟩ := (menu.2.2 c hc).2 true
    exact ⟨J,size,(menu.1.addressed hk.le).mp cov⟩
  · intro l J c cov
    exact ⟨cov.addressed hr he hk hi menu.1,cov.tail_transport hr he hk hi false⟩

#print TailAt
#print TailResults
#print axioms Mixed.tail_results
end MixedBV
end
