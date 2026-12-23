module
public import DegreeThresholdExact
public import SingularOneTwo

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BipartiteProduct
open DegreeThreshold
noncomputable section

theorem cof_le_index {I : Type u} {κ : Cardinal.{u}} {b : I → Cardinal.{u}}
    (s : Scales I κ b) : κ.ord.cof ≤ Cardinal.mk I := by
  by_contra! h
  have hb : (⨆ i, b i) < κ := Cardinal.iSup_lt_of_lt_cof_ord h s.below
  exact (ne_of_lt hb) s.cofinal

theorem product_le_bip_cover {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}
    (hκ : κ.IsSingular) (s : Scales I κ b) {q : Cardinal.{u}} (h : BipCover κ q) :
    Order.cof (Tuple b) ≤ κ * q := by
  rw [mul_comm]
  exact high_root_product s (cof_infinite hκ) (fun i => (cof_le_index s).trans (s.indexSmall i))
    (balanced_governs_high hκ (bip_cover_restrict_balanced h))

def bipNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | BipCover κ q}

theorem bipNumber_cover (κ : Cardinal.{u}) : BipCover κ (bipNumber κ) := by
  have hn : ({q : Cardinal.{u} | BipCover κ q} : Set Cardinal.{u}).Nonempty := by
    refine ⟨Cardinal.mk (GraphCode κ),?_⟩
    change BipCover κ (Cardinal.mk (GraphCode κ))
    refine ⟨Set.univ,by simp,?_⟩
    intro G
    exact ⟨G.val.val,Set.mem_univ _,SimpleGraph.Embedding.refl,fun _ => rfl,
      fun h => Bool.noConfusion h⟩
  exact csInf_mem hn

/-- Lemma 17.2.3 (uni:val:decode), at arbitrary singular kappa and the
actual scale set. The same reindexing proves the stronger bound for
every arbitrary-host family budget, including the least such budget. -/
theorem uni_val_decode (κ : Cardinal.{u}) (hκ : κ.IsSingular) (S : Set Cardinal.{u})
    (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S),
      (∀ q, BipCover κ q → Order.cof (Tuple (fun i : J => (e i).1)) ≤ κ * q) ∧
      Order.cof (Tuple (fun i : J => (e i).1)) ≤ κ * bipNumber κ := by
  obtain ⟨J,e,hJ,s⟩ := singularScales κ hκ S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  exact ⟨J,e,fun _ h => product_le_bip_cover hκ s h,
    product_le_bip_cover hκ s (bipNumber_cover κ)⟩

#print axioms cof_le_index
#print axioms product_le_bip_cover
#print axioms bipNumber_cover
#print axioms uni_val_decode
end
end IU.Root.BipartiteProduct
