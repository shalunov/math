module

public import AddressThinning

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper

open IU.Root
variable {V : Type u}

/-- End-to-end literal readback of uni:val:addresses. The only graph
inputs are the original guest and the independent ordinary embeddings
of its constructed filtration levels. The name graph is fixed by U and P. -/
theorem closed_filtration_readback
    (G : SimpleGraph V) (κ k p : Cardinal.{u}) (hκ : κ.IsSingular)
    (hk : k < κ) (hk0 : ℵ₀ ≤ k) (hkp : k = Order.succ p)
    (hV : Cardinal.mk V ≤ κ) (hd : ∀ x, valency G x < κ)
    (P : AddressPools (entryScale (κ := κ) (k := k)))
    (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType)
    (coord : ∀ i, G.induce (filteredLevel (graphEnumeration G κ hV) (entryScale i)) ↪g U i) :
    ∃ f : G ↪g nameGraph P U κ,
      ∀ x, (f x).2.label.value = valency G x ∧
        entryScale (f x).1 = firstEntry (graphEnumeration G κ hV) k x := by
  let F := filtrationReadbackInput G κ k p hκ hk hk0 hkp hV hd U coord
  refine ⟨F.nameEmbedding P entryScale_injective,fun x => ⟨F.nameOf_label P x,?_⟩⟩
  exact entryScale_entryOf _ hκ.isSuccLimit hk hk0 hkp x

/-- End-to-end first selection for the fixed tuple of ordinary graphs.
Hypothesis hBank is a product budget, not an assumption about graph
closure or exact ambient valencies. -/
theorem closed_filtration_first_thinning
    (κ k p q : Cardinal.{u}) (hκ : κ.IsSingular)
    (hk : k < κ) (hk0 : ℵ₀ ≤ k) (hkp : k = Order.succ p)
    (P : AddressPools (entryScale (κ := κ) (k := k)))
    (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType)
    (hBank : IndependentMenuCover (VertexName P κ) entryScale q) :
    ∃ T : Set (NameMenu P κ), Cardinal.mk T ≤ q ∧
      ∀ (W : Type u) (G : SimpleGraph W) (hW : Cardinal.mk W ≤ κ)
        (_hd : ∀ x, valency G x < κ)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G κ hW) (entryScale i)) ↪g U i),
        ∃ A ∈ T, ∃ f : G ↪g selectedNameGraph P U A,
          ∀ x, (f x).val.2.label.value = valency G x := by
  obtain ⟨T,hT,h⟩ := address_bank_first_thinning P U κ q entryScale_injective hBank
  exact ⟨T,hT,fun W G hW hd coord =>
    h W G (filtrationReadbackInput G κ k p hκ hk hk0 hkp hW hd U coord)⟩

#print axioms closed_filtration_readback
#print axioms closed_filtration_first_thinning

end IU.ValencyUpper

