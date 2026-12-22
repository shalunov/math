module

public import FiniteLadderBottomHosts

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

/-- The printed finite-ladder large-continuum upper, at unrestricted request
budget ρ=κ. For each fixed tuple of ordinary hosts, choose at most
E_θ(κ,κ) hosts, with size at most κ, strict degree cap and induced
embeddings preserving their actual ambient valencies. No b^θ=b assumption,
no independent product of second selections and no Wρ correction. -/
theorem fixed_ordinary_tuple_large_continuum_upper
    (α : Ordinal.{u}) (θ k p q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hLarge : ℵ_ α < (2 : Cardinal.{u}) ^ θ)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ θ)
    (hGlobal : GlobalSubsetCover Z (ℵ_ α) (ℵ_ α) q)
    (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i),
        E.Covers G := by
  have hω : ℵ₀ ≤ θ := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hRank := (mk_degreeCode_aleph_le α).trans hθ
  let S := SuccessorEntry (ℵ_ α) k
  let b := entryScale (κ := ℵ_ α) (k := k)
  let P := (finiteLadderAddressPools hω hθk.le hSup).val
  have hNames (j : S) : Cardinal.mk (VertexName P (ℵ_ α) j) ≤ b j :=
    mk_vertexName_le_finite_ladder P j hω hθk.le hSup hRank
      (fun a h => (finiteLadderAddressPools hω hθk.le hSup).property a j h)
  let A : NameMenu P (ℵ_ α) := fun j => ⟨Set.univ,Cardinal.mk_univ.trans_le (hNames j)⟩
  let D := firstThinnedLabels P U A hθk hk
  let i (z : selectedNames P A) : S := z.val.1
  have he (z : selectedNames P A) : D.entry z = b (i z) := rfl
  have hI := successorEntry_mk_le α θ k hθ
  have hθb (j : S) : θ ≤ b j := hθk.le.trans j.property.1
  have hbκ (j : S) : b j < ℵ_ α := j.val.value_lt
  have hN (j : S) : Cardinal.mk {z : selectedNames P A | D.entry z ≤ b j} ≤ b j :=
    mk_selected_through_le P A (hω.trans (hθb j)) (hI.trans (hθb j))
  have hBottom (j : S) : Cardinal.mk (ExactBottomPool D (b j)) ≤ (2 : Cardinal.{u}) ^ θ :=
    finiteLadder_bottom_pool_le D (b j) hω (hN j) ((hbκ j).trans hLarge).le
  have hMenu := large_continuum_independent_menus (ℵ_ α) θ k q hκ hk hω hθk.le
    hSup hLarge Z hZ (fun j => ExactBottomPool D (b j)) hBottom hGlobal
  obtain ⟨E,hAll⟩ := large_finite_bottom_bank D i b he q hω hI entryScale_injective hθb hbκ hN hSup hMenu
  refine ⟨E,fun V G hV hd coord => ?_⟩
  let F := filtrationReadbackInput G (ℵ_ α) k p hκ hk (hω.trans hθk.le) hkp hV hd U coord
  have hA : ∀ j, (F.requiredNames j).val ⊆ (A j).val := fun j => Set.subset_univ _
  let f : G ↪g D.graph := F.embedInSelected entryScale_injective A hA
  have hLabel : ∀ x, D.label (f x) = valency G x :=
    F.embedInSelected_label entryScale_injective A hA
  have hEdge : GuestEdgeGuard D f := by
    intro x y hxy hlt
    have hx : D.graph.Adj (f x) (f y) := f.map_adj_iff.mpr hxy
    have hj : (nameGraph P U (ℵ_ α)).Adj (f x).val (f y).val := hx
    rcases hj with ⟨he',_⟩ | ⟨_,hd,_⟩ | ⟨h',_,_⟩
    · exact False.elim (hlt.ne (congrArg entryScale he'))
    · exact hd
    · exact False.elim (hlt.not_ge h'.le)
  have hGuest (j : S) : Cardinal.mk {x : V // i (f x) = j} ≤ b j := by
    let g (x : {x : V // i (f x) = j}) : F.layer j :=
      ⟨x.val,F.layer_mono ((congrArg entryScale x.property).le) (F.entry_mem x.val)⟩
    exact (Cardinal.mk_le_of_injective (f := g) (fun _ _ h =>
      Subtype.ext (congrArg (fun x : F.layer j => x.val) h))).trans (F.layer_size j)
  exact hAll V G f hLabel hEdge hGuest

end
#print axioms fixed_ordinary_tuple_large_continuum_upper
end IU.ValencyUpper

