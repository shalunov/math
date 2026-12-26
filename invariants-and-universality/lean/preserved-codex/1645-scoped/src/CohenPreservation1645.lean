import CohenSupport1645

/-! §16.4.5. Exclude all collapsing graphs and drops of cofinality.
The domain ordinal and the graph may both be arbitrary W-names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal Set IU1631 IU1637Cohen EastonGround EastonBV EastonBV.Name
universe u
variable {κ : Cardinal.{u}}

/-- Specialize the domain on one positive piece, then bound every
value there by a single ground set. -/
private theorem noShortGraph (a : Ordinal.{u}) (μ : Cardinal.{u})
    (R : Name (CohenBA κ) → Name (CohenBA κ) → CohenBA κ)
    (hR : ∀ G x y, beq x y ⊓ R x G ≤ R y G)
    (hb : ∀ (d : Ordinal.{u}) (G : Name (CohenBA κ)) (q : Add κ) (S : Set a.ToType),
      condition q ≤ R (check (ordPreset d)) G →
      (∀ r ≤ q, ∀ i x, condition r ≤ checkedGraphRead d a G i x → x ∈ S) → μ ≤ #S) :
    allNameSome (check (ordPreset μ.ord)) (fun J => ⨆ G : Name (CohenBA κ),
      SetFormula.bankFunctionTruth (check (ordPreset a)) J G ⊓ R J G) = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro J
  rw [checkedRoster_mem,iSup_inf_eq]
  apply iSup_le
  intro j
  rw [inf_iSup_eq]
  apply iSup_le
  intro G
  let d := j.toOrd.val
  let A : Name (CohenBA κ) := check (ordPreset a)
  let D : Name (CohenBA κ) := check (ordPreset d)
  refine (le_inf ((inf_le_inf_left _ inf_le_left).trans (functionalGraph_domain_congr A G J D))
    ((inf_le_inf_left _ inf_le_right).trans (hR G J D))).trans ?_
  by_contra hn
  obtain ⟨p,hp⟩ := addCondition (fun e => hn e.le)
  have hd := checkedGraphRead_disjoint d a G (condition p) (hp.trans inf_le_left)
  obtain ⟨q,hq,S,hS,hs⟩ := addSupport p
    (fun i x => condition p ⊓ checkedGraphRead d a G i x) hd
  have hle := hb d G q S ((condition_mono hq).trans (hp.trans inf_le_right))
    (fun r hr i x hx => hs r hr i x (le_inf (condition_mono (hr.trans hq)) hx))
  exact (lt_ord.mp j.toOrd.property).not_ge (hle.trans (hS.trans_eq (mk_toType d)))

theorem addCardinals (κ μ : Cardinal.{u}) : (cardinalCollapseTruth μ : CohenBA κ) = ⊥ := by
  let A : Name (CohenBA κ) := check (ordPreset μ.ord)
  refine noShortGraph μ.ord μ (SetFormula.bankCoverageTruth A)
    (coversGraph_domain_congr A) ?_
  intro d G q S hq hs
  have ht (x : Color μ) : x ∈ S := by
    let X : Name (CohenBA κ) := check (ordLabel μ.ord x)
    have h := hq.trans (iInf_le _ X)
    rw [show mem X A = ⊤ from checkedRoster_mem_at μ.ord x,top_himp] at h
    change condition q ≤ allNameSome (check (ordPreset d)) (fun i => mem (pair i X) G) at h
    rw [allNameSome_checkOrdinal _ _ (predicate_graph G X)] at h
    obtain ⟨r,hr,i,hi⟩ := condition_choose h
    exact hs r hr i x hi
  exact (mk_ord_toType μ).symm.trans_le
    (mk_le_of_injective (f := fun x : Color μ => (⟨x,ht x⟩ : S))
      (fun _ _ h => congrArg Subtype.val h))

theorem addCofinalities (κ : Cardinal.{u}) (a : Ordinal.{u}) :
    (ordinalCofinalityDropTruth a : CohenBA κ) = ⊥ := by
  let A : Name (CohenBA κ) := check (ordPreset a)
  refine noShortGraph a a.cof (cofinalGraphTruth A) (cofinalGraph_domain_congr A) ?_
  intro d G q S hq hs
  change condition q ≤ cofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G at hq
  rw [checkedCofinalGraphTruth] at hq
  rw [← Ordinal.cof_toType]
  apply Order.cof_le
  intro b
  obtain ⟨r,hr,i,hi⟩ := condition_choose (hq.trans (iInf_le _ b))
  obtain ⟨t,ht,x,hx⟩ := condition_choose hi
  exact ⟨x.val,hs t (ht.trans hr) i x.val hx,x.property.le⟩

end IU1645
end

#print axioms IU1645.addCardinals
#print axioms IU1645.addCofinalities
