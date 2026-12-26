import IU1635Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)

variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

theorem RegularProtection.cofinal (h : RegularProtection P) (a : Ordinal.{u})
    (ha : IsSuccLimit a) {ρ : Cardinal.{u}} (hρ : ρ < a.cof) :
    Protects P a.ToType ρ := by
  obtain ⟨s,hs,he⟩ := Ordinal.exists_ord_cof_eq a.ToType
  rw [cof_toType] at he
  have hr := isRegular_cof ha
  have h' : Protects P (typeLT s).ToType ρ := by
    rw [he]
    exact h hr hρ
  let e : (typeLT s).ToType ≃o s := Ordinal.ToType.mk.symm.trans (OrderIso.ofRelIsoLT (Ordinal.enum (α := s) (· < ·)))
  have hi (x : a.ToType) : ∃ i, x ≤ (e i).val := by
    obtain ⟨y,hy,hxy⟩ := hs x
    exact ⟨e.symm ⟨y,hy⟩, by rw [e.apply_symm_apply]; exact hxy⟩
  choose f hf using hi
  intro J hj G ht hd
  let W (j : J) (i : (typeLT s).ToType) := ⨆ x : {x // f x = i}, G j x.val
  have hw (j : J) (i k : (typeLT s).ToType) (hne : i ≠ k) : Disjoint (W j i) (W j k) := by
    refine iSup_disjoint_iff.2 fun x => disjoint_iSup_iff.2 fun y => hd _ _ _ ?_
    exact fun hxy => hne (x.property.symm.trans ((congrArg f hxy).trans y.property))
  have hw' (j : J) : (⨆ i, W j i) = ⊤ := by
    apply top_unique
    rw [← ht j]
    exact iSup_le fun x => le_iSup_of_le (f x) (le_iSup_of_le ⟨x,rfl⟩ le_rfl)
  refine bot_unique (le_trans ?_ (h' J hj W hw' hw).le)
  apply le_iInf
  intro i
  refine (iInf_le _ (e i).val).trans (iSup_mono fun j => iSup_le fun x => ?_)
  have hlt : i < f x.val := e.lt_iff_lt.mp ((mem_Ioi.1 x.property).trans_le (hf x.val))
  exact le_iSup_of_le ⟨_,hlt⟩ (le_iSup_of_le ⟨x.val,rfl⟩ le_rfl)

theorem RegularProtection.preserves (h : RegularProtection P) : Preserves P := by
  constructor
  · intro κ hκ
    unfold cardinalCollapseTruth
    rw [allNameSome_checkOrdinal]
    · apply bot_unique
      exact iSup_le fun i => iSup_le fun G =>
        (noInfiniteCardinalCollapse_of_regularCofinalGraph h hκ i.toOrd.property G).le
    · intro x y
      rw [inf_iSup_eq]
      exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr _ G)
        (coversGraph_domain_congr _ G) x y
  · intro a
    unfold ordinalCofinalityDropTruth
    rw [allNameSome_checkOrdinal]
    · apply bot_unique
      refine iSup_le fun i => iSup_le fun G => ?_
      let d := i.toOrd.val
      have hd : #d.ToType < a.cof := (mk_toType d).trans_lt (lt_ord.mp i.toOrd.property)
      have hn : Nonempty a.ToType :=
        not_isEmpty_iff.mp fun he => by
          rw [isEmpty_toType_iff.mp he,cof_zero] at hd
          exact hd.not_ge zero_le
      by_cases ha : IsSuccLimit a
      · exact ((h.cofinal a ha hd).actualCofinalGraph le_rfl (Classical.choice hn) G).le
      · have he : IsEmpty d.ToType := mk_eq_zero_iff.mp (Cardinal.lt_one_iff.mp
          (hd.trans_le (le_of_not_gt (mt Ordinal.one_lt_cof_iff.mp ha))))
        refine inf_le_right.trans ?_
        rw [ordLabel,checkedCofinalGraphTruth]
        exact (iInf_le _ (Classical.choice hn)).trans (iSup_le fun j => (he.false j).elim)
    · intro x y
      rw [inf_iSup_eq]
      exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr _ G)
        (cofinalGraph_domain_congr _ G) x y

theorem prep_preserves {Λ θ ν : Cardinal.{u}} (h : Hyp Λ θ ν) :
    Preserves (Q Λ θ ν) := RegularProtection.preserves (prep_protects h)

end IU1635
