import IU1636Bind

/-! Internal countable reduction, cofinalities and restriction of clubs. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
open EastonBV EastonBV.Name IU.Root.Ch17.JointGroups LockedRows
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

/-- Right adjoint of the complete embedding of the first stage. -/
def push (b : D) : B := ⨆ a : {a : B // pull F e a ≤ b}, a.val

theorem adjoint {a : B} {b : D} : pull F e a ≤ b ↔ a ≤ push b := by
  refine ⟨fun h => le_iSup_of_le (⟨a,h⟩ : {a : B // pull F e a ≤ b}) le_rfl, fun h => ?_⟩
  refine (pull_order.mpr h).trans ?_
  rw [push,pull_iSup]
  exact iSup_le fun a => a.property

theorem narrow_union {I : Type} (hc : SparseSpectrum.ClosedBelow nu P)
    (p : P) (f : I → D) (ht : (⨆ i, f i) = ⊤) :
    ∃ q ≤ p, ∃ s : Set I, s.Countable ∧ pull F e (condition q) ≤ ⨆ i : s, f i.val := by
  have hd (r : Pair F e) (_ : condition r ≤ ⊤) :
      ∃ t ≤ r, ∃ i, condition t ≤ f i :=
    condition_choose (le_top.trans_eq ht.symm)
  obtain ⟨q,hq,s,hs,hu,h⟩ := narrow hc p ⊤ _ hd
  choose a ha using fun r : s => (hu r r.property).2
  rw [inf_top_eq] at h
  have : Countable s := hs.to_subtype
  refine ⟨q,hq,range a,Set.countable_range a,h.trans ?_⟩
  exact iSup_le fun r => le_iSup_of_le ⟨a r,mem_range_self _⟩ (ha r)

theorem window {I : Type} {κ : Cardinal.{0}} (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (hc : SparseSpectrum.ClosedBelow nu P) (p : P)
    (f : I → D) (ht : (⨆ i, f i) = ⊤) (a : I → Stage κ) :
    ∃ q ≤ p, ∃ z, pull F e (condition q) ≤ ⨆ i : {i // a i ≤ z}, f i.val := by
  obtain ⟨q,hq,s,hs,h⟩ := narrow_union hc p f ht
  have hsm : #(a '' s) < Order.cof (Stage κ) :=
    (le_aleph0_iff_set_countable.mpr (hs.image _)).trans_lt (hu.trans_eq (stage_cof hr).symm)
  obtain ⟨z,hz⟩ : BddAbove (a '' s) :=
    BddAbove.of_not_isCofinal fun h' => hsm.not_ge (cof_le h')
  refine ⟨q,hq,z,h.trans (iSup_le fun i => ?_)⟩
  exact le_iSup_of_le ⟨i.val,hz (mem_image_of_mem _ i.property)⟩ le_rfl

theorem transfer_protects {κ ρ : Cardinal.{0}} (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (hc : SparseSpectrum.ClosedBelow nu P) (hp : Protects P (Stage κ) ρ) :
    Protects (Pair F e) (Stage κ) ρ := by
  intro J hj f ht hd
  let U (j : J) (z : Stage κ) := push (⨆ x : Iic z, f j x.val)
  have hU (j : J) : (⨆ z, U j z) = ⊤ := by
    refine top_unique (dense_le fun p _ => ?_)
    obtain ⟨q,hq,z,h⟩ := window hr hu hc p (f j) (ht j) id
    exact ⟨q,hq,le_iSup_of_le z (adjoint.mp h)⟩
  apply bot_unique
  refine by_principal fun r h => ?_
  obtain ⟨q,hq,z,hz⟩ := joint_witness_bound hp hj U r.base hU
  have hbound (j : J) : pull F e (condition q) ≤ ⨆ x : Iic z, f j x.val := by
    refine adjoint.mpr ((hz j).trans (iSup_le fun v => adjoint.mp ?_))
    refine (adjoint.mpr (le_refl (U j v.val))).trans (iSup_le fun x => ?_)
    exact le_iSup_of_le ⟨x.val,(mem_Iic.mp x.property).trans (mem_Iic.mp v.property)⟩ le_rfl
  have hm : r.move hq ≤ r := ⟨hq,le_rfl⟩
  have htop := ((condition_mono hm).trans h).trans (iInf_le _ z)
  obtain ⟨s,hs,j,hj'⟩ := condition_choose htop
  obtain ⟨t,hts,x,hx⟩ := condition_choose hj'
  have hq' : condition t ≤ pull F e (condition q) :=
    (pull_iff _ _).mpr (condition_mono (Pair.fst (hts.trans hs)))
  have hd' : Disjoint (f j x.val) (⨆ y : Iic z, f j y.val) :=
    disjoint_iSup_iff.mpr fun y => hd _ _ _ (ne_of_gt (y.property.trans_lt x.property))
  exact (positive t (bot_unique ((le_inf hx (hq'.trans (hbound j))).trans
    (disjoint_iff_inf_le.mp hd')))).elim

theorem preserve [Nonempty P] (hc : SparseSpectrum.ClosedBelow nu P)
    (h : IU1635.RegularProtection P) : IU1635.Preserves (Pair F e) := by
  apply IU1635.RegularProtection.preserves
  intro ρ ψ hr hρ
  rcases hr.aleph0_le.eq_or_lt with he|hl
  · have hfin : SparseSpectrum.ClosedBelow ℵ₀ (Pair F e) := by
      intro o ho f hf
      have : Finite o.ToType := lt_aleph0_iff_finite.mp ((mk_toType o).trans_lt ho)
      cases isEmpty_or_nonempty o.ToType with
      | inl h₀ => exact ⟨Classical.arbitrary _,fun i => isEmptyElim i⟩
      | inr h₁ =>
        let := Fintype.ofFinite o.ToType
        exact ⟨f (Finset.univ.max' Finset.univ_nonempty),fun j => hf (Finset.le_max' _ _ (Finset.mem_univ _))⟩
    exact Protects.of_closedBelow hr hρ (hρ.trans_eq he.symm) hfin
  · exact transfer_protects hr hl hc (h hr hρ)
end IU.Model1636.Steps
