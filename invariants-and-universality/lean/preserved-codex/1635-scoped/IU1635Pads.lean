import IU1635Source
/-! Sh:175a 1.16(c,e). Bound all original-owner intersections and
earlier same-source candidates on one preparation strengthening. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
namespace Script
variable (s : Script g)

theorem owner_le (h : ν.IsRegular) (i : T) (z : V) :
    s.owner i z ≤ mem (check (L z)) (printedSuccessorRoster h.aleph0_le (s.M i)) := by
  simp only [printedSuccessorRoster,mem,idx,weight,item,top_inf_eq]
  apply iSup_le
  rintro ⟨e,j,hj⟩
  apply le_iSup_of_le j
  have he : e = printedBlockNext h.aleph0_le j := by
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (hj.trans (printedBlockNext_ord h.aleph0_le j).symm)
  change printedHeightTest (s.M i) e z ≤ _
  rw [he,printedHeightTest,beq_symm]

theorem earlier_point (h : ν.IsRegular) (i : T) (x z : V) (p : P)
    (hp : condition p ≤ printedAllowedValue (s.M i) x (check (L z))) :
    ∃ q ≤ p, ∃ S : Set V, #S < ν ∧ ∀ y < z, y ∉ S →
      condition q ≤ (printedAllowedValue (s.M i) x (check (L y)))ᶜ := by
  rw [← printedWindowKey_all h.aleph0_le] at hp
  obtain ⟨r,hr,k,hk⟩ := condition_choose hp
  obtain ⟨q,hq,f,hf,hf'⟩ := printedSameBlockPast_capture h (s.M i) x k r
  obtain ⟨I,ps,hst⟩ := s.station i
  refine ⟨q,hq.trans hr,range f,hf,fun y hy hn => ?_⟩
  rw [← printedWindowKey_all h.aleph0_le,compl_iSup]
  apply le_iInf
  intro j
  rw [condition_le_iff]
  apply (lower_mem_hnot _ _).mpr
  intro w hw hw'
  have hj := (condition_le_iff _ _).mpr hw'
  have hjk := printedCheckedTargets_earlier_slot h.aleph0_le (s.M i) hst x w hj
    ((condition_mono (hw.trans hq)).trans hk) hy
  let u : Iio k := ⟨j,hjk⟩
  have he := (le_inf (hj.trans inf_le_right) ((condition_mono hw).trans (hf' u))).trans (beq_trans _ _ _)
  rw [check_beq] at he
  by_cases heq : PSet.Equiv (L y) (L (f u))
  · exact hn ⟨u,(ordLabel_inj _ _ _ heq).symm⟩
  · exact no_bottom w (he.trans_eq (ite_eq_right heq))

theorem pads (h : ν.IsRegular) (a : g.Full) :
    ∃ q ≤ a.val.1, ∃ S : Set V, #S < ν ∧
    (∀ u ∈ a.val.2.entries, u.2.targetVertex ∈ S) ∧
    (∀ i ∈ Prod.fst '' a.val.2.entries, ∀ j ∈ Prod.fst '' a.val.2.entries, i ≠ j →
      ∀ z : V, z ∉ S → condition q ≤ (s.owner i z ⊓ s.owner j z)ᶜ) ∧
    (∀ i x z, (i,.image x z) ∈ a.val.2.entries →
      ∀ y < z, y ∉ S → condition q ≤ (printedAllowedValue (s.M i) x (check (L y)))ᶜ) := by
  let I := Prod.fst '' a.val.2.entries
  let e : I ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  have hi : #I < ν := mk_image_le.trans_lt a.val.2.small
  let W (i : I) := printedSuccessorRoster h.aleph0_le (s.M i.val)
  have hw (i : I) : sub (W i) (stationaryRowName (e i)) = ⊤ := by
    obtain ⟨J,ps,hst⟩ := s.station i.val
    exact printedSuccessorRoster_owned h.aleph0_le _ hst
  obtain ⟨r,hr,U,hu,ho⟩ := printed_active_owner_marks h I hi e W hw a.val.1
  let J := {t : T × V × V // (t.1,ExactAtom.image t.2.1 t.2.2) ∈ a.val.2.entries}
  let code (j : J) : a.val.2.entries := ⟨(j.val.1,.image j.val.2.1 j.val.2.2),j.property⟩
  have hj : #J < ν := by
    refine (mk_le_of_injective (f := code) ?_).trans_lt a.val.2.small
    rintro ⟨⟨i,x,z⟩,_⟩ ⟨⟨j,y,w⟩,_⟩ he
    apply Subtype.ext
    simpa only [code,Subtype.mk.injEq,Prod.mk.injEq,ExactAtom.image.injEq] using he
  let D (j : J) (p : Iic r) := ∃ S : Set V, #S < ν ∧ ∀ y < j.val.2.2, y ∉ S →
    condition p.val ≤ (printedAllowedValue (s.M j.val.1) j.val.2.1 (check (L y)))ᶜ
  have hd (j : J) (p : Iic r) : ∃ q ≤ p, D j q := by
    obtain ⟨q,hq,hq'⟩ := s.earlier_point h j.val.1 j.val.2.1 j.val.2.2 p.val
      ((condition_mono (p.property.trans hr)).trans (s.allowed (p := a) j.property).2)
    exact ⟨⟨q,hq.trans p.property⟩,hq,hq'⟩
  obtain ⟨q,_,hq⟩ := meet_small_dense (ShelahDensity.below_closed (coherent_rows_closed_short h) r)
    hj D hd (fun _ b c hle ⟨S,hS,hS'⟩ =>
      ⟨S,hS,fun y hy hny => (condition_mono (show c.val ≤ b.val from hle)).trans (hS' y hy hny)⟩) ⟨r,show r ≤ r from le_rfl⟩
  choose Y hY hY' using hq
  let Z := (fun u : T × Atom => u.2.targetVertex) '' a.val.2.entries
  refine ⟨q.val,q.property.trans hr,Z ∪ (U ∪ ⋃ j, Y j),?_,fun _ h => Or.inl (mem_image_of_mem _ h),?_,?_⟩
  · exact (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le (mk_image_le.trans_lt a.val.2.small)
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le hu
        ((card_iUnion_lt_iff_forall_of_isRegular h hj).mpr hY))))
  · intro i hi j hj ne z hz
    exact (condition_mono q.property).trans ((ho ⟨i,hi⟩ ⟨j,hj⟩
      (fun he => ne (congrArg Subtype.val he)) z (fun h => hz (Or.inr (Or.inl h)))).trans
      (compl_le_compl (inf_le_inf (s.owner_le h i z) (s.owner_le h j z))))
  · intro i x z he y hy hn
    let j : J := ⟨(i,x,z),he⟩
    exact hY' j y hy (fun he => hn (Or.inr (Or.inr (mem_iUnion.mpr ⟨j,he⟩))))

end Script
end Gates
end IU1635
