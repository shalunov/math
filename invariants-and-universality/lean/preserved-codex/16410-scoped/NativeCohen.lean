import FixedCardinal
import IU1637Cohen

/-!
§16.4.10. The ground-side forcing calculation on the original finite partial
functions of §16.3.7. Every Boolean-valued real in the regular-open completion
has a nice name. The bound counts those names in the ground universe.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup

open Cardinal Order IU1637Cohen EastonGround SparseNames

abbrev FixedAdd := AddPoset ℵ₀ fixedK.{u}

theorem fixedAdd_ccc :
    DeltaCount.ChainCondition ℵ₁ (@Compatible FixedAdd.{u} _) := by
  rw [← succ_aleph0]
  exact chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le

theorem fixedAdd_card : #FixedAdd.{u} = fixedK.{u} := by
  classical
  let X := Carrier fixedK.{u} × Carrier (ℵ₀ : Cardinal.{u})
  have hX : #X = fixedK.{u} := by
    simp only [X, Carrier, mk_prod, lift_id, mk_ord_toType]
    exact Cardinal.mul_eq_left fixedK_singular.aleph0_le fixedK_singular.aleph0_le aleph0_pos.ne'
  have hB : #(X × Bool) = fixedK.{u} := by
    simp only [mk_prod, hX, Cardinal.lift_uzero, mk_bool, lift_ofNat]
    exact Cardinal.mul_eq_left fixedK_singular.aleph0_le
      ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans
        fixedK_singular.aleph0_le) two_ne_zero
  apply le_antisymm
  · have hfin (p : FixedAdd.{u}) : p.graph.Finite := by
      have hinj : Set.InjOn Prod.fst p.graph := by
        rintro ⟨x, b⟩ hb ⟨y, c⟩ hc e
        change x = y at e
        subst y
        exact Prod.ext rfl (p.functional hb hc)
      apply Set.finite_coe_iff.mp
      apply lt_aleph0_iff_finite.mp
      rw [← mk_image_eq_of_injOn _ _ hinj]
      exact p.small
    let code (p : FixedAdd.{u}) := (hfin p).toFinset
    have hinj : Function.Injective code := by
      intro p q e
      apply graph_ext
      simpa [code] using congrArg (fun s : Finset (X × Bool) => (s : Set (X × Bool))) e
    let : Infinite (X × Bool) := infinite_iff.mpr (fixedK_singular.aleph0_le.trans hB.ge)
    exact (mk_le_of_injective hinj).trans_eq ((mk_finset_of_infinite _).trans hB)
  · let empty : FixedAdd.{u} := blank le_rfl
    have fresh (x : X) : x ∉ dom empty := by simp [dom, empty, blank]
    let single (x : X) := put le_rfl empty x (fresh x) true
    refine hX.ge.trans (mk_le_of_injective (f := single) ?_)
    intro x y e
    have hb : (x, true) ∈ (single y).graph := by rw [← e]; exact put_bit _ _ _ _ _
    simpa [single, put, empty, blank] using hb

abbrev FixedAntichain :=
  {A : Set FixedAdd.{u} // A.Pairwise (fun p q => ¬ Compatible p q)}

abbrev NiceReal := Carrier (ℵ₀ : Cardinal.{u}) → FixedAntichain.{u}

theorem fixedAntichain_card_le (h : GCH.{u}) : #FixedAntichain.{u} ≤ fixedK.{u} := by
  have hs : IsStrongPrelimit #FixedAdd.{u} := by
    rw [fixedAdd_card]
    exact (fixedK_strongLimit h).isStrongPrelimit
  refine le_trans ?_ ((mk_subset_mk_lt_cof hs).trans fixedAdd_card).le
  apply mk_subtype_le_of_subset
  intro A hA
  rw [fixedAdd_card, fixedK_cof]
  exact fixedAdd_ccc A (fun _ hp _ hq => hA hp hq)

theorem niceReal_card_le (h : GCH.{u}) : #NiceReal.{u} ≤ fixedK.{u} := by
  simp only [NiceReal, Carrier, mk_arrow, lift_id, mk_ord_toType]
  exact (power_le_power_right (fixedAntichain_card_le h)).trans_eq (fixedK_sequence h)

/-- A single truth value is a join of a countable antichain of conditions. -/
theorem fixedAdd_decide (b : PosetRO FixedAdd.{u}) :
    ∃ a : FixedAntichain.{u}, (⨆ p : a.val, condition p.val) = b := by
  classical
  let dec (p : FixedAdd.{u}) := p ∈ roSet b ∨ p ∈ roSet bᶜ
  have hd : DenseBelow dec := by
    intro p
    by_cases h : ∃ q ≤ p, q ∈ roSet b
    · obtain ⟨q, hq, hmem⟩ := h
      exact ⟨q, hq, Or.inl hmem⟩
    · exact ⟨p, le_rfl, Or.inr ((lower_mem_hnot _ _).2 fun q hq hmem => h ⟨q, hq, hmem⟩)⟩
  obtain ⟨C, hC, ha, hmeet⟩ := exists_deciding_antichain dec hd
  let a : FixedAntichain.{u} := ⟨C ∩ roSet b, ha.mono Set.inter_subset_left⟩
  refine ⟨a, le_antisymm (iSup_le fun p => (condition_le_iff _ _).2 p.property.2) ?_⟩
  intro p hp
  apply (roSet_iSup _ p).2
  intro q hq
  obtain ⟨d, hd, r, hrq, hrd⟩ := hmeet q
  rcases hC d hd with hb | hb
  · exact ⟨r, hrq, ⟨d, hd, hb⟩, (condition_le_iff _ _).1 (condition_mono hrd)⟩
  · have hr := (b : LowerSet FixedAdd.{u}).lower (hrq.trans hq) hp
    exact ((lower_mem_hnot _ _).1 hb r hrd hr).elim

abbrev BooleanReal := Carrier (ℵ₀ : Cardinal.{u}) → PosetRO FixedAdd.{u}

noncomputable def readNiceReal (f : NiceReal.{u}) : BooleanReal.{u} :=
  fun n => ⨆ p : (f n).val, condition p.val

theorem readNiceReal_surjective : Function.Surjective readNiceReal.{u} := by
  intro r
  choose a ha using fun n => fixedAdd_decide (r n)
  exact ⟨a, funext ha⟩

theorem booleanReal_card_le (h : GCH.{u}) : #BooleanReal.{u} ≤ fixedK.{u} :=
  (mk_le_of_surjective readNiceReal_surjective).trans (niceReal_card_le h)

noncomputable def cohenColumn (i : Carrier fixedK.{u}) : BooleanReal.{u} :=
  fun n => bit ℵ₀ (i, n)

/-- Distinct columns differ with Boolean value one. Indeed every condition
has an extension setting the two bits of one row to true and false. -/
theorem cohen_columns_separated {i j : Carrier fixedK.{u}} (h : i ≠ j) :
    (⨆ n, cohenColumn i n ⊓ (cohenColumn j n)ᶜ) = ⊤ := by
  apply top_unique
  intro p _
  apply (roSet_iSup _ p).2
  intro q _
  obtain ⟨n, hn⟩ : ∃ n, n ∉ Prod.snd '' dom q := by
    by_contra! hn
    have hs : (Set.univ : Set (Carrier (ℵ₀ : Cardinal.{u}))) ⊆ Prod.snd '' dom q :=
      fun n _ => hn n
    have hs' := (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt q.small)
    rw [mk_univ, Carrier, mk_ord_toType] at hs'
    exact (lt_irrefl _) hs'
  have hi : (i, n) ∉ dom q := fun he => hn ⟨(i, n), he, rfl⟩
  let q' := put le_rfl q (i, n) hi true
  have hj : (j, n) ∉ dom q' := by
    intro he
    obtain ⟨b, hb⟩ := mem_dom.mp he
    rcases Set.mem_insert_iff.mp hb with heq | hq
    · exact h (congrArg Prod.fst (Prod.mk.inj heq).1).symm
    · exact hn ⟨(j, n), mem_dom.mpr ⟨b, hq⟩, rfl⟩
  let r := put le_rfl q' (j, n) hj false
  have hr : r ≤ q' := put_le _ _ _ _ _
  exact ⟨r, hr.trans (put_le _ _ _ _ _), n, (condition_le_iff _ _).1
    (le_inf ((condition_mono hr).trans (bit_true (put_bit le_rfl q (i, n) hi true)))
      (bit_false (put_bit le_rfl q' (j, n) hj false)))⟩

theorem cohenColumn_injective : Function.Injective cohenColumn.{u} := by
  intro i j e
  by_contra ne
  have h := cohen_columns_separated ne
  rw [e] at h
  simp only [inf_compl_eq_bot, iSup_bot] at h
  exact roSet_bot (blank (X := Carrier fixedK.{u} × Carrier (ℵ₀ : Cardinal.{u})) le_rfl) (by rw [h]; exact roSet_top _)

theorem booleanReal_card (h : GCH.{u}) : #BooleanReal.{u} = fixedK.{u} :=
  (booleanReal_card_le h).antisymm ((mk_ord_toType fixedK).ge.trans
    (mk_le_of_injective cohenColumn_injective))


/-- Antichain codes and normalized Boolean-valued subsets have exactly
the same cardinality, even though the reading map can identify codes. -/
theorem niceReal_card (h : GCH.{u}) : #NiceReal.{u} = fixedK.{u} :=
  (niceReal_card_le h).antisymm ((booleanReal_card h).ge.trans
    (mk_le_of_surjective readNiceReal_surjective))

open EastonBV EastonBV.Name

abbrev FixedName := EastonBV.Name (PosetRO FixedAdd.{u})

noncomputable def realName (r : BooleanReal.{u}) : FixedName.{u} :=
  .sup (Carrier (ℵ₀ : Cardinal.{u})) (fun n => check (ordLabel (ℵ₀ : Cardinal.{u}).ord n)) r

theorem realName_read (r : BooleanReal.{u}) (n : Carrier (ℵ₀ : Cardinal.{u})) :
    mem (check (ordLabel (ℵ₀ : Cardinal.{u}).ord n)) (realName r) = r n :=
  ground_indicator_read (ordLabel (ℵ₀ : Cardinal.{u}).ord) (ordLabel_inj _) r n

theorem realName_sub (r : BooleanReal.{u}) :
    sub (realName r) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤ := by
  rw [check_ordPreset]
  apply top_unique
  apply le_iInf
  intro n
  apply le_himp_iff.mpr
  apply le_iSup_of_le n
  simp only [realName, item, weight, beq_refl, inf_top_eq, le_top]

/-- Uniform normalization on an arbitrary Boolean context, with no
restriction on the rank of the original name. -/
theorem niceReal_normalize (x : FixedName.{u}) :
    ∃ f : NiceReal.{u}, sub x (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) ≤ beq x (realName (readNiceReal f)) := by
  obtain ⟨f, he⟩ := readNiceReal_surjective (fun n => mem (check (ordLabel (ℵ₀ : Cardinal.{u}).ord n)) x)
  refine ⟨f, ?_⟩
  rw [he]
  have h := normalize_check_subset (ordPreset (ℵ₀ : Cardinal.{u}).ord)
    (le_refl (sub x (check (ordPreset (ℵ₀ : Cardinal.{u}).ord))))
  rw [check_ordPreset] at h ⊢
  exact h

theorem cohenName_unequal {i j : Carrier fixedK.{u}} (ne : i ≠ j) :
    beq (realName (cohenColumn i)) (realName (cohenColumn j)) = ⊥ := by
  let x := realName (cohenColumn i)
  let y := realName (cohenColumn j)
  have hs : beq x y ≤ sub x y := by rw [beq_iff]; exact inf_le_left
  apply bot_unique
  change beq x y ≤ ⊥
  rw [← inf_top_eq (beq x y), ← cohen_columns_separated ne, inf_iSup_eq]
  apply iSup_le
  intro n
  have h := mem_congr_set (z := check (ordLabel (ℵ₀ : Cardinal.{u}).ord n)) hs
  simp only [x, y, realName_read] at h
  rw [← inf_assoc]
  exact (inf_le_inf_right _ h).trans (by rw [inf_compl_eq_bot])

/-- Boolean-valued lower and upper comparisons for the continuum. Each
family consists of actual W-names. The upper comparison covers every
name in every context in which it is a subset of the checked ω. -/
theorem fixedAdd_real_comparisons (h : GCH.{u}) :
    (∃ f : Carrier fixedK.{u} → FixedName.{u},
      (∀ i, sub (f i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤) ∧
      ∀ i j, i ≠ j → beq (f i) (f j) = ⊥) ∧
    (∃ g : Carrier fixedK.{u} → FixedName.{u},
      (∀ i, sub (g i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤) ∧
      ∀ x, sub x (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) ≤ ⨆ i, beq x (g i)) := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType fixedK).trans (niceReal_card h).symm)
  refine ⟨⟨fun i => realName (cohenColumn i), fun _ => realName_sub _,
    fun _ _ ne => cohenName_unequal ne⟩,
    ⟨fun i => realName (readNiceReal (e i)), fun _ => realName_sub _, ?_⟩⟩
  intro x
  obtain ⟨f, hf⟩ := niceReal_normalize x
  obtain ⟨i, rfl⟩ := e.surjective f
  exact hf.trans (le_iSup (fun j => beq x (realName (readNiceReal (e j)))) i)

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_ccc
#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_card
#print axioms InvariantsUniversality.OmittedGroup.niceReal_card_le
#print axioms InvariantsUniversality.OmittedGroup.readNiceReal_surjective
#print axioms InvariantsUniversality.OmittedGroup.cohen_columns_separated
#print axioms InvariantsUniversality.OmittedGroup.booleanReal_card

#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_real_comparisons
