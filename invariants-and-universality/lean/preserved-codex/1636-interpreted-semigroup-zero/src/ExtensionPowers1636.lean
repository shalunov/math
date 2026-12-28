import ExtensionRoster1636

/-! Enumerate all internal subsets without repetitions. At an index
where the proposed value is already represented, fill that piece with
a fresh subset missing the entire earlier list. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1633 DeltaCount LockedRows
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {κ θ : Cardinal.{0}} {p : A}

abbrev SE (f g : Stage κ → A) := finalSameBits f g
theorem se_iff {f g : Stage κ → A} :
    p ≤ SE f g ↔ ∀ i, p ⊓ f i = p ⊓ g i := by
  simp only [SE,finalSameBits,le_iInf_iff,biimp,← ShelahActual.equivBool_context]
theorem se_rev {f g : Stage κ → A} (h : p ≤ SE f g) : p ≤ SE g f :=
  se_iff.mpr fun i => (se_iff.mp h i).symm
theorem se_trans {f g h : Stage κ → A} (a : p ≤ SE f g) (b : p ≤ SE g h) :
    p ≤ SE f h := se_iff.mpr fun i => (se_iff.mp a i).trans (se_iff.mp b i)

theorem enumerate (hp : FinalPower A κ θ) :
    ∃ s : Stage θ → Stage κ → A, (∀ x, (⨆ i, SE x (s i)) = ⊤) ∧
      ∀ i j, i ≠ j → SE (s i) (s j) = ⊥ := by
  classical
  obtain ⟨f,hf⟩ := hp.1
  let next (i : Stage θ) (past : ∀ j : Stage θ, j < i → Stage κ → A) :=
    ∃ x : Stage κ → A, (∀ j h, SE x (past j h) = ⊥) ∧
      (⨆ j : Set.Iio i, SE (f i) (past j.val j.property))ᶜ ≤ SE (f i) x
  have step (i : Stage θ) (past : ∀ j : Stage θ, j < i → Stage κ → A) : next i past := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #(Set.Iio i))
    obtain ⟨z,hz⟩ := hp.2 _ (stage_initial_small i)
      (fun a => past (e a).val (e a).property)
    let b := ⨆ j : Set.Iio i, SE (f i) (past j.val j.property)
    let x (k : Stage κ) := b ⊓ z k ⊔ bᶜ ⊓ f i k
    have h1 : b ≤ SE z x := by
      apply se_iff.mpr
      intro k
      simp only [x,inf_sup_left,inf_left_idem,← inf_assoc,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]
    have h2 : bᶜ ≤ SE (f i) x := by
      apply se_iff.mpr
      intro k
      simp only [x,inf_sup_left,inf_left_idem,← inf_assoc,compl_inf_eq_bot,bot_inf_eq,bot_sup_eq]
    refine ⟨x,fun j hj => bot_unique (IU1645.Pad.split b ?_ ?_),h2⟩
    · have hz' : SE z (past j hj) = ⊥ := by
        obtain ⟨a,ha⟩ := e.surjective ⟨j,hj⟩
        exact (congrArg (fun t : Set.Iio i => SE z (past t.val t.property)) ha).symm.trans (hz a)
      exact (se_trans (inf_le_right.trans h1) inf_le_left).trans_eq hz'
    · have hle : SE (f i) (past j hj) ≤ b :=
        le_iSup (fun t : Set.Iio i => SE (f i) (past t.val t.property)) ⟨j,hj⟩
      exact (le_inf ((se_trans (inf_le_right.trans h2) inf_le_left).trans hle)
        inf_le_right).trans inf_compl_eq_bot.le
  let s := wellFounded_lt.fix (fun i past => (step i past).choose)
  have rec' (i : Stage θ) : (∀ j : Stage θ, j < i → SE (s i) (s j) = ⊥) ∧
      (⨆ j : Set.Iio i, SE (f i) (s j.val))ᶜ ≤ SE (f i) (s i) := by
    have e := (step i (fun j _ => s j)).choose_spec
    have hi : s i = (step i (fun j _ => s j)).choose := WellFounded.fix_eq _ _ _
    exact ⟨fun j hj => by rw [hi];exact e.1 j hj,by rw [hi];exact e.2⟩
  refine ⟨s,fun x => top_unique ((hf x).ge.trans (iSup_le fun i => ?_)),?_⟩
  · let b := ⨆ j : Set.Iio i, SE (f i) (s j.val)
    refine IU1645.Pad.split b ?_
      (le_iSup_of_le i (se_trans inf_le_left (inf_le_right.trans (rec' i).2)))
    dsimp only [b]
    rw [inf_iSup_eq]
    exact iSup_le fun j => le_iSup_of_le j.val (se_trans inf_le_left inf_le_right)
  · intro i j h
    rcases lt_or_gt_of_ne h with e|e
    · exact bot_unique ((se_rev le_rfl).trans_eq ((rec' j).1 i e))
    · exact (rec' i).1 _ e

def ordSub (f : Stage κ → A) : Name A :=
  .sup (Stage κ) (fun i => check (ordLabel κ.ord i)) f
def ordBits (κ : Cardinal.{0}) (x : Name A) (i : Stage κ) :=
  mem (check (ordLabel κ.ord i)) x

theorem ordRead (f : Stage κ → A) (i : Stage κ) : ordBits κ (ordSub f) i = f i :=
  ground_indicator_read _ (ordLabel_inj _) _ _

theorem ordNorm (x : Name A) : sub x (check (ordPreset κ.ord)) ≤ beq x (ordSub (ordBits κ x)) := by
  have h := normalize_check_subset (x := x) (ordPreset κ.ord) le_rfl
  rw [check_ordPreset] at h ⊢
  exact h

theorem ordEq (f g : Stage κ → A) : beq (ordSub f) (ordSub g) = SE f g := by
  rw [beq_iff]
  change (⨅ i, f i ⇨ ordBits κ (ordSub g) i) ⊓ (⨅ i, g i ⇨ ordBits κ (ordSub f) i) = _
  simp only [ordRead,SE,finalSameBits,biimp,iInf_inf_eq]

theorem power_equip (U : Ultra A) (h : FinalPower A κ θ) :
    Equip (card U θ) (power (card U κ)) := by
  rw [card,card,ordinal,ordinal,power_obj]
  obtain ⟨s,hc,hd⟩ := enumerate h
  refine zip_equiv U (ordinal_list _) (s := fun i => ordSub (s i)) ⟨?_,?_⟩
  · intro x
    rw [power_at]
    apply le_antisymm
    · rw [← inf_top_eq (a := sub x _),← hc (ordBits κ x),inf_iSup_eq]
      exact iSup_le fun i => le_iSup_of_le i (transN (inf_le_left.trans (ordNorm x))
        (inf_le_right.trans_eq (ordEq _ _).symm))
    · refine iSup_le fun i => le_iInf fun j => le_himp_iff.mpr ?_
      have ht : sub (ordSub (s i)) (check (ordPreset κ.ord)) = ⊤ := top_unique
        (le_iInf fun a => le_himp_iff.mpr ((ordinal_list _).entry a))
      exact (sub_apply (subN le_rfl) j).trans ((top_inf_eq _).ge.trans (mem_congr_set ht.ge))
  · intro i j he;rw [ordEq];exact hd _ _ he
end IU.Model1636.Extension
