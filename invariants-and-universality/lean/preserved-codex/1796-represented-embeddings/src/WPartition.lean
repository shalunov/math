import ActualSecondSignedDTwo
import Cohen

/-!
# Boolean partitions and ordinal-valued names

This proves the partition hypothesis and the identification in the
first sentence of the proof of Exact transfer (lines 3133–3148).
Names are the public inductive Boolean-valued presets, with no rank
restriction. The quotient uses full Boolean equality.
-/

namespace FixedCardinal.Cohen

open Cardinal EastonBV EastonBV.Name

universe u

noncomputable section

section Mixing

variable {B I : Type u} [CompleteBooleanAlgebra B]

/-- Mix arbitrary names by attaching a branch weight to every child
of the corresponding name. -/
def mix (b : I → B) (x : I → Name B) : Name B :=
  .sup (Σ i, (x i).idx) (fun p => (x p.1).item p.2)
    (fun p => b p.1 ⊓ (x p.1).weight p.2)

theorem mem_mix (b : I → B) (x : I → Name B) (z : Name B) :
    mem z (mix b x) = ⨆ i, b i ⊓ mem z (x i) := by
  change (⨆ p : Σ i, (x i).idx,
    (b p.1 ⊓ (x p.1).weight p.2) ⊓ beq z ((x p.1).item p.2)) = _
  rw [iSup_sigma]
  simp only [mem, inf_iSup_eq, inf_assoc]

/-- On each piece, the mixture equals the name used there. No
exhaustiveness is needed for this local assertion. -/
theorem mix_eq_on (b : I → B) (x : I → Name B)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j))) (i : I) :
    b i ≤ beq (mix b x) (x i) := by
  apply ext_le
  · intro z
    rw [mem_mix, inf_iSup_eq]
    apply iSup_le
    intro j
    by_cases hij : i = j
    · subst j
      exact inf_le_right.trans inf_le_right
    · rw [← inf_assoc, disjoint_iff.mp (hd hij), bot_inf_eq]
      exact bot_le
  · intro z
    rw [mem_mix]
    exact le_iSup (fun j => b j ⊓ mem z (x j)) i

end Mixing

variable {κ : Cardinal.{u}}

/-- All W-names with top membership in the checked ordinal κ. -/
abbrev LabelName (κ : Cardinal.{u}) :=
  {x : Name (Algebra κ) // mem x (check (ordPreset κ.ord)) = ⊤}

def label (i : κ.ord.ToType) : Name (Algebra κ) := check (ordLabel κ.ord i)

theorem label_ne {i j : κ.ord.ToType} (h : i ≠ j) :
    beq (label i) (label j) = ⊥ := by
  classical
  unfold label
  rw [check_beq, ite_eq_right (mt (ordLabel_inj κ.ord i j) h)]

theorem label_mem (x : Name (Algebra κ)) :
    mem x (check (ordPreset κ.ord)) = ⨆ i, beq x (label i) :=
  existsIn_check_ordPreset κ.ord (beq x)

def checkLabel (i : κ.ord.ToType) : LabelName κ :=
  ⟨label i, by
    rw [label_mem]
    exact top_unique (le_iSup_of_le i (beq_refl _).ge)⟩

theorem disjoint_read (x : Name (Algebra κ)) :
    Pairwise (fun i j => Disjoint (beq x (label i)) (beq x (label j))) := by
  intro i j h
  apply disjoint_iff_inf_le.mpr
  rw [beq_symm x (label i)]
  exact (beq_trans _ _ _).trans_eq (label_ne h)

/-- Read an arbitrary name by testing equality to each checked ordinal. -/
def toPartition (x : LabelName κ) : Partition κ κ.ord.ToType :=
  ⟨fun i => beq x.val (label i), disjoint_read x.val,
    (label_mem x.val).symm.trans x.property⟩

theorem mix_label_read (p : Partition κ κ.ord.ToType) (i : κ.ord.ToType) :
    beq (mix p.val label) (label i) = p.val i := by
  have hle := mix_eq_on p.val label p.property.1
  refine le_antisymm ?_ (hle i)
  let v := beq (mix p.val label) (label i)
  change v ≤ p.val i
  calc
    v = v ⊓ iSup p.val := by rw [p.property.2, inf_top_eq]
    _ = ⨆ j, v ⊓ p.val j := inf_iSup_eq _ _
    _ ≤ p.val i := by
      refine iSup_le fun j => ?_
      by_cases hij : i = j
      · subst j
        exact inf_le_right
      · have hd : Disjoint v (p.val j) :=
          (disjoint_read (mix p.val label) hij).mono_right (hle j)
        exact (disjoint_iff_inf_le.mp hd).trans bot_le

/-- Realize the partition by mixing the checked ordinal labels. -/
def ofPartition (p : Partition κ κ.ord.ToType) : LabelName κ :=
  ⟨mix p.val label, by
    rw [label_mem]
    simp_rw [mix_label_read]
    exact p.property.2⟩

theorem to_of_partition (p : Partition κ κ.ord.ToType) :
    toPartition (ofPartition p) = p :=
  Subtype.ext (funext (mix_label_read p))

/-- The entire equality value is the join of the common pieces. -/
theorem beq_partition (x y : LabelName κ) :
    beq x.val y.val = ⨆ i, (toPartition x).val i ⊓ (toPartition y).val i := by
  let d := beq x.val y.val
  apply le_antisymm
  · calc
      d = d ⊓ iSup (toPartition y).val := by rw [(toPartition y).property.2, inf_top_eq]
      _ = ⨆ i, d ⊓ (toPartition y).val i := inf_iSup_eq _ _
      _ ≤ _ := iSup_mono (fun i => le_inf (beq_trans _ _ (label i)) inf_le_right)
  · apply iSup_le
    intro i
    change beq x.val (label i) ⊓ beq y.val (label i) ≤ _
    rw [beq_symm y.val (label i)]
    exact beq_trans _ _ _

theorem toPartition_eq_iff (x y : LabelName κ) :
    toPartition x = toPartition y ↔ beq x.val y.val = ⊤ := by
  constructor
  · intro he
    rw [beq_partition, he]
    simp only [inf_idem]
    exact (toPartition y).property.2
  · intro he
    apply Subtype.ext
    funext i
    have hxy := beq_trans x.val y.val (label i)
    have hyx := beq_trans y.val x.val (label i)
    rw [he, top_inf_eq] at hxy
    rw [beq_symm y.val x.val, he, top_inf_eq] at hyx
    exact le_antisymm hyx hxy

/-- Equivalence of names forced equal with Boolean value top. -/
def fullEq (κ : Cardinal.{u}) : Setoid (LabelName κ) where
  r x y := beq x.val y.val = ⊤
  iseqv := {
    refl := fun x => beq_refl x.val
    symm := fun {x y} h => (beq_symm y.val x.val).trans h
    trans := fun {x y z} h g => top_unique
      ((le_inf h.ge g.ge).trans (beq_trans x.val y.val z.val)) }

/-- The quotient of all ordinal-valued names, including names of
arbitrary rank, is precisely the small type of Boolean partitions. -/
def partitionEquiv (κ : Cardinal.{u}) :
    Quotient (fullEq κ) ≃ Partition κ κ.ord.ToType where
  toFun := Quotient.lift toPartition (fun x y => (toPartition_eq_iff x y).mpr)
  invFun := fun p => Quotient.mk _ (ofPartition p)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      exact (toPartition_eq_iff (ofPartition (toPartition x)) x).mp (to_of_partition _)
  right_inv p := to_of_partition p

theorem partitions_card (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    #(Partition κ κ.ord.ToType) = κ := by
  have hi : Function.Injective (fun i : κ.ord.ToType => toPartition (checkLabel i)) := by
    intro i j he
    by_contra hij
    have ht : beq (label i) (label j) = ⊤ :=
      (toPartition_eq_iff (checkLabel i) (checkLabel j)).mp he
    exact bot_ne_top ((label_ne hij).symm.trans ht)
  exact le_antisymm (partitions_le hκ hp (mk_ord_toType κ).le)
    ((mk_ord_toType κ).symm.trans_le (mk_le_of_injective hi))

/-- Count the actual quotient, with the lift required by the universe
of the W-type. -/
theorem labelName_quotient_card (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    #(Quotient (fullEq κ)) = Cardinal.lift.{u+1} κ := by
  have h := Cardinal.lift_mk_eq'.mpr (Nonempty.intro (partitionEquiv κ))
  rw [partitions_card hκ hp] at h
  simpa only [← Cardinal.lift_umax, Cardinal.lift_id] using h

end

end FixedCardinal.Cohen
