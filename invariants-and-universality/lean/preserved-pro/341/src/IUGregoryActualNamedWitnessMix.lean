import IUGregoryActualNamedClosedBankCode

namespace InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
universe mixU mixI
variable {B : Type mixU} [CompleteBooleanAlgebra B] {I : Type mixI}

private theorem cut_compl_value (a x : B) : a⊓(a⊓x)ᶜ=a⊓xᶜ := by
  rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

private theorem cut_compl_congr {a x y : B} (e : a⊓x=a⊓y) :
    a⊓xᶜ=a⊓yᶜ :=
  (cut_compl_value a x).symm.trans ((congrArg (fun z=>a⊓zᶜ) e).trans (cut_compl_value a y))

private theorem cut_iInf_nat (a : B) (f : ℕ→B) :
    a⊓(⨅ j,f j)=⨅ j,a⊓f j := by
  apply le_antisymm
  · exact le_iInf fun j=>inf_le_inf_left a (iInf_le f j)
  · exact le_inf ((iInf_le _ 0).trans inf_le_left)
      (le_iInf fun j=>(iInf_le _ j).trans inf_le_right)

theorem enumerationBooleanValue_cut_congr (a : B) (V W : ℕ→ℕ→B)
    (same : ∀ i k,a⊓V i k=a⊓W i k) (c : EnumerationTest) :
    a⊓enumerationBooleanValue V c=a⊓enumerationBooleanValue W c := by
  induction c with
  | atom i k b =>
    cases b
    · simpa only [enumerationBooleanValue,Bool.false_eq_true,ite_false]
        using cut_compl_congr (same i k)
    · simpa only [enumerationBooleanValue,ite_true] using same i k
  | neg c ih => exact cut_compl_congr ih
  | conjunction cs ih =>
    change a⊓(⨅ j,enumerationBooleanValue V (cs j))=
      a⊓(⨅ j,enumerationBooleanValue W (cs j))
    rw [cut_iInf_nat,cut_iInf_nat]
    exact iInf_congr ih

def mixedDigitValue (a : I→B) (W : I→DigitPartition B) (i k : ℕ) : B :=
  ⨆ j,a j⊓(W j).digit i k

theorem mixedDigitValue_cut (a : I→B) (W : I→DigitPartition B)
    (disj : ∀ j l,j≠l→Disjoint (a j) (a l)) (j : I) (i k : ℕ) :
    a j⊓mixedDigitValue a W i k=a j⊓(W j).digit i k := by
  change a j⊓(⨆ l,a l⊓(W l).digit i k)=_
  rw [inf_iSup_eq]
  apply le_antisymm
  · apply iSup_le
    intro l
    by_cases h : j=l
    · subst l
      exact inf_le_right
    · have e : a j⊓(a l⊓(W l).digit i k)≤a j⊓a l :=
        inf_le_inf_left _ inf_le_left
      exact e.trans ((disjoint_iff_inf_le.mp (disj j l h)).trans bot_le)
  · exact le_iSup_of_le j (le_inf inf_le_left le_rfl)

def mixDigitPartitions (a : I→B) (W : I→DigitPartition B)
    (top : (⨆ j,a j)=⊤) (disj : ∀ j l,j≠l→Disjoint (a j) (a l)) :
    DigitPartition B where
  digit := mixedDigitValue a W
  total i := by
    change (⨆ k : ℕ,⨆ j,a j⊓(W j).digit i k)=⊤
    rw [iSup_comm]
    calc
      (⨆ j,⨆ k : ℕ,a j⊓(W j).digit i k) = ⨆ j,a j := by
        apply iSup_congr
        intro j
        rw [←inf_iSup_eq,(W j).total,inf_top_eq]
      _ = ⊤ := top
  unique i k l h := by
    apply disjoint_iff_inf_le.mpr
    let d := mixedDigitValue a W
    change d i k⊓d i l≤⊥
    rw [←top_inf_eq (d i k⊓d i l),←top,iSup_inf_eq]
    apply iSup_le
    intro j
    calc
      a j⊓(d i k⊓d i l) ≤ (a j⊓d i k)⊓(a j⊓d i l) :=
        le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      _ ≤ (W j).digit i k⊓(W j).digit i l := by
        change (a j⊓mixedDigitValue a W i k)⊓(a j⊓mixedDigitValue a W i l)≤_
        rw [mixedDigitValue_cut a W disj,mixedDigitValue_cut a W disj]
        exact inf_le_inf inf_le_right inf_le_right
      _ ≤ ⊥ := disjoint_iff_inf_le.mp ((W j).unique i k l h)

def zeroDigitPartition {B : Type mixU} [CompleteBooleanAlgebra B] : DigitPartition B where
  digit := fun _ k=>if k=0 then ⊤ else ⊥
  total _ := top_unique (le_iSup_of_le 0 (by simp))
  unique _ k l h := by
    by_cases z : k=0
    · have lz : l≠0 := fun e=>h (z.trans e.symm)
      simp [lz]
    · simp [z]

theorem joinedWitness_mix_cut (a : I→B) (W : I→DigitPartition B)
    (top : (⨆ j,a j)=⊤) (disj : ∀ j l,j≠l→Disjoint (a j) (a l))
    (V : ℕ→ℕ→B) (j : I) (c : EnumerationTest) :
    a j⊓enumerationBooleanValue (joinedWitnessName V (mixDigitPartitions a W top disj)) c=
      a j⊓enumerationBooleanValue (joinedWitnessName V (W j)) c := by
  apply enumerationBooleanValue_cut_congr (a j) _ _ ?_ c
  intro i k
  by_cases z : i%2=0
  · simp [joinedWitnessName,z]
  · simp only [joinedWitnessName,z,ite_false,mixDigitPartitions]
    exact mixedDigitValue_cut a W disj j (i/2) k

end InvariantsUniversality.GregoryCollapse.NamedClosedWitness
