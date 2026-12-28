import ExtensionOrdinal1636

/-! The transferred initial ordinals are successive internally. Every
potential intermediate ordinal admits a partial cover by its predecessor. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {κ : Cardinal.{0}} {a : Ordinal.{0}}

theorem partial_cover (h : a < (Order.succ κ).ord)
    (x : Name A) :
    beq x (oname a) ≤ ⨆ g, bankFunctionTruth x (oname κ.ord) g ⊓
      bankCoverageTruth x (oname κ.ord) g := by
  have hcard : #a.ToType ≤ #κ.ord.ToType := by
    rw [mk_ord_toType,← Ordinal.card_type (fun i j : a.ToType => i < j),Ordinal.type_toType]
    exact Order.lt_succ_iff.mp (lt_ord.mp h)
  obtain ⟨e⟩ := hcard
  let r (i : a.ToType) : Name A := check (ordLabel κ.ord (e i))
  let s (i : a.ToType) : Name A := check (ordLabel a i)
  have hr : Listing (listName r) r := ⟨fun z => list_mem z r,fun i j hn =>
    (ordinal_list κ.ord).apart (e i) (e j) (fun he => hn (e.injective he))⟩
  refine le_iSup_of_le (zipName r s) (le_inf ?_ ?_)
  · refine le_iInf fun i => le_himp_iff.mpr (le_iInf fun y =>
      le_himp_iff.mpr (le_iInf fun z => le_himp_iff.mpr (le_himp_iff.mpr ?_)))
    exact inf_le_right.trans (zip_single hr s i y z)
  · refine le_iInf fun y => le_himp_iff.mpr ?_
    apply (member' (x := y) (y := x) (z := oname a) inf_le_left inf_le_right).trans
    rw [oname,checkedRoster_mem]
    exact iSup_le fun i => le_iSup_of_le (r i)
      (le_inf ((ordinal_list _).entry (e i)) (zip_one r s i _ _ reflN le_rfl))

theorem cover_stable (x j : Name A) :
    Stable (fun g => bankFunctionTruth x j g ⊓ bankCoverageTruth x j g) := by
  unfold bankFunctionTruth bankCoverageTruth
  exact (Stable.all fun i => (Stable.const _).imp (Stable.all fun y =>
    (Stable.const _).imp (Stable.all fun z => (Stable.const _).imp
      (((Stable.has _).and (Stable.has _)).imp (Stable.const _))))).and
    (Stable.all fun y => (Stable.const _).imp (Stable.any fun i =>
      (Stable.const _).and (Stable.has _)))

def Next {U : Ultra A} (X Y : Obj U) :=
  X ∈ Y ∧ IsOrd Y ∧ Initial Y ∧ ∀ J ∈ Y, Initial J → J ∈ X ∨ J = X

theorem successor (h : Initial (card U (Order.succ κ))) :
    Next (card U κ) (card U (Order.succ κ)) := by
  refine ⟨(ordinal_mem U).mpr (ord_strictMono (Order.lt_succ _)),
    is_ordinal U _,h,fun J hj hi => ?_⟩
  obtain ⟨x,rfl⟩ := onto U J
  let j : Name A := oname κ.ord
  have hr : mem x (oname (Order.succ κ).ord) ≤
      (mem x j ⊔ beq x j) ⊔ (mem j x ⊓ ⨆ g,
        bankFunctionTruth x j g ⊓ bankCoverageTruth x j g) := by
    rw [oname,checkedRoster_mem]
    refine iSup_le fun i => ?_
    rcases lt_trichotomy i.toOrd.val κ.ord with hlt|he|hgt
    · exact (member (revN le_rfl) (ord_in hlt)).trans (le_sup_left.trans le_sup_left)
    · rw [ordLabel,he];exact le_sup_right.trans le_sup_left
    · exact (le_inf (member' (revN le_rfl) (ord_in hgt)) (partial_cover i.toOrd.property _)).trans le_sup_right
  rcases (either U).mp (U.up hr hj) with hl|hg
  · exact (either U).mp hl |>.imp (mem_obj U).mpr (eq_obj U).mpr
  obtain ⟨hm,hg⟩ := (both U).mp hg
  obtain ⟨g,hg⟩ := (witness U (cover_stable x j)).mp hg
  obtain ⟨hs,hc⟩ := (both U).mp hg
  exact (hi (obj U j) hm (obj U g) ((single_iff U ..).mpr hs) ((covers_iff U ..).mpr hc)).elim
end IU.Model1636.Extension
