module
public import PrintedLocalMultiplicity1141
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} [mX : MeasurableSpace X] [mW : MeasurableSpace W]

/-- Countably additive, disjoint transport of all event fragments of one
finite source reference into a single host principal band. -/
structure PrincipalEventLedger (α : Measure X) (β : Measure W) where
  out : Set X→Measure W
  empty : out ∅=0
  top : out univ=β
  le_mass : ∀ A,@MeasurableSet X mX A → out A univ≤α A
  add : ∀ A B,@MeasurableSet X mX A→@MeasurableSet X mX B→Disjoint A B→
    out (A∪B)=out A+out B
  union : ∀ E : ℕ→Set X,(∀ i,@MeasurableSet X mX (E i))→Pairwise (Disjoint on E)→
    out (⋃ i,E i)=Measure.sum (fun i=>out (E i))
  carried : ∀ A,@MeasurableSet X mX A→∃ B : Set W,@MeasurableSet W mW B ∧ out A=β.restrict B

variable {α : Measure X} {β : Measure W} (R : PrincipalEventLedger α β)

theorem PrincipalEventLedger.mono {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hab : A⊆B) : R.out A≤R.out B := by
  rw [← union_sdiff_cancel hab, R.add A (B\A) hA (hB.diff hA) disjoint_sdiff_right]
  exact Measure.le_add_right le_rfl

def PrincipalEventLedger.sourceLaw : Measure X :=
  Measure.ofMeasurable (fun A _=>R.out A univ)
    (by rw [R.empty]; simp)
    (by intro f h hD; rw [R.union f h hD,Measure.sum_apply _ MeasurableSet.univ])

theorem PrincipalEventLedger.sourceLaw_event (A : Set X) (hA : MeasurableSet A) :
    R.sourceLaw A=R.out A univ :=
  Measure.ofMeasurable_apply A hA

theorem PrincipalEventLedger.sourceLaw_le : R.sourceLaw≤α :=
  Measure.le_iff.2 fun A hA => (R.sourceLaw_event A hA).trans_le (R.le_mass A hA)

theorem measurable_event_restrict_carried_eq {γ β : Measure W} {B : Set W}
    (hB : MeasurableSet B) (le : γ≤β.restrict B) :
    γ.restrict B=γ := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.2
  change γ Bᶜ=0
  exact le_zero_iff.mp ((le _).trans_eq (by rw [Measure.restrict_apply hB.compl,compl_inter_self,measure_empty]))

theorem PrincipalEventLedger.pair_intersection {A D : Set X} {B C : Set W}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (_hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : R.out A=β.restrict B) (hDC : R.out D=β.restrict C)
    (hDCC : R.out Dᶜ=β.restrict Cᶜ) :
    R.out (A∩D)=β.restrict (B∩C) := by
  have le1 : R.out (A∩D)≤β.restrict C := (R.mono (hA.inter hD) hD inter_subset_right).trans_eq hDC
  have le2 : R.out (A\D)≤β.restrict Cᶜ :=
    (R.mono (hA.diff hD) hD.compl (fun _ hx=>hx.2)).trans_eq hDCC
  have eA : (A∩D)∪(A\D)=A := by ext x; simp
  have hd : Disjoint (A∩D) (A\D) := disjoint_left.2 fun _ h h'=>h'.2 h.2
  have e := R.add _ _ (hA.inter hD) (hA.diff hD) hd
  rw [eA,hAB] at e
  have er : (R.out (A\D)).restrict C=0 := by
    refine le_antisymm ?_ bot_le
    have e := Measure.restrict_mono_measure le2 C
    rw [Measure.restrict_restrict hC,inter_compl_self,Measure.restrict_empty] at e
    exact e
  have rr := congrArg (fun q : Measure W=>q.restrict C) e
  rw [Measure.restrict_restrict hC,Measure.restrict_add,er,add_zero,
    measurable_event_restrict_carried_eq hC le1,inter_comm] at rr
  exact rr.symm

theorem PrincipalEventLedger.pair_complement [IsFiniteMeasure β] {A : Set X} {B : Set W}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : R.out A=β.restrict B) :
    R.out Aᶜ=β.restrict Bᶜ := by
  have le : R.out Aᶜ≤β := (R.mono hA.compl MeasurableSet.univ (subset_univ _)).trans_eq R.top
  let _ : IsFiniteMeasure (R.out Aᶜ) := isFiniteMeasure_of_le _ le
  have e := R.add _ _ hA hA.compl disjoint_compl_right
  rw [union_compl_self,R.top,hAB] at e
  exact (Measure.add_right_inj (β.restrict B) _ _).1
    (e.symm.trans (Measure.restrict_add_restrict_compl hB).symm)

theorem PrincipalEventLedger.pair_difference [IsFiniteMeasure β] {A D : Set X} {B C : Set W}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : R.out A=β.restrict B) (hDC : R.out D=β.restrict C) :
    R.out (A\D)=β.restrict (B\C) :=
  R.pair_intersection (A:=A) (D:=Dᶜ) (B:=B) (C:=Cᶜ) hA hD.compl hB hC.compl hAB
    (R.pair_complement hD hC hDC) (by rw [compl_compl,compl_compl]; exact hDC)

theorem PrincipalEventLedger.event_agreement [IsFiniteMeasure β] {A D : Set X} {B C : Set W}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : R.out A=β.restrict B) (hDC : R.out D=β.restrict C) :
    A=ᵐ[R.sourceLaw] D ↔ B=ᵐ[β] C := by
  have e1 : R.sourceLaw (A\D)=β (B\C) := by
    rw [R.sourceLaw_event _ (hA.diff hD),R.pair_difference hA hD hB hC hAB hDC,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have e2 : R.sourceLaw (D\A)=β (C\B) := by
    rw [R.sourceLaw_event _ (hD.diff hA),R.pair_difference hD hA hC hB hDC hAB,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have eq {Z : Type u} [MeasurableSpace Z] (ξ : Measure Z) (E F : Set Z) :
      E=ᵐ[ξ] F ↔ ξ (E\F)=0 ∧ ξ (F\E)=0 := by
    have ze : {x | ¬(x∈E)=(x∈F)}=(E\F)∪(F\E) := by
      ext x
      simp only [mem_ofPred_eq,mem_union,Set.mem_sdiff]
      tauto
    change (∀ᵐ x∂ξ, (x∈E)=(x∈F)) ↔ _
    rw [ae_iff,ze]
    exact ⟨fun h => ⟨measure_mono_null subset_union_left h,measure_mono_null subset_union_right h⟩,
      fun ⟨h,k⟩=>measure_union_null h k⟩
  rw [eq R.sourceLaw A D,eq β B C,e1,e2]

theorem PrincipalEventLedger.disjoint_union_image [IsFiniteMeasure β]
    (E : ℕ→Set X) (F : ℕ→Set W) (mE : ∀ n,MeasurableSet (E n)) (mF : ∀ n,MeasurableSet (F n))
    (de : Pairwise (Disjoint on E)) (h : ∀ n,R.out (E n)=β.restrict (F n)) :
    R.out (⋃ n,E n)=β.restrict (⋃ n,F n) := by
  obtain ⟨B,mB,eB⟩ := R.carried _ (MeasurableSet.iUnion mE)
  have sub1 (n : ℕ) : β.restrict (F n)≤β.restrict B :=
    (h n).symm.trans_le ((R.mono (mE n) (MeasurableSet.iUnion mE) (subset_iUnion E n)).trans_eq eB)
  have sub2 : β.restrict (⋃ n,F n)≤β.restrict B := by
    apply Measure.restrict_mono_ae
    have hh := ae_all_iff.2 (fun n=>(restrict_le_iff_event_aeLE β (mF n) mB).1 (sub1 n))
    filter_upwards [hh] with x hx h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hx n hn
  have hlim : β.restrict B ((⋃ n,F n)ᶜ)=0 := by
    rw [← eB,R.union E mE de,Measure.sum_apply _ (MeasurableSet.iUnion mF).compl]
    apply ENNReal.tsum_eq_zero.2
    intro n
    rw [h n,Measure.restrict_apply (MeasurableSet.iUnion mF).compl]
    exact measure_mono_null (t:=∅)
      (fun x hx=>False.elim (hx.1 (mem_iUnion.mpr ⟨n,hx.2⟩))) measure_empty
  have bfix : (β.restrict B).restrict (⋃ n,F n)=β.restrict B :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hlim)
  have sub3 : β.restrict B≤β.restrict (⋃ n,F n) :=
    bfix ▸ Measure.restrict_mono_measure (μ:=β.restrict B) Measure.restrict_le_self _
  exact eB.trans (le_antisymm sub3 sub2)

theorem PrincipalEventLedger.union_image [IsFiniteMeasure β]
    (E : ℕ→Set X) (F : ℕ→Set W) (mE : ∀ n,MeasurableSet (E n)) (mF : ∀ n,MeasurableSet (F n))
    (h : ∀ n,R.out (E n)=β.restrict (F n)) :
    R.out (⋃ n,E n)=β.restrict (⋃ n,F n) := by
  have pairUnion {U V : Set X} {A B : Set W} (mU : MeasurableSet U) (mV : MeasurableSet V)
      (mA : MeasurableSet A) (mB : MeasurableSet B) (hU : R.out U=β.restrict A) (hV : R.out V=β.restrict B) :
      R.out (U∪V)=β.restrict (A∪B) := by
    have ee := R.pair_intersection mU.compl mV.compl mA.compl mB.compl
      (R.pair_complement mU mA hU) (R.pair_complement mV mB hV)
      (by rw [compl_compl,compl_compl]; exact hV)
    have hh := R.pair_complement (mU.compl.inter mV.compl) (mA.compl.inter mB.compl) ee
    rwa [← compl_union,← compl_union,compl_compl,compl_compl] at hh
  have all (N : Finset ℕ) : R.out (⋃ i∈N,E i)=β.restrict (⋃ i∈N,F i) := by
    classical
    induction N using Finset.induction_on with
    | empty => simp [R.empty]
    | @insert a s ha ih =>
      have m1 : MeasurableSet (⋃ i∈s,E i) := MeasurableSet.biUnion s.countable_toSet fun j _=>mE j
      have m2 : MeasurableSet (⋃ i∈s,F i) := MeasurableSet.biUnion s.countable_toSet fun j _=>mF j
      have ea : (⋃ i∈(insert a s : Finset ℕ),E i)=E a∪⋃ i∈s,E i :=
        by ext x; simp only [mem_iUnion,mem_union,Finset.mem_insert]; aesop
      have eb : (⋃ i∈(insert a s : Finset ℕ),F i)=F a∪⋃ i∈s,F i :=
        by ext x; simp only [mem_iUnion,mem_union,Finset.mem_insert]; aesop
      rw [ea,eb]
      exact pairUnion (mE a) m1 (mF a) m2 (h a) ih
  have sm {Z : Type u} (e : ℕ→Set Z) (s : Finset ℕ) : s.sup e=⋃ j∈s,e j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sup_insert,ih]
      symm
      ext x
      simp only [mem_iUnion,Finset.mem_insert]
      aesop
  have hd (n : ℕ) : R.out (disjointed E n)=β.restrict (disjointed F n) := by
    rw [disjointed_apply,disjointed_apply,sm,sm]
    apply R.pair_difference (mE n) (MeasurableSet.biUnion (Finset.Iio n).countable_toSet fun j _=>mE j)
      (mF n) (MeasurableSet.biUnion (Finset.Iio n).countable_toSet fun j _=>mF j) (h n) (all _)
  rw [← iUnion_disjointed (f:=E),← iUnion_disjointed (f:=F)]
  exact R.disjoint_union_image _ _ (MeasurableSet.disjointed mE) (MeasurableSet.disjointed mF)
    (disjoint_disjointed E) hd

#print axioms PrincipalEventLedger.event_agreement
#print axioms PrincipalEventLedger.union_image
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
