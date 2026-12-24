import IUPrintedHostSupportNormalizeStock

open Set Function MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w

def hostSupportRead {Z : Type u} {X : Type v} (d : Z→X) (p : HostSupportCode Z X) (z : Z) : X :=
  if h : ∃ i,(p.2 i).1=z then (p.2 h.choose).2 else d z

theorem hostSupportRead_slot {Z : Type u} {X : Type v} [LinearOrder Z]
    (d : Z→X) {p : HostSupportCode Z X} (hp : HostSupportValid d p) {z : Z}
    (i : Fin p.1) (hi : (p.2 i).1=z) : hostSupportRead d p z=(p.2 i).2 := by
  have h : ∃ j,(p.2 j).1=z := ⟨i,hi⟩
  have eq : h.choose=i := hp.1.injective (h.choose_spec.trans hi.symm)
  rw [hostSupportRead,dite_eq_left h,eq]

theorem hostSupportRead_noSlot {Z : Type u} {X : Type v} (d : Z→X) {p : HostSupportCode Z X}
    {z : Z} (h : ∀ i,(p.2 i).1≠z) : hostSupportRead d p z=d z :=
  dite_eq_right (by rintro ⟨i,hi⟩; exact h i hi)

theorem hostSupportRead_inj {Z : Type u} {X : Type v} [LinearOrder Z]
    (d : Z→X) {p q : HostSupportCode Z X} (hp : HostSupportValid d p) (hq : HostSupportValid d q)
    (h : hostSupportRead d p=hostSupportRead d q) : p=q := by
  apply hostSupportCode_ext d p q hp hq
  have characterization (p : HostSupportCode Z X) (valid : HostSupportValid d p) (x : Z×X) :
      x∈range p.2 ↔ x.2≠d x.1 ∧ hostSupportRead d p x.1=x.2 := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨valid.2 i,hostSupportRead_slot d valid i rfl⟩
    · rintro ⟨hNe,hEq⟩
      have present : ∃ i,(p.2 i).1=x.1 := by
        by_contra! no
        exact hNe (hEq.symm.trans (hostSupportRead_noSlot d no))
      obtain ⟨i,hi⟩ := present
      exact ⟨i,Prod.ext hi ((hostSupportRead_slot d valid i hi).symm.trans hEq)⟩
  ext x
  rw [characterization p hp,characterization q hq,h]

theorem hostSupportRead_chart_measurable {Z : Type u} {X : Type v} [LinearOrder Z]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableEq Z] {Y : Type w} [MeasurableSpace Y]
    (d : Z→X) (md : Measurable d) {n : ℕ} (p : Y→Fin n→Z×X) (mp : Measurable p)
    (hp : ∀ y,HostSupportValid d ⟨n,p y⟩) (z : Y→Z) (mz : Measurable z) :
    Measurable (fun y=>hostSupportRead d ⟨n,p y⟩ (z y)) := by
  intro U hU
  have e : (fun y=>hostSupportRead d ⟨n,p y⟩ (z y)) ⁻¹' U =
      (⋂ i : Fin n,{y | (p y i).1≠z y}) ∩ (d∘z) ⁻¹' U ∪
      (⋃ i : Fin n,{y | (p y i).1=z y} ∩ (fun y=>(p y i).2) ⁻¹' U) := by
    ext y
    simp only [mem_preimage,mem_union,mem_iUnion,mem_iInter,mem_inter_iff,mem_ofPred_eq,comp_apply]
    constructor
    · intro h
      by_cases h' : ∃ i,(p y i).1=z y
      · obtain ⟨i,hi⟩ := h'
        exact Or.inr ⟨i,hi,(hostSupportRead_slot d (hp y) i hi) ▸ h⟩
      · have no : ∀ i,(p y i).1≠z y := fun i hi=>h' ⟨i,hi⟩
        exact Or.inl ⟨no,(hostSupportRead_noSlot d (p:=⟨n,p y⟩) (z:=z y) no) ▸ h⟩
    · rintro (⟨h,h₂⟩|⟨i,h,h₂⟩)
      · exact (hostSupportRead_noSlot d (p:=⟨n,p y⟩) (z:=z y) h).symm ▸ h₂
      · exact (hostSupportRead_slot d (hp y) i h).symm ▸ h₂
  have hP (i : Fin n) := (measurable_pi_apply i).comp mp
  have hZ (i : Fin n) := ((hP i).fst.eq mz).setOf
  rw [e]
  exact ((MeasurableSet.iInter fun i=>(hZ i).compl).inter ((md.comp mz) hU)).union
    (MeasurableSet.iUnion fun i=>(hZ i).inter ((hP i).snd hU))

/-- Pointwise evaluation is Borel on every valid dependent
finite-support chart. No measurability of the full uncountable
Cartesian product is required in the converse direction. -/
theorem hostSupportRead_measurable {Z : Type u} {X : Type v} [LinearOrder Z]
    [MeasurableSpace Z] [MeasurableSpace X] [StandardBorelSpace Z] [StandardBorelSpace X]
    (d : Z→X) (md : Measurable d) (keyOrd : Measurable (fun p : Z×Z=>p.1<p.2)) :
    Measurable (fun p : {p : HostSupportCode Z X // HostSupportValid d p}×Z=>
      hostSupportRead d p.1.val p.2) := by
  let D n := {p : Fin n→Z×X // HostSupportValid d ⟨n,p⟩}
  let c (n : ℕ) (p : D n×Z) :
      {p : HostSupportCode Z X // HostSupportValid d p}×Z :=
    (⟨⟨n,p.1.val⟩,p.1.property⟩,p.2)
  have cMeas (n : ℕ) : Measurable (c n) := by
    have m : Measurable (@Sigma.mk ℕ (fun n=>Fin n→Z×X) n) := by
      intro s hs
      exact MeasurableSpace.measurableSet_iInf.1 hs n
    exact ((m.comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk).prodMk measurable_snd
  have cInj (n : ℕ) : Injective (c n) := by
    intro p q h
    apply Prod.ext
    · apply Subtype.ext
      exact sigma_mk_injective (congrArg (fun r=>r.1.val) h)
    · exact congrArg (Prod.snd : {p : HostSupportCode Z X // HostSupportValid d p}×Z→Z) h
  have hr (n : ℕ) :
      Measurable (fun p : D n×Z=>hostSupportRead d ⟨n,p.1.val⟩ p.2) :=
    hostSupportRead_chart_measurable d md _ (measurable_subtype_coe.comp measurable_fst)
      (fun p=>p.1.property) _ measurable_snd
  let _ : StandardBorelSpace {p : HostSupportCode Z X // HostSupportValid d p} :=
    hostSupportCode_standardBorel md keyOrd
  let _ (n : ℕ) : StandardBorelSpace (D n) := (hostSupportCode_valid_measurable md keyOrd measurable_id).setOf.standardBorel
  apply measurable_of_chart_cover _ c (fun n=>(cMeas n).measurableEmbedding (cInj n)) hr
  rintro ⟨⟨⟨n,i⟩,hi⟩,z⟩
  exact ⟨n,((⟨i,hi⟩,z) : D n×Z),rfl⟩

theorem hostSupportNormalize_read {Z : Type u} {X : Type v} [LinearOrder Z]
    (d : Z→X) {J : Type w} [Fintype J] (g : J→Z×X)
    (hg : ∀ i j,(g i).1=(g j).1→(g i).2=(g j).2)
    (f : Z→X) (values : ∀ i,(g i).2=f (g i).1)
    (outside : ∀ z,(∀ i,(g i).1≠z)→f z=d z) :
    hostSupportRead d (hostSupportNormalize d g hg)=f := by
  let p := hostSupportNormalize d g hg
  have spec := hostSupportNormalize_spec d g hg
  funext z
  by_cases eq : f z=d z
  · have no (i : Fin p.1) : (p.2 i).1≠z := by
      intro hi
      obtain ⟨j,hj,hn⟩ := spec.2 ▸ (show p.2 i∈range p.2 from mem_range_self i)
      have hv : (p.2 i).2=f z := (congrArg Prod.snd hj).symm.trans
        ((values j).trans (congrArg f ((congrArg Prod.fst hj).trans hi)))
      exact hn (hv.trans (eq.trans (congrArg d hi).symm))
    exact (hostSupportRead_noSlot d no).trans eq.symm
  · have act : ∃ j,(g j).1=z := by
      by_contra! no
      exact eq (outside z no)
    obtain ⟨j,hj⟩ := act
    have row : (z,f z)∈range p.2 := by
      change (z,f z)∈range (hostSupportNormalize d g hg).2
      rw [spec.2]
      exact ⟨j,Prod.ext hj ((values j).trans (congrArg f hj)),eq⟩
    obtain ⟨i,hi⟩ := row
    exact (hostSupportRead_slot d spec.1 i (congrArg Prod.fst hi)).trans (congrArg Prod.snd hi)

#print axioms hostSupportNormalize_read
#print axioms hostSupportRead_inj
#print axioms hostSupportRead_chart_measurable
#print axioms hostSupportRead_measurable

end
end InvariantsUniversality.MarkedTable
