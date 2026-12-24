import IUPrintedMarkedEventPartitionFieldExact

open Set Function MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w

section Table
variable {Z : Type u} {R : Type v} {C : Type w}

/-- The one common table retains the exact original table on each tag
and has zero cross-tag entries. -/
def markedTagTable (D : Z → R → C → Bool) (r : Z × R) (c : Z × C) : Bool :=
  if r.1 = c.1 then D r.1 r.2 c.2 else false

def markedTagPoint (z : Z) : Point (Z × R) (Z × C) → Point R C
  | .inl a => .inl (fun r => a (z,r))
  | .inr c => if z = c.1 then .inr c.2 else .inl (fun _ => false)

theorem markedTagPoint_surjective (z : Z) : Surjective (markedTagPoint (R:=R) (C:=C) z) := by
  rintro (a|c)
  · exact ⟨.inl (fun r => a r.2),rfl⟩
  · exact ⟨.inr (z,c),by simp [markedTagPoint]⟩

def StageCode.markedTag {n m : ℕ} (z : Z) (p : StageCode R C n m) :
    StageCode (Z × R) (Z × C) n m :=
  (fun i => (z,p.1 i),p.2.1,fun i => (z,p.2.2 i))

theorem StageCode.markedTag_left {n m : ℕ} (z : Z) (p : StageCode R C n m)
    (a : (Z × R) → Bool) : (p.markedTag z).base a ↔ p.base (fun r => a (z,r)) := Iff.rfl

theorem StageCode.markedTag_right {n m : ℕ} (D : Z → R → C → Bool)
    (z : Z) (p : StageCode R C n m) (c : Z × C) :
    (p.markedTag z).right (markedTagTable D) c ↔
      if z = c.1 then p.right (D z) c.2 else p.base (fun _ => false) := by
  rcases c with ⟨cz,cy⟩
  by_cases h : z = cz
  · simp [StageCode.right,StageCode.base,StageCode.marked,StageCode.markedTag,markedTagTable,h]
  · have hn (i : Fin m) : (z,p.2.2 i) ≠ (cz,cy) := fun ht => h (congrArg Prod.fst ht)
    simp [StageCode.right,StageCode.base,StageCode.marked,StageCode.markedTag,markedTagTable,h,hn]

section Ordered
variable [LinearOrder R] [LinearOrder C] [LinearOrder (Z × R)] [LinearOrder (Z × C)]

/-- Take the canonical code of the whole inverse image, not a finite
window of the Boolean operation. -/
def BooleanMaskCode.markedTag (z : Z) (p : BooleanMaskCode R C) :
    BooleanMaskCode (Z × R) (Z × C) :=
  ⟨normalizeStage (p.1.2.2.markedTag z),(normalizeStage_spec (p.1.2.2.markedTag z)).1⟩

private theorem markedTag_normalBase {R' : Type*} {C' : Type*}
    [LinearOrder R'] [LinearOrder C'] {n m : ℕ}
    (p : StageCode R' C' n m) (a : R' → Bool) :
    (normalizeStage p).2.2.base a ↔ p.base a :=
  Iff.of_eq (congrArg (· = true) ((normalizeStage_spec p).2.1 a).symm)

private theorem markedTag_normalRight {R' : Type*} {C' : Type*}
    [LinearOrder R'] [LinearOrder C'] {n m : ℕ}
    (p : StageCode R' C' n m) (D : R' → C' → Bool) (c : C') :
    (normalizeStage p).2.2.right D c ↔ p.right D c :=
  iff_congr (markedTag_normalBase p _) (not_congr ((normalizeStage_spec p).2.2 c).symm)

theorem BooleanMaskCode.markedTag_asSet (D : Z → R → C → Bool)
    (z : Z) (p : BooleanMaskCode R C) :
    (p.markedTag z).asSet (markedTagTable D) =
      markedTagPoint z ⁻¹' p.asSet (D z) := by
  ext b
  rcases b with a|c
  · exact (markedTag_normalBase _ _).trans (StageCode.markedTag_left _ _ _)
  · have hd := (markedTag_normalRight (p.1.2.2.markedTag z) (markedTagTable D) c).trans
      (p.1.2.2.markedTag_right D z c)
    simp only [Set.mem_preimage]
    by_cases h : z = c.1
    · have hP : markedTagPoint z (R:=R) (.inr c) = .inr c.2 := by simp [markedTagPoint,h]
      rw [hP]
      change (normalizeStage (p.1.2.2.markedTag z)).2.2.right (markedTagTable D) c ↔
        p.1.2.2.right (D z) c.2
      simpa only [ite_eq_left h] using hd
    · have hP : markedTagPoint z (R:=R) (.inr c) = .inl (fun _ => false) := by simp [markedTagPoint,h]
      rw [hP]
      change (normalizeStage (p.1.2.2.markedTag z)).2.2.right (markedTagTable D) c ↔
        p.1.2.2.base (fun _ => false)
      simpa only [ite_eq_right h] using hd

end Ordered
end Table

section Borel
variable {Z : Type u} {R : Type v} {C : Type w}
  [MeasurableSpace Z] [MeasurableSpace R] [MeasurableSpace C]
  [StandardBorelSpace Z] [StandardBorelSpace R] [StandardBorelSpace C]

omit [StandardBorelSpace R] [StandardBorelSpace C] in
theorem measurable_markedTagTable {D : Z → R → C → Bool}
    (mD : Measurable fun p : Z × (R × C) => D p.1 p.2.1 p.2.2) :
    Measurable fun p : (Z × R) × (Z × C) => markedTagTable D p.1 p.2 := by
  unfold markedTagTable
  exact ((mD.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))).ite
    (measurableSet_setOfPred.2 (measurable_fst.fst.eq measurable_snd.fst)) measurable_const)

omit [StandardBorelSpace Z] [StandardBorelSpace R] [StandardBorelSpace C] in
theorem measurable_markedTagStage {n m : ℕ} :
    Measurable fun p : StageCode R C n m × Z => p.1.markedTag p.2 :=
  (measurable_pi_iff.2 fun i=>measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst.fst)).prodMk
    (measurable_fst.snd.fst.prodMk (measurable_pi_iff.2 fun i=>
      measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst.snd.snd)))

theorem measurable_markedTagMask [LinearOrder R] [LinearOrder C]
    [LinearOrder (Z × R)] [LinearOrder (Z × C)]
    (hR : Measurable fun p : (Z × R) × (Z × R) => p.1 < p.2)
    (hC : Measurable fun p : (Z × C) × (Z × C) => p.1 < p.2) :
    Measurable fun p : Z × BooleanMaskCode R C => p.2.markedTag p.1 := by
  let _ : ∀ n : ℕ, StandardBorelSpace (Σ m : ℕ,StageCode R C n m) := fun _=>standardBorel_countable_sigma
  have mk : Measurable (fun p : MarkedCode R C × Z => normalizeStage (p.1.2.2.markedTag p.2)) := by
    apply (measurable_sigma_left_prod_iff _).2
    intro n
    apply (measurable_sigma_left_prod_iff _).2
    intro m
    exact (measurable_normalizeStage hR hC).comp measurable_markedTagStage
  exact (mk.comp ((measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst)).subtype_mk

theorem exists_measurable_linearOrder (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ ord : LinearOrder X, @Measurable (X × X) Prop _ _ (fun p => @LT.lt X ord.toLT p.1 p.2) := by
  obtain ⟨f,mf,hf⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let g : X → MarkedCantor := f
  let o : LinearOrder X := LinearOrder.lift' g hf
  exact ⟨o,measurable_markedCantor_lt.comp (mf.comp measurable_fst |>.prodMk (mf.comp measurable_snd))⟩

end Borel

#print axioms markedTagPoint_surjective
#print axioms BooleanMaskCode.markedTag_asSet
#print axioms measurable_markedTagTable
#print axioms measurable_markedTagMask
#print axioms exists_measurable_linearOrder

end
end InvariantsUniversality.MarkedTable
