import IUPrintedFieldcutEmbeddingStock

open Set Function MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w k

section Role
variable {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z]
  {K : Type v} [Countable K] {A : Z→Set FairTape}
  {mA : MeasurableSet {p : Z×FairTape | p.2∈A p.1}} {e : ℕ→K} {he : Surjective e}
  {S : Type w} {arity : S→ℕ} {ops : ∀ s,(Fin (arity s)→K)→K}
  {W : Type k} (B : FieldcutEmbedding A mA e he arity ops W)
  {n m : ℕ} (a b : Fin n→K) (c d : Fin m→K) (t : FieldcutTerm arity (Fin n ⊕ Fin m))

abbrev FieldcutRoleLabels (W : Type k) (n m : ℕ) := (Fin n→W) × (Fin m→W)

def fieldcutRoleLabels (side : Bool) (p : Z×FairTape) :
    FieldcutRoleLabels W n m :=
  let q := fixedRoleImage A mA e he a b c d p.1 side p.2
  (fun i=>B.image (fieldcutFiberIncl A mA e p.1 (q.1 i)),
   fun j=>B.image (fieldcutFiberIncl A mA e p.1 (q.2 j)))

def fieldcutRoleComparison : Set (FieldcutRoleLabels W n m × FieldcutRoleLabels W n m) :=
  {p | t.eval B.operation (Sum.elim p.1.1 p.2.2) ≠ t.eval B.operation (Sum.elim p.1.1 p.1.2)}

theorem measurable_fieldcutMaskIncl (yes no : K) :
    Measurable (fun p : Z × CantorMask=>
      fieldcutFiberIncl A mA e p.1 (eventMask A mA e he yes no p.1 p.2)) :=
  (measurable_fst.prodMk (measurable_eventMaskRaw A mA e he yes no)).subtype_mk

theorem measurable_fieldcutRoleLabels (side : Bool) :
    let := B.ms
    Measurable (fieldcutRoleLabels B a b c d side) := by
  let := B.ms
  have mm (yes no : K) (mask : Z×FairTape→CantorMask) (hMask : Measurable mask) :
      Measurable fun p : Z×FairTape=>
        B.image (fieldcutFiberIncl A mA e p.1 (eventMask A mA e he yes no p.1 (mask p))) :=
    B.measurable_image.comp ((measurable_fieldcutMaskIncl (e:=e) (he:=he) (A:=A) (mA:=mA) yes no).comp
      (measurable_fst.prodMk hMask))
  cases side
  · exact (measurable_pi_iff.2 fun i=>mm (b i) (a i) _ (measurable_cantor_row.comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun i=>mm (c i) (c i) _ measurable_const)
  · exact (measurable_pi_iff.2 fun i=>mm (b i) (a i) _ measurable_const).prodMk
      (measurable_pi_iff.2 fun i=>mm (d i) (c i) _ (measurable_cantor_column.comp measurable_snd))

theorem measurable_fieldcutRoleComparison :
    let := B.ms
    MeasurableSet (fieldcutRoleComparison B t) := by
  let := B.ms
  let _ := B.std
  have h₁ : Measurable (fun p : FieldcutRoleLabels W n m × FieldcutRoleLabels W n m =>
      t.eval B.operation (Sum.elim p.1.1 p.2.2)) :=
    t.eval_measurable B.operation B.measurable_operation _ (by
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst.fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd.snd)
  have h₀ : Measurable (fun p : FieldcutRoleLabels W n m × FieldcutRoleLabels W n m =>
      t.eval B.operation (Sum.elim p.1.1 p.1.2)) :=
    t.eval_measurable B.operation B.measurable_operation _ (by
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst.fst
      | inr j => exact (measurable_pi_apply j).comp measurable_fst.snd)
  exact (h₁.eq h₀).not.setOf

theorem FieldcutEmbedding.fieldcutRoleLabels_eq {P : Z→Z→Prop} (hinv : B.Invar P)
    (side : Bool) {z z' : Z} (h : P z z') (x : FairTape) :
    fieldcutRoleLabels B a b c d side (z,x)=fieldcutRoleLabels B a b c d side (z',x) := by
  apply Prod.ext
  · funext i
    exact hinv _ _ h _ _ (by cases side <;> rfl)
  · funext j
    exact hinv _ _ h _ _ (by cases side <;> rfl)

theorem FieldcutEmbedding.fixedRoleTerm_image (z : Z)
    (p : Fin n→EventPartitionFiber A mA e z) (q : Fin m→EventPartitionFiber A mA e z) :
    B.image (fieldcutFiberIncl A mA e z (fixedRoleTerm A mA e he
      (fun r s=>t.eval ops (Sum.elim r s)) z p q)) =
    t.eval B.operation (Sum.elim (fun i=>B.image (fieldcutFiberIncl A mA e z (p i)))
      (fun j=>B.image (fieldcutFiberIncl A mA e z (q j)))) := by
  have hop :
      (fun f : Fin n ⊕ Fin m→K=>t.eval ops (Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr))) =
        (fun f=>t.eval ops f) := by
    funext f
    congr 1
    funext i
    cases i <;> rfl
  unfold fixedRoleTerm
  rw [hop,B.term_hom]
  congr 1
  funext i
  cases i <;> rfl

set_option maxHeartbeats 1100000 in
theorem fieldcutRoleComparison_exact
    (h₀ : t.eval ops (Sum.elim a c)=t.eval ops (Sum.elim a d))
    (h₁ : t.eval ops (Sum.elim b c)≠t.eval ops (Sum.elim b d))
    (z : Z) (p : FairTape×FairTape) :
    xorDifference p∈A z ↔
      (fieldcutRoleLabels B a b c d false (z,p.1),
        fieldcutRoleLabels B a b c d true (z,p.2)) ∈ fieldcutRoleComparison B t := by
  let T (r : Fin n→K) (s : Fin m→K) := t.eval ops (Sum.elim r s)
  let rr := fixedRowRoles A mA e he a b z (toLex p.1)
  let cc := fixedColumnRoles A mA e he c d z (toLex p.2)
  let bb := fixedBaselineRoles A mA e he c z
  have hCore : fixedRoleComparison A mA e he c T z rr cc ↔ xorDifference p∈A z :=
    fixedRoleComparison_exact A mA e he a b c d T h₀ h₁ z (toLex p.1) (toLex p.2)
  have hNative : fixedRoleComparison A mA e he c T z rr cc ↔
      (fieldcutRoleLabels B a b c d false (z,p.1),
        fieldcutRoleLabels B a b c d true (z,p.2)) ∈ fieldcutRoleComparison B t := by
    change (fixedRoleTerm A mA e he T z rr cc ≠ fixedRoleTerm A mA e he T z rr bb) ↔
      (t.eval B.operation (Sum.elim (fun i=>B.image (fieldcutFiberIncl A mA e z (rr i)))
        (fun j=>B.image (fieldcutFiberIncl A mA e z (cc j)))) ≠
      t.eval B.operation (Sum.elim (fun i=>B.image (fieldcutFiberIncl A mA e z (rr i)))
        (fun j=>B.image (fieldcutFiberIncl A mA e z (bb j)))))
    rw [← B.fixedRoleTerm_image t z rr cc,← B.fixedRoleTerm_image t z rr bb]
    exact not_congr (B.fiber_injective z).eq_iff.symm
  exact hCore.symm.trans hNative

end Role

#print axioms measurable_fieldcutRoleLabels
#print axioms measurable_fieldcutRoleComparison
#print axioms fieldcutRoleComparison_exact
#print axioms FieldcutEmbedding.fieldcutRoleLabels_eq

end
end InvariantsUniversality.MarkedTable
