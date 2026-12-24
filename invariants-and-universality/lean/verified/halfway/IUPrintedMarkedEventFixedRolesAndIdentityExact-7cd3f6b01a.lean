import IUPrintedMarkedEventTermComparisonExact

open Set Function
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w z
variable {Z : Type u} {K : Type v} [MeasurableSpace Z] [StandardBorelSpace Z] [Countable K]
variable (A : Z → Set FairTape) (hA : MeasurableSet {p : Z × FairTape | p.2 ∈ A p.1})
variable {I : Type w} {J : Type z} [Fintype I] [Fintype J]
variable (e : ℕ → K) (he : Surjective e)
variable (a b : I → K) (c d : J → K) (t : (I → K) → (J → K) → K)

/-- Product of actual typed role tuples from the fixed Boolean power.
The unused coordinate is padded only to put both roles in one standard Borel host. -/
abbrev FixedRoleHost (z : Z) :=
  (I → EventPartitionFiber A hA e z) × (J → EventPartitionFiber A hA e z)


instance fixedRoleHostMeasurable (z : Z) : MeasurableSpace (FixedRoleHost A hA e (I:=I) (J:=J) z) :=
  let _ : MeasurableSpace (I → EventPartitionFiber A hA e z) := inferInstance
  let _ : MeasurableSpace (J → EventPartitionFiber A hA e z) := inferInstance
  Prod.instMeasurableSpace

/-- Actual marked tuples in the one fixed Boolean-power algebra at z. -/
def fixedRowRoles (z : Z) (x : MarkedCantor) : I → EventPartitionFiber A hA e z :=
  fun i => eventMask A hA e he (b i) (a i) z (BooleanMaskCode.row x)

def fixedColumnRoles (z : Z) (y : MarkedCantor) : J → EventPartitionFiber A hA e z :=
  fun j => eventMask A hA e he (d j) (c j) z (BooleanMaskCode.column y)

def fixedBaselineRoles (z : Z) : J → EventPartitionFiber A hA e z :=
  fun j => eventMask A hA e he (c j) (c j) z BooleanMaskCode.zero

omit [Fintype I] in
theorem measurable_fixedRowRoles (z : Z) : Measurable (fixedRowRoles A hA e he a b z) :=
  measurable_pi_iff.2 fun i =>
    (partitionMask_measurable (eventCodeOps A hA) eventMaskCompl (eventCodeSemantics A hA)
      (eventMaskCompl_read A hA) measurable_eventMaskCompl e he (b i) (a i) z).comp measurable_cantor_row

omit [Fintype J] in
theorem measurable_fixedColumnRoles (z : Z) : Measurable (fixedColumnRoles A hA e he c d z) :=
  measurable_pi_iff.2 fun j =>
    (partitionMask_measurable (eventCodeOps A hA) eventMaskCompl (eventCodeSemantics A hA)
      (eventMaskCompl_read A hA) measurable_eventMaskCompl e he (d j) (c j) z).comp measurable_cantor_column

def fixedRoleTerm (z : Z) (p : I → EventPartitionFiber A hA e z) (q : J → EventPartitionFiber A hA e z) :
    EventPartitionFiber A hA e z :=
  partitionOperation (eventCodeOps A hA) (eventCodeSemantics A hA) e he
    (fun f : I ⊕ J → K => t (f ∘ Sum.inl) (f ∘ Sum.inr)) z (Sum.elim p q)

theorem measurable_fixedRoleTerm (z : Z) :
    Measurable (fun p : FixedRoleHost A hA e (I:=I) (J:=J) z =>
      fixedRoleTerm A hA e he t z p.1 p.2) :=
  (partitionOperation_measurable (eventCodeOps A hA) (eventCodeSemantics A hA) e he _ z).comp
    (measurable_pi_iff.2 fun i => by
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd)

def fixedRoleComparison (z : Z) (p : I → EventPartitionFiber A hA e z)
    (q : J → EventPartitionFiber A hA e z) : Prop :=
  fixedRoleTerm A hA e he t z p q ≠ fixedRoleTerm A hA e he t z p (fixedBaselineRoles A hA e he c z)

theorem measurable_fixedRoleComparison (z : Z) :
    Measurable (fun p : FixedRoleHost A hA e (I:=I) (J:=J) z =>
      fixedRoleComparison A hA e he c t z p.1 p.2) := by
  let _ : StandardBorelSpace (EventPartitionFiber A hA e z) :=
    standardBorel_partitionArrays (eventCodeOps A hA) e z
  exact ((measurable_fixedRoleTerm A hA e he t z).eq
    ((measurable_fixedRoleTerm A hA e he t z).comp (measurable_fst.prodMk measurable_const))).not

theorem fixedRoleComparison_exact
    (h₀ : t a c = t a d) (h₁ : t b c ≠ t b d) (z : Z) (x y : MarkedCantor) :
    fixedRoleComparison A hA e he c t z
      (fixedRowRoles A hA e he a b z x) (fixedColumnRoles A hA e he c d z y) ↔
      xorDifference (ofLex x, ofLex y) ∈ A z := by
  have ht (test : Bool) : eventTermArgs A hA e he a b c d test z x y =
      Sum.elim (fixedRowRoles A hA e he a b z x)
        (if test then fixedColumnRoles A hA e he c d z y else fixedBaselineRoles A hA e he c z) := by
    cases test <;> rfl
  have tt : eventTermOutput A hA e he a b c d t true z x y =
      fixedRoleTerm A hA e he t z (fixedRowRoles A hA e he a b z x) (fixedColumnRoles A hA e he c d z y) :=
    congrArg (partitionOperation (eventCodeOps A hA) (eventCodeSemantics A hA) e he
      (fun f : I ⊕ J → K => t (f ∘ Sum.inl) (f ∘ Sum.inr)) z) (ht true)
  have tf : eventTermOutput A hA e he a b c d t false z x y =
      fixedRoleTerm A hA e he t z (fixedRowRoles A hA e he a b z x) (fixedBaselineRoles A hA e he c z) :=
    congrArg (partitionOperation (eventCodeOps A hA) (eventCodeSemantics A hA) e he
      (fun f : I ⊕ J → K => t (f ∘ Sum.inl) (f ∘ Sum.inr)) z) (ht false)
  unfold fixedRoleComparison
  rw [← tt, ← tf]
  exact (not_congr ⟨fun h=>congrArg Subtype.val h, Subtype.ext⟩).trans
    (eventTermComparison_iff A hA e he a b c d t h₀ h₁ z x y)


theorem standardBorel_fixedRoleHost (z : Z) :
    StandardBorelSpace (FixedRoleHost A hA e (I:=I) (J:=J) z) := by
  let _ : StandardBorelSpace (EventPartitionFiber A hA e z) :=
    standardBorel_partitionArrays (eventCodeOps A hA) e z
  let _ : StandardBorelSpace (I → EventPartitionFiber A hA e z) := inferInstance
  let _ : StandardBorelSpace (J → EventPartitionFiber A hA e z) := inferInstance
  exact StandardBorelSpace.prod

def fixedRoleImage (z : Z) (side : Bool) (x : FairTape) : FixedRoleHost A hA e (I:=I) (J:=J) z :=
  if side then (fixedRowRoles A hA e he a b z (toLex (fun _=>false)),fixedColumnRoles A hA e he c d z (toLex x))
  else (fixedRowRoles A hA e he a b z (toLex x),fixedBaselineRoles A hA e he c z)

omit [Fintype I] [Fintype J] in
theorem measurable_fixedRoleImage (z : Z) (side : Bool) :
    Measurable (fixedRoleImage A hA e he a b c d z side) := by
  cases side
  · exact ((measurable_fixedRowRoles A hA e he a b z).comp
      (show Measurable (toLex : FairTape → MarkedCantor) from measurable_id)).prodMk measurable_const
  · exact measurable_const.prodMk ((measurable_fixedColumnRoles A hA e he c d z).comp
      (show Measurable (toLex : FairTape → MarkedCantor) from measurable_id))

def fixedRoleComparisonSet (z : Z) : Set (FixedRoleHost A hA e (I:=I) (J:=J) z ×
    FixedRoleHost A hA e (I:=I) (J:=J) z) :=
  {p | fixedRoleComparison A hA e he c t z p.1.1 p.2.2}

theorem measurableSet_fixedRoleComparisonSet (z : Z) :
    MeasurableSet (fixedRoleComparisonSet A hA e he c t z) :=
  (measurable_fixedRoleComparison A hA e he c t z).setOf.preimage
    (measurable_fst.fst.prodMk measurable_snd.snd)

theorem fixedRoleImage_exact_comparison (h₀ : t a c = t a d) (h₁ : t b c ≠ t b d)
    (z : Z) (p : FairTape × FairTape) :
    xorDifference p ∈ A z ↔
      (fixedRoleImage A hA e he a b c d z false p.1,
        fixedRoleImage A hA e he a b c d z true p.2) ∈ fixedRoleComparisonSet A hA e he c t z :=
  (fixedRoleComparison_exact A hA e he a b c d t h₀ h₁ z (toLex p.1) (toLex p.2)).symm

end
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.measurable_fixedRoleComparison
#print axioms InvariantsUniversality.MarkedTable.fixedRoleComparison_exact
#print axioms InvariantsUniversality.MarkedTable.fixedRoleImage_exact_comparison

open Set Function
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w
variable {Z : Type u} {K : Type v} [MeasurableSpace Z] [StandardBorelSpace Z] [Countable K]
variable (A : Z → Set FairTape) (hA : MeasurableSet {p : Z × FairTape | p.2 ∈ A p.1})
variable {z z' : Z} (h : A z = A z')

include h

omit [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem markedTable_eq_of_event_eq : markedEventTable A z = markedEventTable A z' := by
  classical
  funext x y
  simp [markedEventTable,h]

theorem eventJoin_fixed (L : List CantorMask) :
    partitionJoin (eventCodeOps A hA) z L = partitionJoin (eventCodeOps A hA) z' L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change p.join (markedEventTable A z) (partitionJoin (eventCodeOps A hA) z L) =
      p.join (markedEventTable A z') (partitionJoin (eventCodeOps A hA) z' L)
    rw [ih, markedTable_eq_of_event_eq A h]

theorem eventMeet_fixed (L : List CantorMask) :
    partitionMeet (eventCodeOps A hA) z L = partitionMeet (eventCodeOps A hA) z' L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change p.meet (markedEventTable A z) (partitionMeet (eventCodeOps A hA) z L) =
      p.meet (markedEventTable A z') (partitionMeet (eventCodeOps A hA) z' L)
    rw [ih, markedTable_eq_of_event_eq A h]

omit [Countable K] in
/-- The very same padded finite-partition codes form the fiber whenever
the literal event is the same; this is not merely an isomorphism type. -/
theorem eventPartitionValid_eq (e : ℕ → K) (p : K → CantorMask) :
    partitionGloballyValid (eventCodeOps A hA) e z p ↔
      partitionGloballyValid (eventCodeOps A hA) e z' p := by
  unfold partitionGloballyValid
  simp only [eventJoin_fixed A hA h]
  change ((∀ x y, x ≠ y → (p x).meet (markedEventTable A z) (p y) = BooleanMaskCode.zero) ∧ _) ↔
    ((∀ x y, x ≠ y → (p x).meet (markedEventTable A z') (p y) = BooleanMaskCode.zero) ∧ _)
  rw [markedTable_eq_of_event_eq A h]

omit [Countable K] in
theorem eventPartitionOperation_values_eq {I : Type w} [Fintype I]
    (e : ℕ → K) (op : (I→K)→K) (p : I→K→CantorMask) :
    partitionLift (eventCodeOps A hA) e op z p = partitionLift (eventCodeOps A hA) e op z' p := by
  funext k
  simp only [partitionLift, partitionLiftStage, eventMeet_fixed A hA h, eventJoin_fixed A hA h]

/-- The marked field has literally identical operation tables on equal-event
fibers. The coordinate map is identity, and is Borel both ways. -/
def eventFiber_reindexIdentity (e : ℕ → K) : EventPartitionFiber A hA e z ≃ᵐ EventPartitionFiber A hA e z' where
  toFun p := ⟨p.val,(eventPartitionValid_eq A hA h e p.val).1 p.property⟩
  invFun p := ⟨p.val,(eventPartitionValid_eq A hA h e p.val).2 p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

end
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.eventPartitionOperation_values_eq
#print axioms InvariantsUniversality.MarkedTable.eventFiber_reindexIdentity
