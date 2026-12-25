import IUGregoryActualBooleanAnalyticCodeIndependence
import IUGregoryActualClosedProjectionValue
import IUGregoryActualInjectiveCollapsingBorelClip

namespace InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical

/-- A roster need only enumerate the used forbidden rows. The
conditional on actual bank membership is part of the literal code. -/
theorem actual_bankCode_eval_of_covers (e : ℕ→ForbiddenCylinder) (F : Set ForbiddenCylinder)
    (covers : ∀ b∈F,∃ n,e n=b) (q : ValueList) :
    (bankCode e F).eval q ↔ AvoidsForbidden F (evenRead q) (decodeJoinedWitness (oddRead q)) := by
  change (∀ n, (if e n∈F then .neg (bankMatch (e n)) else bankTrue).eval q) ↔ _
  constructor
  · intro h b hb hit
    obtain ⟨j,rfl⟩ := covers b hb
    have t := h j
    rw [ite_eq_left hb] at t
    exact t ((bankMatch_eval q (e j)).mpr hit)
  · intro avoid j
    by_cases h : e j∈F
    · rw [ite_eq_left h]
      exact fun m=>avoid (e j) h ((bankMatch_eval q (e j)).mp m)
    · rw [ite_eq_right h]
      exact bankTrue_eval q

end InvariantsUniversality.GregoryCollapse.NamedClosedWitness

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function EastonGround MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryFragment.BooleanTreeRank
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open scoped Classical
universe d

theorem potentialProjectionValue_eq_of_two_actual_rosters {D : Type d}
    (g : D→Cantor) (F : Set ForbiddenCylinder) (e d : ℕ→ForbiddenCylinder)
    (ce : ∀ b∈F,∃ n,e n=b) (cd : ∀ b∈F,∃ n,d n=b) :
    potentialProjectionValue g e F = potentialProjectionValue g d F := by
  unfold potentialProjectionValue
  apply iSup_congr
  intro W
  exact enumerationBoolean_ext _ _ _ fun q =>
    (actual_bankCode_eval_of_covers e F ce q).trans
      (actual_bankCode_eval_of_covers d F cd q).symm

theorem actual_collapse_analytic_bank_code_independent_on_original_carrier {D : Type d} [Infinite D]
    (g : D→Cantor) (hg : Injective g) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (F G : Set ForbiddenCylinder)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w)) :
    potentialProjectionValue g e F = potentialProjectionValue g e G := by
  obtain ⟨c,hc⟩ := EnumerationTest.exists_code_of_borel firstJump_injectiveLists_borel
  have read (q : ValueList) : c.eval q↔Injective q := (Set.ext_iff.mp hc q).symm
  have top := actualCollapse_original_injective_code_top g hg c read
  exact actual_analytic_banks_same_named_projection_on_injective
    (groundBitEvent g) F G e onto same c read top

theorem actual_collapse_analytic_bank_code_independent_on_injective
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e) (F G : Set ForbiddenCylinder)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w))
    (S : Set Cantor) [Infinite S] :
    potentialProjectionValue (Subtype.val : S→Cantor) e F =
      potentialProjectionValue (Subtype.val : S→Cantor) e G :=
  actual_collapse_analytic_bank_code_independent_on_original_carrier
    (Subtype.val : S→Cantor) Subtype.val_injective e onto F G same

/-- Arbitrary original carriers and independently enumerated banks.
The actual Boolean value equality is established on the original
carrier. In particular the poset and condition need not be transported. -/
theorem actual_projection_independent_of_closed_bank_on_carrier {D : Type d} [Infinite D]
    (g : D→Cantor) (hg : Injective g)
    (common : ℕ→ForbiddenCylinder) (onto : Surjective common)
    (F G : Set ForbiddenCylinder) (e d : ℕ→ForbiddenCylinder)
    (ce : ∀ b∈F,∃ n,e n=b) (cd : ∀ b∈G,∃ n,d n=b)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w)) :
    potentialProjectionValue g e F = potentialProjectionValue g d G := by
  calc
    _ = potentialProjectionValue g common F :=
      potentialProjectionValue_eq_of_two_actual_rosters g F e common ce (fun b _=>onto b)
    _ = potentialProjectionValue g common G :=
      actual_collapse_analytic_bank_code_independent_on_original_carrier g hg common onto F G same
    _ = _ :=
      potentialProjectionValue_eq_of_two_actual_rosters g G common d (fun b _=>onto b) cd

theorem actual_projection_independent_of_closed_bank_and_row_order
    (common : ℕ→ForbiddenCylinder) (onto : Surjective common)
    (F G : Set ForbiddenCylinder) (e d : ℕ→ForbiddenCylinder)
    (ce : ∀ b∈F,∃ n,e n=b) (cd : ∀ b∈G,∃ n,d n=b)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w))
    (S : Set Cantor) [Infinite S] :
    potentialProjectionValue (Subtype.val : S→Cantor) e F =
      potentialProjectionValue (Subtype.val : S→Cantor) d G :=
  actual_projection_independent_of_closed_bank_on_carrier (Subtype.val : S→Cantor)
    Subtype.val_injective common onto F G e d ce cd same

theorem actual_projection_independent_on_original_carrier_at_condition
    {D : Type d} [Infinite D]
    (g : D→Cantor) (hg : Injective g) (p : CollapseCondition D)
    (common : ℕ→ForbiddenCylinder) (onto : Surjective common)
    (F G : Set ForbiddenCylinder) (e d : ℕ→ForbiddenCylinder)
    (ce : ∀ b∈F,∃ n,e n=b) (cd : ∀ b∈G,∃ n,d n=b)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w)) :
    condition p≤potentialProjectionValue g e F ↔ condition p≤potentialProjectionValue g d G := by
  rw [actual_projection_independent_of_closed_bank_on_carrier g hg common onto F G e d ce cd same]

end InvariantsUniversality.GregoryCollapse.CollapseCondition

#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_projection_independent_of_closed_bank_and_row_order
#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_projection_independent_on_original_carrier_at_condition
