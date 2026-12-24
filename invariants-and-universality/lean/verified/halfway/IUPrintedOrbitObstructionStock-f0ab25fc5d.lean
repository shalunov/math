import IUPrintedStabilizerJumpStock

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter Topology MeasureTheory Function Ordinal
open Chapter4.Interval Chapter4.FiberTests Chapter4.CategoryNames Chapter4.CategoryAlgebra
open scoped Classical
noncomputable section
universe u v w

/-- An actual orbit, with its action inherited via the inclusion. -/
def OccursAsNamedOrbit {G Z : Type*} [Group G] [MulAction G Z] (H : Subgroup G) : Prop :=
  ∃ z : Z,∃ f : (G ⧸ H) ≃ MulAction.orbit G z,
    ∀ (g : G) x,(f (g • x)).val=g • (f x).val

theorem occursAsNamedOrbit_iff_embedding {G Z : Type*} [Group G] [MulAction G Z] (H : Subgroup G) :
    OccursAsNamedOrbit (Z:=Z) H ↔ (∃ f : (G ⧸ H) ↪ Z,∀ (g : G) x,f (g • x)=g • f x) := by
  constructor
  · rintro ⟨z,f,hf⟩
    exact ⟨⟨fun x=>(f x).val,Subtype.val_injective.comp f.injective⟩,hf⟩
  · intro hf
    obtain ⟨z,hz⟩ := (cosetEquivariantEmbedding_iff_stabilizer (Z:=Z) H).mp hf
    subst H
    refine ⟨z,(MulAction.orbitEquivQuotientStabilizer G z).symm,?_⟩
    intro g x
    exact MulAction.ofQuotientStabilizer_smul G z g x

def chosenNamedPointCode (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] : Y→ℕ→Bool :=
  (exists_nicePoint_code Y).choose

theorem chosenNamedPointCode_embedding (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] :
    MeasurableEmbedding (chosenNamedPointCode Y) :=
  (exists_nicePoint_code Y).choose_spec

private theorem canonicalSource_nonempty {c : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem c) (hc : Countable (Iio c)) :
    Nonempty (GenericTower M) := by
  let _ : Countable (Rank c) := hc
  let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault _⟩
  exact (printedGenericDiagrams_dense (printedDiagramSpec M.schedule)).nonempty.to_subtype

def canonicalCohenJumpSubgroup (c : Ordinal.{u}) (hc : Countable (Iio c)) :
    Subgroup CommonCohenGroup :=
  let M := instantiatedPrintedIntervalTheorem c hc
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := canonicalSource_nonempty M hc
  genericJumpCohenStabilizer M hc (chosenNamedPointCode_embedding (GenericTower M))
    (commonCohenAlgebra (GenericTower M)).some

def AnalyticTargetHasOrbit {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Chapter1.Relation Y} (eR : Equivalence R) (H : Subgroup CommonCohenGroup) : Prop :=
  OccursAsNamedOrbit (Z:=NamedPointClasses (X:=ℕ→Bool) (chosenNamedPointCode_embedding Y) eR) H

theorem fs_reduces_iff_target_has_orbit
    {c : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio c)) (hp : 0<c)
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Chapter1.Relation Y} (eR : Equivalence R) (hR : AnalyticBorelGraph R) :
    Chapter1.Reduces (FS L c).rel R ↔ AnalyticTargetHasOrbit eR (canonicalCohenJumpSubgroup c hc) := by
  let := upgradeStandardBorel Y
  let M := instantiatedPrintedIntervalTheorem c hc
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := canonicalSource_nonempty M hc
  have h : Chapter1.Reduces (FS L c).rel R ↔ Chapter1.Reduces (FS M.L c).rel R :=
    ⟨Chapter1.Reduces.trans (fsChangeLadders M.L L c hc),
      Chapter1.Reduces.trans (fsChangeLadders L M.L c hc)⟩
  rw [h,AnalyticTargetHasOrbit,occursAsNamedOrbit_iff_embedding,canonicalCohenJumpSubgroup]
  exact printed_stabilizer_jump_4_4_3 M hc hp (chosenNamedPointCode_embedding (GenericTower M))
    (commonCohenAlgebra (GenericTower M)).some (chosenNamedPointCode_embedding Y) eR hR

/-- Printed 4.4.4, first assertion. No orbit occurrence, rather than
failure of a particular choice of output class. -/
theorem printed_orbit_obstruction_4_4_4
    {a b : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a)) (hb : 0<b) (hba : b≤a)
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Chapter1.Relation Y} (eR : Equivalence R) (hR : AnalyticBorelGraph R) :
    AllHomomorphismsForce (FS L a).rel R (FS L b).rel ↔
      ¬ AnalyticTargetHasOrbit eR (canonicalCohenJumpSubgroup (badCutThreshold a b)
        (countableOrdinalDown hc (badCutThreshold_mem (a:=a) hb).1)) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  have ha : 0<a := hb.trans_le hba
  have hA : Chapter1.Reduces (FS M.L a).rel (FS L a).rel := fsChangeLadders M.L L a hc
  have hA' : Chapter1.Reduces (FS L a).rel (FS M.L a).rel := fsChangeLadders L M.L a hc
  let _ : StandardBorelSpace (FS L a).carrier := fsStandard L a
  let _ : Nonempty (FS L a).carrier := ⟨(FS L a).point⟩
  let := upgradeStandardBorel (FS L a).carrier
  let := upgradeStandardBorel Y
  have hEq := positive_forced_target_iff_of_canonization_and_strictness hc ha M
    (FS L a).rel R eR hR (actual_analytic_canonization_of_411 hc ha M)
    (fsStrictBelow_of_countable hc M.L) hA hA' b hb hba
  have hbC := countableOrdinalDown hc hba
  have hForce :
      AllHomomorphismsForce (FS L a).rel R (FS L b).rel ↔
        AllHomomorphismsForce (FS L a).rel R (FS M.L b).rel := by
    constructor <;> intro h f hf <;> obtain ⟨x,hx⟩ := h f hf
    · exact ⟨x,Chapter1.Reduces.trans (fsChangeLadders M.L L b hbC) hx⟩
    · exact ⟨x,Chapter1.Reduces.trans (fsChangeLadders L M.L b hbC) hx⟩
  exact hForce.trans (hEq.trans (not_congr
    (fs_reduces_iff_target_has_orbit M.L (countableOrdinalDown hc (badCutThreshold_mem (a:=a) hb).1)
      (badCutThreshold_pos hb hba) eR hR)))

/-- In the printed conditional calculation, a rule of zero length
is automatic; a positive rule is exactly the specified orbit test. -/
theorem printed_interval_rule_orbit_test_4_4_4
    {c : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio c))
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Chapter1.Relation Y} (eR : Equivalence R) (hR : AnalyticBorelGraph R) :
    Chapter1.Reduces (IntervalCode L c).rel R ↔
      c=0 ∨ AnalyticTargetHasOrbit eR (canonicalCohenJumpSubgroup c hc) := by
  by_cases h : c=0
  · subst c
    exact iff_of_true (trivialInterval_reduces L (fun _ : Unit=>R) (fun _=>eR.refl) ()) (Or.inl rfl)
  · rw [IntervalCode,ite_eq_right h,or_iff_right h]
    exact fs_reduces_iff_target_has_orbit L hc (pos_iff_ne_zero.mpr h) eR hR

theorem printed_cut_rule_admissible_iff_orbits_4_4_4
    {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {ι : Type v} {ρ : Type w} {Y : ρ→Type*}
    [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
    (S T : ρ→Set ι) (Q : ∀ r,Chapter1.Relation (Y r))
    (eQ : ∀ r,Equivalence (Q r)) (hQ : ∀ r,AnalyticBorelGraph (Q r))
    (j : ι→Ordinal.{u}) (hj : ∀ i,j i≤a) :
    CutAdmissible (a:=a) L S T Q j ↔
      ∀ r,let c := Chapter1.tail (Chapter1.cut j (T r)) (Chapter1.cut j (S r))
          let hc' : Countable (Iio c) := countableOrdinalDown hc
            ((Ordinal.sub_le_self (Chapter1.cut j (T r)) (Chapter1.cut j (S r))).trans (Chapter1.cut_le_height hj _))
          c=0 ∨ AnalyticTargetHasOrbit (eQ r) (canonicalCohenJumpSubgroup c hc') := by
  refine ⟨fun h r=>?_,fun h=>⟨hj,fun r=>?_⟩⟩
  · exact (printed_interval_rule_orbit_test_4_4_4 L _ (eQ r) (hQ r)).mp (h.2 r)
  · exact (printed_interval_rule_orbit_test_4_4_4 L _ (eQ r) (hQ r)).mpr (h r)


/-- The complete numerical condition on a proposed vector includes its
original height inequalities and exactly the orbit conditions. -/
theorem printed_cut_admissible_iff_orbits_4_4_4
    {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {ι : Type v} {ρ : Type w} {Y : ρ→Type*}
    [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
    (S T : ρ→Set ι) (Q : ∀ r,Chapter1.Relation (Y r))
    (eQ : ∀ r,Equivalence (Q r)) (hQ : ∀ r,AnalyticBorelGraph (Q r))
    (j : ι→Ordinal.{u}) :
    CutAdmissible (a:=a) L S T Q j ↔
      ∃ hj : ∀ i,j i≤a,
        ∀ r,let c := Chapter1.tail (Chapter1.cut j (T r)) (Chapter1.cut j (S r))
            let hc' : Countable (Iio c) := countableOrdinalDown hc
              ((Ordinal.sub_le_self (Chapter1.cut j (T r)) (Chapter1.cut j (S r))).trans
                (Chapter1.cut_le_height hj _))
            c=0 ∨ AnalyticTargetHasOrbit (eQ r) (canonicalCohenJumpSubgroup c hc') :=
  ⟨fun h=>⟨h.1,(printed_cut_rule_admissible_iff_orbits_4_4_4 L hc S T Q eQ hQ j h.1).mp h⟩,
    fun ⟨hj,h⟩=>(printed_cut_rule_admissible_iff_orbits_4_4_4 L hc S T Q eQ hQ j hj).mpr h⟩

#print axioms printed_cut_admissible_iff_orbits_4_4_4

#print axioms printed_orbit_obstruction_4_4_4
#print axioms printed_interval_rule_orbit_test_4_4_4
#print axioms printed_cut_rule_admissible_iff_orbits_4_4_4
end
end InvariantsUniversality.Chapter4.MeagerSpectrum
