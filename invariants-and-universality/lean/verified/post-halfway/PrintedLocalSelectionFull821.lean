import PrintedLocalSelectionMeasureCanonical821
import PrintedLocalSelectionCategory821

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

def partialSelectionMasses (R : Tape→Tape→Prop) : Set ℝ≥0∞ :=
  {v | ∃ (S : Set Tape) (g : Tape→Tape),MeasurableSet S ∧ Measurable g ∧
    (∀ r∈S,R r (g r)) ∧ fairHaar S=v}

theorem local_selection_measure (ad : RawTapeDeterminacy) (R : Tape→Tape→Prop)
    (total : ∀ r,∃ t,R r t) (det : MeasureSelectionGames R) :
    ∃ g : Tape→Tape,Measurable g ∧ ∀ᵐ r ∂fairHaar,R r (g r) := by
  classical
  let V := partialSelectionMasses R
  have named : V.Nonempty := ⟨0,∅,fun _ _=>false,MeasurableSet.empty,measurable_const,
    fun _ h=>(notMem_empty _ h).elim,measure_empty⟩
  have upper : BddAbove V := ⟨1,by
    rintro _ ⟨S,_,_,_,_,rfl⟩
    exact (measure_mono (subset_univ S)).trans_eq measure_univ⟩
  obtain ⟨m,_,l,hm⟩ := exists_seq_tendsto_sSup named upper
  choose T f mT mf valid eq using hm
  let U := ⋃ n,T n
  have mu : MeasurableSet U := MeasurableSet.iUnion mT
  have df : Pairwise (fun i j=>EqOn (f i) (f j) (disjointed T i∩disjointed T j)) := by
    intro i j neq r h
    exact ((Set.disjoint_left.mp (disjoint_disjointed T neq)) h.1 h.2).elim
  obtain ⟨g,mg,eg⟩ := exists_measurable_piecewise (disjointed T) (fun n=>(MeasurableSet.disjointed mT n)) f mf df
  have ok (r : Tape) (h : r∈U) : R r (g r) := by
    have hd : r∈⋃ n,disjointed T n := by rwa [iUnion_disjointed]
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    rw [eg n hn]
    exact valid n r (disjointed_subset T n hn)
  have score : fairHaar U=sSup V := by
    have mem : fairHaar U∈V := ⟨U,g,mu,mg,ok,rfl⟩
    refine (le_sSup mem).antisymm (le_of_tendsto' l fun n=>?_ )
    rw [←eq n]
    exact measure_mono (subset_iUnion T n)
  have conull : fairHaar Uᶜ=0 := by
    by_contra p
    obtain ⟨B,g',bm,mg',sub,b0,ok'⟩ := local_selection_positive_borel_part ad R total det Uᶜ p
    have dis : Disjoint U B := Set.disjoint_left.mpr fun r h hn=>sub hn h
    have combine (r : Tape) (h : r∈U∪B) : R r ((B.piecewise g' g) r) := by
      by_cases e : r∈B
      · rw [Set.piecewise_eq_of_mem _ _ _ e]
        exact ok' r e
      · rw [Set.piecewise_eq_of_notMem _ _ _ e]
        exact ok r (h.resolve_right e)
    have bound : fairHaar (U∪B)≤fairHaar U := by
      rw [score]
      exact le_sSup ⟨U∪B,B.piecewise g' g,mu.union bm,mg'.piecewise bm mg,combine,rfl⟩
    rw [measure_union dis bm] at bound
    exact b0 (by
      have hz := ENNReal.le_of_add_le_add_left (measure_ne_top fairHaar U)
        (show fairHaar U+fairHaar B≤fairHaar U+0 by simpa only [add_zero] using bound)
      exact nonpos_iff_eq_zero.mp hz)
  refine ⟨g,mg,(ae_iff.mpr (show fairHaar {r | r∉U}=0 from conull)).mono fun r hr=>?_⟩
  exact ok r hr

structure LocalSelectionGames (R : Tape→Tape→Prop) : Prop where
  tape : RawTapeDeterminacy
  measure : MeasureSelectionGames R
  category : CategorySelectionGameDetermined R

/-- The selected functions are actual Borel functions on the whole raw
tape. The agreement domains may be different, and the relation has no
Borel or analytic assumption. Determinacy is recorded only for the
actual games used in the printed proof. -/
theorem printed_local_selection_8_2_1 (R : Tape→Tape→Prop) (total : ∀ r,∃ t,R r t)
    (games : LocalSelectionGames R) :
    (∃ g : Tape→Tape,Measurable g ∧ ∀ᵐ r ∂fairHaar,R r (g r)) ∧
    (∃ h : Tape→Tape,Measurable h ∧ ∀ᶠ r in residual Tape,R r (h r)) :=
  ⟨local_selection_measure games.tape R total games.measure,
    local_selection_category R total games.category⟩

#print axioms local_selection_measure
#print axioms printed_local_selection_8_2_1
end
end InvariantsUniversality.Chapter8.LocalSelection
