import IUPrintedDegreeCNFUpperStock
import IUPrintedDegreeCNFLowerStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Set Function
open Chapter4.FiberTests DegreeOrdinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 4900000

/-- Uniform bound over all finite palettes for actual invariant unordered
pair colorings on the printed raw tower. -/
def PrintedFinitePaletteDegreeBound {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a) (d : ℕ) : Prop :=
  ∀ (C : Type (u+1)) [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (c : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C),
      PrintedPairColoringValid N c→PrintedPairRestrictionFor N (ActualPrefix M b) d c

namespace DegreeOrdinal
variable {a b : Ordinal.{u}} (A : DegreeCNF a)
local notation "Es" => A.exponents
local notation "Full" => sums Es

theorem width_infinite (i : Fin A.exponents.length) : ω≤width Es i := by
  have h : (1 : Ordinal.{u})≤A.exponents.get i :=
    one_le_iff_ne_zero.mpr (A.positive _ (List.get_mem _ _)).ne'
  simpa only [width,Ordinal.opow_one] using
    (Ordinal.opow_le_opow_iff_right (a:=(ω : Ordinal.{u})) one_lt_omega0).mpr h

theorem prefix_plus_finite_lt (j : ℕ) (hj : j<A.exponents.length) (l : ℕ) :
    start Es j+(l : Ordinal.{u})<start Es (j+1) := by
  rw [start_next Es ⟨j,hj⟩]
  exact add_lt_add_right ((Ordinal.natCast_lt_omega0 l).trans_le (width_infinite A ⟨j,hj⟩)) _

variable (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
  (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b) (hba : b≤a)

include ca in
private theorem cnf_worst_restriction {d : ℕ} (H : PrintedFinitePaletteDegreeBound M N d) :
    PrintedPairRestrictionFor N (ActualPrefix M b) d (cnfWorst A ∘ printedPairSymbol N.schedule) := by
  apply H (CNFPalette A)
  exact ⟨(Measurable.of_discrete (f:=cnfWorst A)).comp (printedPairSymbol_measurable N.schedule ca),
    fun p q h₁ h₂=>congrArg (cnfWorst A) (printedPairSymbol_invariance N.schedule ca p q h₁ h₂),
    fun p q h₁ h₂=>congrArg (cnfWorst A) (printedPairSymbol_symm N.schedule ca p q h₁ h₂)⟩

include cb ca hb hba in
private theorem cnf_finite_upper_at_bound {i m d : ℕ}
    (hi : i≤A.exponents.length) (hm : m≤A.tail) (hD : 2*i+2*m+(2*m-A.tail-1)≤d) (hd : 1≤d)
    (hex : (m=0 ∧ b≤start Es i) ∨ (i=A.exponents.length ∧ b≤Full+(m : Ordinal.{u}))) :
    PrintedFinitePaletteDegreeBound M N d := by
  intro C hf _ _ c hC
  let _ : Countable (Rank b) := cb
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel cb M
  let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault _⟩
  let _ : Nonempty C := ⟨c (Classical.choice (printedInequivalentPair_nonempty N ca (hb.trans_le hba)))⟩
  apply (printed_pair_test_4_5_2 N (ActualPrefix M b)
    (prefixEquivalence M.L cb (printedDiagramSpec M.schedule) b)
    (prefixBorel M.L cb (printedDiagramSpec M.schedule) b) ca (hb.trans_le hba) d hd).2 _ c hC
  intro q
  obtain ⟨X,hX,F,hF,sub⟩ := cnf_finite_palette_upper A i m hi hm hex M N cb ca q
  exact ⟨X,hX,F,hF.trans hD,sub⟩

include cb ca hb hba in
theorem printed_cnf_head_degree {i d : ℕ} (hi : i≤A.exponents.length)
    (hLast : b≤start Es i) (hMin : ∀ k < i,start Es k<b) :
    PrintedFinitePaletteDegreeBound M N d ↔ 2*i≤d := by
  constructor
  · intro H
    obtain ⟨T,hT,hF⟩ := cnfWorst_copy_bound A M N cb ca hb d (cnf_worst_restriction A M N ca H)
    let j := (blockHits A T).card
    let l := (tailHits A T).card
    have hJ : i≤j+l := by
      by_contra! h
      by_cases hl : l=0
      · have hj : j < i := by omega
        change b≤start Es j+(l : Ordinal.{u}) at hT
        rw [hl,Nat.cast_zero,add_zero] at hT
        exact (hMin j hj).not_ge hT
      · have hj : j+1 < i := by omega
        have hj' : j<A.exponents.length := (Nat.lt_of_succ_lt hj).trans_le hi
        exact (hMin (j+1) hj).not_ge (hT.trans (prefix_plus_finite_lt A j hj' l).le)
    change 2*j+2*l+(2*l-A.tail-1)≤d at hF
    omega
  · intro h
    have hip : 0 < i := by
      by_contra! H
      have e : i=0 := Nat.eq_zero_of_le_zero H
      rw [e,start_zero] at hLast
      exact hb.not_ge hLast
    apply cnf_finite_upper_at_bound A M N cb ca hb hba (m:=0) hi (Nat.zero_le _) _ (by omega)
      (Or.inl ⟨rfl,hLast⟩)
    omega

include cb ca hb hba in
theorem printed_cnf_tail_degree {m d : ℕ} (hm : 0<m) (hmN : m≤A.tail)
    (hEq : b=Full+(m : Ordinal.{u})) :
    PrintedFinitePaletteDegreeBound M N d ↔ 2*A.exponents.length+2*m+(2*m-A.tail-1)≤d := by
  constructor
  · intro H
    obtain ⟨T,hT,hF⟩ := cnfWorst_copy_bound A M N cb ca hb d (cnf_worst_restriction A M N ca H)
    let j := (blockHits A T).card
    let l := (tailHits A T).card
    have all : j=A.exponents.length := by
      apply (blockHits_card_le A T).antisymm
      by_contra! h
      have u := (prefix_plus_finite_lt A j h l).trans_le
        ((start_mono Es (Nat.succ_le_iff.mpr h)).trans_eq (start_top Es))
      have e : Full≤b := by
        simpa only [hEq] using (le_self_add : Full≤Full+(m : Ordinal.{u}))
      exact u.not_ge (e.trans hT)
    have tail : m≤l := by
      change b≤start Es j+(l : Ordinal.{u}) at hT
      rw [all,start_top,hEq] at hT
      exact Nat.cast_le.mp ((add_le_add_iff_left _).mp hT)
    change 2*j+2*l+(2*l-A.tail-1)≤d at hF
    omega
  · intro hd
    exact cnf_finite_upper_at_bound A M N cb ca hb hba le_rfl hmN hd (by omega) (Or.inr ⟨rfl,hEq.le⟩)

private theorem least_cnf_head (h : b≤Full) :
    ∃ i≤A.exponents.length,b≤start Es i ∧ ∀ k < i,start Es k<b := by
  let H : ∃ k : ℕ,b≤start Es k := ⟨A.exponents.length,(start_top Es).symm ▸ h⟩
  exact ⟨Nat.find H,Nat.find_min' H ((start_top Es).symm ▸ h),Nat.find_spec H,fun _ h=>
    lt_of_not_ge (Nat.find_min H h)⟩

private theorem unique_cnf_head {i j : ℕ} (hi : b≤start Es i) (hj : b≤start Es j)
    (hi' : ∀ k < i,start Es k<b) (hj' : ∀ k < j,start Es k<b) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((hj' _ h).not_ge hi).elim
  · exact h
  · exact ((hi' _ h).not_ge hj).elim

/-- The first printed formula uses the least endpoint whose block
count covers b; the second uses the actual finite tail offset. -/
def printedDegreeFormula (A : DegreeCNF a) (b : Ordinal.{u}) : ℕ :=
  if h : b≤sums A.exponents then
    2*(least_cnf_head A h).choose
  else
    let z : ℕ := if h : b-sums A.exponents<ω then (Ordinal.lt_omega0.mp h).choose else 0
    2*A.exponents.length+2*z+(2*z-A.tail-1)

theorem printedDegreeFormula_head {i : ℕ} (hi : b≤start Es i) (hind : i≤A.exponents.length)
    (hMin : ∀ k < i,start Es k<b) : printedDegreeFormula A b=2*i := by
  have h : b≤Full := hi.trans ((start_mono Es hind).trans_eq (start_top Es))
  rw [printedDegreeFormula,dite_eq_left h]
  exact congrArg (2*·) (unique_cnf_head A (least_cnf_head A h).choose_spec.2.1 hi
    (least_cnf_head A h).choose_spec.2.2 hMin)

theorem printedDegreeFormula_tail {m : ℕ} (hm : 0<m) (he : b=Full+(m : Ordinal.{u})) :
    printedDegreeFormula A b=2*A.exponents.length+2*m+(2*m-A.tail-1) := by
  have hmO : (0 : Ordinal.{u})<(m : Ordinal.{u}) := by exact_mod_cast hm
  have ht : Full<b := by simpa only [he,add_zero] using add_lt_add_right hmO Full
  have e : b-Full=(m : Ordinal.{u}) := by rw [he,Ordinal.add_sub_cancel]
  have hLT : b-Full<ω := e.symm ▸ Ordinal.natCast_lt_omega0 m
  have hz : (Ordinal.lt_omega0.mp hLT).choose=m :=
    Nat.cast_inj.mp ((Ordinal.lt_omega0.mp hLT).choose_spec.symm.trans e)
  rw [printedDegreeFormula,dite_eq_right ht.not_ge,dite_eq_left hLT,hz]

include cb ca hb hba in
/-- Exact least bound in both finite-palette cases, without a hypothesis
that the first selected tail level is a successor. -/
theorem printed_pair_degree_4_5_4_finite_palette (d : ℕ) :
    PrintedFinitePaletteDegreeBound M N d ↔ printedDegreeFormula A b≤d := by
  by_cases h : b≤Full
  · obtain ⟨i,hi,hi',hl⟩ := least_cnf_head A h
    rw [printedDegreeFormula_head A hi' hi hl]
    exact printed_cnf_head_degree A M N cb ca hb hba hi hi' hl
  · have hPos : 0<b-Full := pos_iff_ne_zero.mpr (Ordinal.sub_ne_zero_iff_lt.mpr (lt_of_not_ge h))
    have hc : b-Full≤(A.tail : Ordinal.{u}) := by
      apply Ordinal.sub_le.mpr
      exact hba.trans_eq A.height.symm
    obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp (hc.trans_lt (Ordinal.natCast_lt_omega0 A.tail))
    have hmP : 0<m := by
      have hmo : (0 : Ordinal.{u})<(m : Ordinal.{u}) := hm ▸ hPos
      exact_mod_cast hmo
    have hmN : m≤A.tail := Nat.cast_le.mp (hm ▸ hc)
    have hEq : b=Full+(m : Ordinal.{u}) := by
      rw [←hm,Ordinal.add_sub_cancel_of_le (le_of_lt (lt_of_not_ge h))]
    rw [printedDegreeFormula_tail A hmP hEq]
    exact printed_cnf_tail_degree A M N cb ca hb hba hmP hmN hEq

end DegreeOrdinal
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.printed_pair_degree_4_5_4_finite_palette
