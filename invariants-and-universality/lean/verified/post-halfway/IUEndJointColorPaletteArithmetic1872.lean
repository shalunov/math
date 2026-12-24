import IUEndJointColorTailReflection1872

universe u
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open scoped Classical
noncomputable section

set_option maxHeartbeats 2350000

/-- The numerical estimate in the two cases of 4.5.4 needs only the
forced symbols, so it applies to the shifted T in one real fibre. -/
theorem cnf_formula_of_forced_colors {d b : Ordinal.{u}} (A : DegreeCNF d)
    (_hb : 0<b) (hbd : b≤d) (T : Set (Rank d)) (e : T ≃o Rank b)
    (F : Finset (CNFPalette A))
    (cover : cnfWorst A '' PrintedForcedAlphabet T⊆(↑F : Set (CNFPalette A))) :
    printedDegreeFormula A b≤F.card := by
  let Es := A.exponents
  let Full := sums Es
  have hT := chosen_rank_capacity A T e
  have hF := cnfWorst_atLeast A T F cover
  let j := (blockHits A T).card
  let l := (tailHits A T).card
  change b≤start Es j+(l : Ordinal.{u}) at hT
  change 2*j+2*l+(2*l-A.tail-1)≤F.card at hF
  by_cases h : b≤Full
  · let test : ∃ k : ℕ,b≤start Es k := ⟨Es.length,(start_top Es).symm ▸ h⟩
    let i := Nat.find test
    have hi : i≤Es.length := Nat.find_min' test ((start_top Es).symm ▸ h)
    have hi' : b≤start Es i := Nat.find_spec test
    have hmin (k : ℕ) (hk : k < i) : start Es k<b :=
      lt_of_not_ge (Nat.find_min test hk)
    rw [printedDegreeFormula_head A hi' hi hmin]
    have cap : i≤j+l := by
      by_contra! hc
      by_cases hl : l=0
      · have hj : j < i := by omega
        rw [hl,Nat.cast_zero,add_zero] at hT
        exact (hmin j hj).not_ge hT
      · have hj : j+1 < i := by omega
        have hji : j < Es.length := (Nat.lt_of_succ_lt hj).trans_le hi
        exact (hmin (j+1) hj).not_ge (hT.trans
          (prefix_plus_finite_lt A j hji l).le)
    omega
  · have hPos : 0<b-Full := pos_iff_ne_zero.mpr (Ordinal.sub_ne_zero_iff_lt.mpr (lt_of_not_ge h))
    have hc : b-Full≤(A.tail : Ordinal.{u}) := Ordinal.sub_le.mpr (hbd.trans_eq A.height.symm)
    obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp (hc.trans_lt (Ordinal.natCast_lt_omega0 A.tail))
    have hmP : 0<m := by
      have hh : (0 : Ordinal.{u})<(m : Ordinal.{u}) := hm ▸ hPos
      exact_mod_cast hh
    have hmN : m≤A.tail := Nat.cast_le.mp (hm ▸ hc)
    have hEq : b=Full+(m : Ordinal.{u}) := by
      rw [←hm,Ordinal.add_sub_cancel_of_le (le_of_lt (lt_of_not_ge h))]
    rw [printedDegreeFormula_tail A hmP hEq]
    have all : j=Es.length := by
      apply (blockHits_card_le A T).antisymm
      by_contra! hlt
      have hu := (prefix_plus_finite_lt A j hlt l).trans_le
        ((start_mono Es (Nat.succ_le_iff.mpr hlt)).trans_eq (start_top Es))
      have eb : Full≤b := by
        simpa only [hEq,add_zero] using (le_self_add : Full≤Full+(m : Ordinal.{u}))
      exact hu.not_ge (eb.trans hT)
    have tail : m≤l := by
      rw [all,start_top,hEq] at hT
      exact Nat.cast_le.mp ((add_le_add_iff_left _).mp hT)
    change 2*Es.length+2*m+(2*m-A.tail-1)≤F.card
    omega

theorem forced_symbols_two_per_rank {d b : Ordinal.{u}} (T : Set (Rank d))
    (e : T ≃o Rank b) (F : Finset (PrintedPairSymbols d)) (cover : PrintedForcedAlphabet T⊆↑F) :
    Finite (Rank b) ∧ 2*Nat.card (Rank b)≤F.card := by
  let f (p : Bool×Rank b) : F :=
    let s := printedForcedAlphabet_equiv T (Sum.inl (p.1,e.symm p.2))
    ⟨s.1,cover s.2⟩
  have inf : Injective f := by
    intro p q h
    have H : printedForcedAlphabet_equiv T (Sum.inl (p.1,e.symm p.2)) =
        printedForcedAlphabet_equiv T (Sum.inl (q.1,e.symm q.2)) :=
      Subtype.ext (congrArg (fun s : F=>s.1) h)
    have eq := Sum.inl.inj ((printedForcedAlphabet_equiv T).injective H)
    exact Prod.ext (congrArg (fun v : Bool×T=>v.1) eq)
      (e.symm.injective (congrArg (fun v : Bool×T=>v.2) eq))
  have le := Nat.card_le_card_of_injective f inf
  rw [Nat.card_prod] at le
  have hBool : Nat.card Bool=2 := by simp
  rw [hBool] at le
  exact ⟨Finite.of_injective (fun r=>f (false,r)) (fun _ _ h=>congrArg Prod.snd (inf h)),
    by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using le⟩

theorem forced_symbols_finite_optimum {m n : ℕ} (T : Set (Rank (n : Ordinal.{u})))
    (e : T ≃o Rank (m : Ordinal.{u})) (F : Finset (PrintedPairSymbols (n : Ordinal.{u})))
    (cover : PrintedForcedAlphabet T⊆↑F) : 2*m+(2*m-n-1)≤F.card := by
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective
    (printedFiniteRankOrderIso n).symm (printedFiniteRankOrderIso n).symm.injective
  exact (printedFinite_forcedAlphabet_count_lower m n T ⟨e⟩).trans
    (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard cover F.finite_toSet)

theorem forced_symbols_infinite_no_finite {d b : Ordinal.{u}} (hb : ω≤b)
    (T : Set (Rank d)) (e : T ≃o Rank b) (F : Finset (PrintedPairSymbols d)) :
    ¬PrintedForcedAlphabet T⊆↑F := by
  intro cover
  let f (n : ℕ) : Rank b := ⟨n,(Ordinal.natCast_lt_omega0 n).trans_le hb⟩
  let _ : Infinite (Rank b) :=
    Infinite.of_injective f (fun _ _ h=>Nat.cast_inj.mp (congrArg Subtype.val h))
  exact Finite.false (forced_symbols_two_per_rank T e F cover).1

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.cnf_formula_of_forced_colors
#print axioms InvariantsUniversality.Chapter18.forced_symbols_finite_optimum
#print axioms InvariantsUniversality.Chapter18.forced_symbols_infinite_no_finite
