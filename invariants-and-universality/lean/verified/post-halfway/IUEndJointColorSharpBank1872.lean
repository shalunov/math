import IUEndJointColorCopyBounds1872
import IUEndJointColorPaletteArithmetic1872

universe u v w z f s
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2800000

/-- The one sharp family works for any palette assigned to shifted
symbols and for every Borel copy in any of its joint classes. -/
def JointColorWorstBank {d : Ordinal.{u}} {X : Type f} [MeasurableSpace X]
    (F : Setoid X) {J : Type v} (K : J→Setoid X) (U : Set J) : Prop :=
  ∀ {b : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem b)
    (_cb : Countable (Rank b)) (_hb : 0<b) (C : Type s) [MeasurableSpace C]
    (_default : C) (q : PrintedPairSymbols d→C),
    ∃ c : JointColorPair F.r→C,JointColorValid F.r c ∧
      ∀ g : JointColorCopy M F K U,
        ∃ V : Set (Rank d),Nonempty (V ≃o Rank b) ∧ q '' PrintedForcedAlphabet V⊆g.colors c

theorem jointColor_one_sharp_bank {a : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (ca : Countable (Rank a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (F : Setoid X) (back : Chapter1.Reduces F.r (FS N.L a).rel)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) (U : Set J) :
    ∃ K : J→Setoid X,(∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}) ∧
      (∀ i x y,F.r x y→(K i).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) ∧
      JointColorWorstBank.{u,v,f,s} (d:=ResidualCut a N.L S T Q U) F K U := by
  obtain ⟨p,mp,rel⟩ := back.trans (fs_to_actual_prefix ha N)
  have hz := cutAdmissible_zero (a:=a) N.L S T Q hQ
  obtain ⟨j,hj,hmin⟩ := Chapter1.minResidual_attained ⟨_,hz⟩ a U
  let K (i : J) := jointColorActualKernel N ca p (j i)
  let u₀ := Chapter1.cut j U
  have hu : u₀≤a := Chapter1.cut_le_height hj.1 U
  obtain ⟨mK,hK,rules,pref⟩ := jointColorActualKernel_rules N ca F.r p mp rel S T Q j hj
  have H : JointColorWorstBank.{u,v,f,s} (d:=a-u₀) F K U := by
    intro b M cb hb C _ fallback q
    refine ⟨jointShiftedColor N hu p rel fallback q,
      jointShiftedColor_valid N ca hu p mp rel fallback q,fun g=>?_⟩
    have same (x y : ActualDiagram M) : ActualPrefix N u₀ (p (g.map x)) (p (g.map y)) :=
      (pref U _ _).mp (fun i hi=>(K i).trans ((K i).symm (g.joint i hi x)) (g.joint i hi y))
    exact jointShiftedColor_forces N ca hu M cb hb p mp rel fallback q g.map g.borel g.rel same
  have hm : a-u₀=ResidualCut a N.L S T Q U := hmin
  exact ⟨K,mK,hK,rules,hm ▸ H⟩

def initialPrintedSymbol {d : Ordinal.{u}} (hd : 0<d) : PrintedPairSymbols d :=
  ⟨(⟨0,hd⟩,.good),Or.inl (by nofun)⟩

/-- A single finite Borel coloring on the actual minimizer witnesses
sharpness against every joint class and every copy, at the printed
CNF number. -/
theorem JointColorWorstBank.finite_palette
    {d b : Ordinal.{u}} {X : Type f} [MeasurableSpace X] {J : Type v}
    {F : Setoid X} {K : J→Setoid X} {U : Set J}
    (B : JointColorWorstBank.{u,v,f,u+1} (d:=d) F K U)
    (A : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b)
    (cb : Countable (Rank b)) (hb : 0<b) (hbd : b≤d) :
    ∃ c : JointColorPair F.r→CNFPalette A,JointColorValid F.r c ∧
      ∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→printedDegreeFormula A b≤k := by
  obtain ⟨c,mc,hc⟩ := B M cb hb (CNFPalette A)
    (cnfWorst A (initialPrintedSymbol (hb.trans_le hbd))) (cnfWorst A)
  refine ⟨c,mc,?_⟩
  rintro g k ⟨t,ht,inc⟩
  obtain ⟨V,⟨e⟩,hV⟩ := hc g
  exact (cnf_formula_of_forced_colors A hb hbd V e t (hV.trans inc)).trans ht

theorem JointColorWorstBank.standard_symbols
    {d b : Ordinal.{u}} {X : Type f} [MeasurableSpace X] {J : Type v}
    {F : Setoid X} {K : J→Setoid X} {U : Set J}
    (B : JointColorWorstBank.{u,v,f,u+1} (d:=d) F K U)
    (M : InstantiatedPrintedIntervalTheorem b) (cb : Countable (Rank b))
    (_cd : Countable (Rank d)) (hb : 0<b) (hbd : b≤d) :
    ∃ c : JointColorPair F.r→PrintedPairSymbols d,JointColorValid F.r c ∧
      (∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→2*Nat.card (Rank b)≤k) ∧
      ((ω : Ordinal.{u})≤b→∀ g : JointColorCopy M F K U,¬(g.colors c).Finite) := by
  obtain ⟨c,mc,hc⟩ := B M cb hb (PrintedPairSymbols d) (initialPrintedSymbol (hb.trans_le hbd)) id
  refine ⟨c,mc,?_,?_⟩
  · rintro g k ⟨t,ht,inc⟩
    obtain ⟨V,⟨e⟩,hV⟩ := hc g
    have h : PrintedForcedAlphabet V⊆g.colors c := by simpa only [image_id] using hV
    exact (forced_symbols_two_per_rank V e t (h.trans inc)).2.trans ht
  · intro hb' g hf
    obtain ⟨V,⟨e⟩,hV⟩ := hc g
    have h : PrintedForcedAlphabet V⊆g.colors c := by simpa only [image_id] using hV
    apply forced_symbols_infinite_no_finite hb' V e hf.toFinset
    exact fun p hp=>hf.mem_toFinset.mpr (h hp)

theorem JointColorWorstBank.standard_finite_host {m n : ℕ}
    {X : Type f} [MeasurableSpace X] {J : Type v}
    {F : Setoid X} {K : J→Setoid X} {U : Set J}
    (B : JointColorWorstBank.{u,v,f,u+1} (d:=(n:Ordinal.{u})) F K U)
    (M : InstantiatedPrintedIntervalTheorem (m:Ordinal.{u})) (hm : 0<m) (hmn : m≤n) :
    ∃ c : JointColorPair F.r→PrintedPairSymbols (n:Ordinal.{u}),JointColorValid F.r c ∧
      ∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→2*m+(2*m-n-1)≤k := by
  have cb : Countable (Rank (m:Ordinal.{u})) := (printedFiniteRankOrderIso m).symm.injective.countable
  have hb : (0:Ordinal.{u})<(m:Ordinal.{u}) := by exact_mod_cast hm
  have hd : (0:Ordinal.{u})<(n:Ordinal.{u}) := by exact_mod_cast (hm.trans_le hmn)
  obtain ⟨c,mc,hc⟩ := B M cb hb (PrintedPairSymbols (n:Ordinal.{u})) (initialPrintedSymbol hd) id
  refine ⟨c,mc,?_⟩
  rintro g k ⟨t,ht,inc⟩
  obtain ⟨V,⟨e⟩,hV⟩ := hc g
  have h : PrintedForcedAlphabet V⊆g.colors c := by simpa only [image_id] using hV
  exact (forced_symbols_finite_optimum V e t (h.trans inc)).trans ht

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.jointColor_one_sharp_bank
#print axioms InvariantsUniversality.Chapter18.JointColorWorstBank.finite_palette
#print axioms InvariantsUniversality.Chapter18.JointColorWorstBank.standard_symbols
#print axioms InvariantsUniversality.Chapter18.JointColorWorstBank.standard_finite_host
