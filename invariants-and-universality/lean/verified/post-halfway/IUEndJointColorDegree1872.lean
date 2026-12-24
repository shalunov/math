import IUEndJointColorSharpBank1872
import IUEndJointColorNativeRefinement1872

universe u v w z f s x p m t q k k₀
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace Topology
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal
noncomputable section

set_option maxHeartbeats 3200000

/-- All colors are read on further reductions into this same selected
J_d-copy. This is an explicit physical factorization, so fixed answers
on the original copy cannot be lost in the coloring step. -/
structure JointColorRefinements {d b : Ordinal.{u}} (A : DegreeCNF d)
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem d)
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J} (P : JointColorCopy N F K U) : Prop where
  finite : ∀ (C : Type s) [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (c : JointColorPair F.r→C),JointColorValid F.r c →
      ∃ (g : ActualDiagram M→ActualDiagram N) (mg : Measurable g)
        (h : ∀ x y,ActualPrefix M b x y↔ActualPrefix N d (g x) (g y)),
        PrintedAtMost (printedDegreeFormula A b) ((P.comp g mg h).colors c)
  standard : ∀ (L : Type w) [Countable L] (C : L→Type s)
    [∀ i,MeasurableSpace (C i)] [∀ i,StandardBorelSpace (C i)]
    (c : ∀ i,JointColorPair F.r→C i),(∀ i,JointColorValid F.r (c i)) →
      ∃ (g : ActualDiagram M→ActualDiagram N) (mg : Measurable g)
        (h : ∀ x y,ActualPrefix M b x y↔ActualPrefix N d (g x) (g y)),
        let Z := (P.comp g mg h).colors (fun p i=>c i p)
        Z.Countable ∧
          (∀ m n : ℕ,b=(m:Ordinal.{u})→d=(n:Ordinal.{u})→
            PrintedAtMost (2*m+(2*m-n-1)) Z) ∧
          (∀ m : ℕ,b=(m:Ordinal.{u})→ω≤d→PrintedAtMost (2*m) Z)

theorem jointColorRefinements_on_any_copy {d b : Ordinal.{u}} (A : DegreeCNF d)
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem d)
    (cb : Countable (Rank b)) (cd : Countable (Rank d)) (hb : 0<b) (hbd : b≤d)
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J} (P : JointColorCopy N F K U) :
    JointColorRefinements.{u,v,w,f,s} A M N P := by
  refine ⟨?_,?_⟩
  · intro C _ _ _ c hc
    exact jointColor_copy_finite_palette A M N cb cd hb hbd P c hc
  · intro L _ C _ _ c hc
    by_cases hd : d<ω
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
      obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (hbd.trans_lt hd)
      have hm : 0<m := by exact_mod_cast hb
      have hmn : m≤n := Nat.cast_le.mp hbd
      obtain ⟨g,mg,rel,ht⟩ := jointColor_copy_standard_finite hm hmn M N P c hc
      have ct : ((P.comp g mg rel).colors (fun p i=>c i p)).Countable := by
        obtain ⟨t,_,inc⟩ := ht
        exact t.finite_toSet.countable.mono inc
      refine ⟨g,mg,rel,ct,?_,fun _ _ h=>False.elim (hd.not_ge h)⟩
      intro i j ei ej
      obtain rfl := Nat.cast_inj.mp ei
      obtain rfl := Nat.cast_inj.mp ej
      exact ht
    · by_cases hsmall : b<ω
      · obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp hsmall
        have hm : 0<m := by exact_mod_cast hb
        obtain ⟨g,mg,rel,ht⟩ := jointColor_copy_standard_infinite_finite hm
          (le_of_not_gt hd) M N cd P c hc
        have ct : ((P.comp g mg rel).colors (fun p i=>c i p)).Countable := by
          obtain ⟨t,_,inc⟩ := ht
          exact t.finite_toSet.countable.mono inc
        refine ⟨g,mg,rel,ct,?_,?_⟩
        · intro i j ei ej
          exact (hd (ej ▸ Ordinal.natCast_lt_omega0 j)).elim
        · intro i e _
          obtain rfl := Nat.cast_inj.mp e
          exact ht
      · obtain ⟨g,mg,rel,ct⟩ := jointColor_copy_standard_countable M N cb cd hb hbd P c hc
        exact ⟨g,mg,rel,ct,
          fun i _ e _=>(hsmall (e ▸ Ordinal.natCast_lt_omega0 i)).elim,
          fun i e _=>(hsmall (e ▸ Ordinal.natCast_lt_omega0 i)).elim⟩

/-- Both the finite worst palette and all standard-Borel sharp tests
are attached to the one genuine admissible minimizing prefix bank. -/
structure JointColorSharpness {d b : Ordinal.{u}}
    (A : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b)
    {X : Type f} [MeasurableSpace X] (F : Setoid X)
    {J : Type v} (K : J→Setoid X) (U : Set J) : Prop where
  finite :
    ∃ c : JointColorPair F.r→CNFPalette A,JointColorValid F.r c ∧
      ∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→printedDegreeFormula A b≤k
  standard :
    ∃ c : JointColorPair F.r→PrintedPairSymbols d,JointColorValid F.r c ∧
      (∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→2*Nat.card (Rank b)≤k) ∧
      ((ω : Ordinal.{u})≤b→∀ g : JointColorCopy M F K U,¬(g.colors c).Finite)
  standard_finite :
    ∀ m n : ℕ,b=(m:Ordinal.{u})→d=(n:Ordinal.{u})→
    ∃ c : JointColorPair F.r→PrintedPairSymbols d,JointColorValid F.r c ∧
      ∀ g : JointColorCopy M F K U,∀ k,PrintedAtMost k (g.colors c)→2*m+(2*m-n-1)≤k

theorem JointColorWorstBank.sharpness {d b : Ordinal.{u}}
    (A : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b)
    (cb : Countable (Rank b)) (cd : Countable (Rank d)) (hb : 0<b) (hbd : b≤d)
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J}
    (B : JointColorWorstBank.{u,v,f,u+1} (d:=d) F K U) :
    JointColorSharpness A M F K U := by
  refine ⟨B.finite_palette A M cb hb hbd,B.standard_symbols M cb cd hb hbd,?_⟩
  intro m n eb ed
  subst b
  subst d
  have hm : 0<m := by exact_mod_cast hb
  have hmn : m≤n := Nat.cast_le.mp hbd
  exact B.standard_finite_host M hm hmn

/-- 18.7.2, exact color and sharpness arms. The residual presentation, if
supplied, is required to be the actual ordinal minimum, not a bound. -/
theorem printed_joint_color_degree_18_7_2
    {a d b : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a)
    (A₀ : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (hE : Chapter1.Reduces (FS A₀.L a).rel F.r ∧ Chapter1.Reduces F.r (FS A₀.L a).rel)
    {J : Type v} [Countable J] {I : Type z} {Y : I→Type*}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hr : ∀ i y,Q i y y) (U : Set J)
    (hd : d=ResidualCut a A₀.L S T Q U)
    (cd : Countable (Iio d)) (cb : Countable (Iio b)) (hb : 0<b) (hbd : b≤d)
    (A : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem d) :
    (∀ K : J→Setoid X,(∀ i,AnalyticBorelGraph (K i).r)→(∀ i x y,F.r x y→(K i).r x y)→
      Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) →
      ∃ P : JointColorCopy N F K U,JointColorRefinements.{u,v,w,f,s} A M N P) ∧
    (∃ K : J→Setoid X,(∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}) ∧
      (∀ i x y,F.r x y→(K i).r x y) ∧ Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) ∧
      JointColorSharpness A M F K U) := by
  constructor
  · intro K hKa coarser rule
    obtain ⟨P⟩ := jointColor_copy_at_residual ca ha A₀ F hE.1 S T Q U d hd cd (hb.trans_le hbd)
      N K hKa coarser rule
    exact ⟨P,jointColorRefinements_on_any_copy A M N cb cd hb hbd P⟩
  · obtain ⟨K,mK,hK,rules,B⟩ := jointColor_one_sharp_bank A₀ ca ha F hE.2 S T Q hr U
    rw [←hd] at B
    exact ⟨K,mK,hK,rules,B.sharpness A M cb cd hb hbd⟩

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.printed_joint_color_degree_18_7_2
