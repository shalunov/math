import IUHeadlineFiberCanonizationClosedStock

universe u v w

namespace InvariantsUniversality.Chapter4.Interval
open Set Filter Topology MeasureTheory Function
open scoped Classical
noncomputable section

/-- A Baire pair property invariant under changing either representative is
decided generically in each exact physically owned pair chart. -/
theorem PairWindowSpec.exactChart_invariantDichotomy
    {a : Ordinal.{u}} {L : LadderSystem.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a)
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hInv : ∀ x x' y y', Prefix (printedDiagramSpec S) a x x' →
      Prefix (printedDiagramSpec S) a y y' → (E x y ↔ E x' y'))
    (hB : BaireMeasurableSet {d | E (P.exactChartDiagram S k false d)
      (P.exactChartDiagram S k true d)}) :
    {d | E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)} ∈ residual _ ∨
      {d | ¬E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)} ∈ residual _ := by
  let _ := P.ownedPairChart_polish S k
  let A := {d | E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}
  let q := P.exactChartRead S k
  let M := P.ownedMotion S gap k
  have hq := P.exactChartRead_openQuotientMap S k
  have hb : BaireMeasurableSet (q ⁻¹' A) := hB.preimage hq.continuous hq.isOpenMap
  have hD := residualDichotomy_of_transitive _ hb (range M.act)
    (by
      rintro _ ⟨f,rfl⟩ d
      change E (P.exactChartDiagram S k false (P.exactChartRead S k (M.act f d)))
        (P.exactChartDiagram S k true (P.exactChartRead S k (M.act f d))) ↔
        E (P.exactChartDiagram S k false (P.exactChartRead S k d))
          (P.exactChartDiagram S k true (P.exactChartRead S k d))
      simp only [P.exactChart_readDiagram]
      change E (P.chartDiagram S k false ((P.ownedMotion S gap k).act f d))
        (P.chartDiagram S k true ((P.ownedMotion S gap k).act f d)) ↔
        E (P.chartDiagram S k false d) (P.chartDiagram S k true d)
      rw [P.chartDiagram_move S gap k false f d,P.chartDiagram_move S gap k true f d]
      exact (hInv _ _ _ _ ((P.rootReindex S k false f).prefixRelated _ a)
        ((P.rootReindex S k true f).prefixRelated _ a)).symm)
    (by
      intro U W hU hW nU nW
      obtain ⟨f,d,hd,he⟩ := M.topologicallyTransitive U W hU hW nU nW
      exact ⟨M.act f,mem_range_self f,d,hd,he⟩)
  rcases hD with h | h
  · exact Or.inl (residual_of_preimage_of_openQuotientMap hq hB h)
  · exact Or.inr (residual_of_preimage_of_openQuotientMap hq hB.compl h)

/-- A jointly Borel coloring of the two raw representatives that is
invariant in each coordinate has one true value on a residual exact chart.
There is no finite/countable restriction on its standard Borel codomain. -/
theorem PairWindowSpec.exactChart_residual_color
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (P : PairWindowSpec) (k : Rank a)
    {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y]
    (c : Diagram (printedDiagramSpec M.schedule) × Diagram (printedDiagramSpec M.schedule) → Y)
    (mc : Measurable c)
    (hInv : ∀ x x' y y', Prefix (printedDiagramSpec M.schedule) a x x' →
      Prefix (printedDiagramSpec M.schedule) a y y' → c (x,y)=c (x',y')) :
    ∃ y : Y, {d | c (P.exactChartDiagram M.schedule k false d,
      P.exactChartDiagram M.schedule k true d) = y} ∈ residual _ := by
  let _ : Countable (Rank a) := hc
  let _ := P.exactPairChart_polish M.schedule k
  let _ := FiberTests.actualDiagramBorel hc M
  let _ : MeasurableSpace (P.ExactPairChart M.schedule k) := borel _
  let _ : BorelSpace (P.ExactPairChart M.schedule k) := ⟨rfl⟩
  let := upgradeStandardBorel Y
  let K := P.ExactPairChart M.schedule k
  let F : K → Y := fun d => c (P.exactChartDiagram M.schedule k false d,
    P.exactChartDiagram M.schedule k true d)
  have mF : Measurable F := mc.comp
    ((P.exactChartDiagram_continuous M.schedule k false).measurable.prodMk
      (P.exactChartDiagram_continuous M.schedule k true).measurable)
  obtain ⟨code,mCode,hCode⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have bit (n : ℕ) : ∃ b : Bool, {d : K | code (F d) n = b}∈residual K := by
    let E (x y : Diagram (printedDiagramSpec M.schedule)) := code (c (x,y)) n = true
    have mb : Measurable (fun d : K => code (F d) n) :=
      (measurable_pi_apply n).comp (mCode.comp mF)
    have hB : BaireMeasurableSet {d : K | code (F d) n=true} :=
      (mb (measurableSet_singleton true)).baireMeasurableSet
    rcases P.exactChart_invariantDichotomy M.schedule
      (printedWidthTwo_of_ladder_spacing M.spacing) k E
      (fun x x' y y' hx hy => by dsimp [E]; rw [hInv x x' y y' hx hy]) hB with h | h
    · exact ⟨true,h⟩
    · refine ⟨false,?_⟩
      simpa only [E,F,Bool.not_eq_true] using h
  choose b hb using bit
  have hg : {d : K | code (F d)=b} ∈ residual K := by
    have h := eventually_countable_forall.mpr hb
    exact h.mono fun _ hd => funext hd
  let base : K := fun j => j.1.active (fun _ => false,fun _ => 0,false)
  let _ : Nonempty K := ⟨base⟩
  obtain ⟨d,hd⟩ := (dense_of_mem_residual hg).nonempty
  refine ⟨F d,Filter.mem_of_superset hg ?_⟩
  exact fun e he => hCode (he.trans hd.symm)

/-- Exact countable simultaneous bank of literal dense-open tests for
the original chart topology, before choosing the common corpus. -/
theorem printedOrdinalPairTests_for_invariant_colors
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    {I : Type v} {Y : I→Type w} [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
    (c : ∀ i, Diagram (printedDiagramSpec M.schedule) ×
      Diagram (printedDiagramSpec M.schedule) → Y i)
    (mc : ∀ i,Measurable (c i))
    (hInv : ∀ i x x' y y', Prefix (printedDiagramSpec M.schedule) a x x' →
      Prefix (printedDiagramSpec M.schedule) a y y' → c i (x,y)=c i (x',y')) :
    ∃ (q : ∀ i,Rank a→PairWindowSpec→Y i) (T : PrintedOrdinalPairTests M.schedule I),
      (∀ i k P, {d | c i (P.exactChartDiagram M.schedule k false d,
        P.exactChartDiagram M.schedule k true d) = q i k P} ∈ residual _) ∧
      ∀ i k P d, (∀ n,d∈T.test i k P n) →
        c i (P.exactChartDiagram M.schedule k false d,P.exactChartDiagram M.schedule k true d) = q i k P := by
  choose q h using fun (i : I) (k : Rank a) (P : PairWindowSpec) =>
    P.exactChart_residual_color M hc k (c i) (mc i) (hInv i)
  let _ : Countable (Rank a) := hc
  have h' (i : I) (k : Rank a) (P : PairWindowSpec) :=
    let _ := P.exactPairChart_polish M.schedule k
    denseOpenTestsBelowResidual (h i k P)
  choose F hOpen hDense hRead using h'
  exact ⟨q,⟨F,hOpen,hDense⟩,h,hRead⟩

/-- Reversing an exact chart changes a generic color only by reversing
the original arguments; for a symmetric invariant coloring it is unchanged. -/
theorem PairWindowSpec.exactChart_residual_color_reverse
    {a : Ordinal.{u}} {L : LadderSystem.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    {Y : Type w}
    (c : Diagram (printedDiagramSpec S) × Diagram (printedDiagramSpec S) → Y)
    (hInv : ∀ x x' y y', Prefix (printedDiagramSpec S) a x x' →
      Prefix (printedDiagramSpec S) a y y' → c (x,y)=c (x',y'))
    (hSymm : ∀ x y,c (x,y)=c (y,x)) {j : Y}
    (h : {d | c (P.exactChartDiagram S k false d,P.exactChartDiagram S k true d)=j} ∈ residual _) :
    {d | c (P.reverseSides.exactChartDiagram S k false d,
      P.reverseSides.exactChartDiagram S k true d)=j} ∈ residual _ := by
  let W := P.reverseSidesChart S gap k
  have hPull := (tendsto_residual_of_isOpenMap W.symm.continuous W.symm.isOpenMap).eventually h
  apply hPull.mono
  intro d hd
  have l := P.reverseSidesChart_read S gap k (W.symm d) false
  have r := P.reverseSidesChart_read S gap k (W.symm d) true
  change P.reverseSides.exactChartDiagram S k false (W (W.symm d)) =
    (P.reverseSidesReindex S k true).map (P.exactChartDiagram S k true (W.symm d)) at l
  change P.reverseSides.exactChartDiagram S k true (W (W.symm d)) =
    (P.reverseSidesReindex S k false).map (P.exactChartDiagram S k false (W.symm d)) at r
  rw [W.apply_symm_apply] at l r
  change c (P.exactChartDiagram S k false (W.symm d),P.exactChartDiagram S k true (W.symm d))=j at hd
  change c (P.reverseSides.exactChartDiagram S k false d,P.reverseSides.exactChartDiagram S k true d)=j
  rw [l,r,←hInv _ _ _ _
    ((P.reverseSidesReindex S k true).prefixRelated _ a)
    ((P.reverseSidesReindex S k false).prefixRelated _ a),hSymm]
  exact hd

/-- Generic colors of a pair chart and its reverse are equal. -/
theorem PairWindowSpec.exactChart_residual_color_reverse_eq
    {a : Ordinal.{u}} {L : LadderSystem.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    {Y : Type w}
    (c : Diagram (printedDiagramSpec S) × Diagram (printedDiagramSpec S) → Y)
    (hInv : ∀ x x' y y', Prefix (printedDiagramSpec S) a x x' →
      Prefix (printedDiagramSpec S) a y y' → c (x,y)=c (x',y'))
    (hSymm : ∀ x y,c (x,y)=c (y,x)) {j j' : Y}
    (h : {d | c (P.exactChartDiagram S k false d,P.exactChartDiagram S k true d)=j} ∈ residual _)
    (h' : {d | c (P.reverseSides.exactChartDiagram S k false d,
      P.reverseSides.exactChartDiagram S k true d)=j'} ∈ residual _) :
    j=j' := by
  let _ := P.reverseSides.exactPairChart_polish S k
  let base : P.reverseSides.ExactPairChart S k := fun j => j.1.active (fun _ => false,fun _ => 0,false)
  let _ : Nonempty (P.reverseSides.ExactPairChart S k) := ⟨base⟩
  have hRev := P.exactChart_residual_color_reverse S gap k c hInv hSymm h
  obtain ⟨_,hd⟩ := (dense_of_mem_residual (inter_mem hRev h')).nonempty
  exact hd.1.symm.trans hd.2

/-- The classes I, G and B at a fixed first difference. This does not
identify the two sides; chart reversal is handled separately above. -/
inductive PrintedPairColorType where
  | incomparable
  | good
  | bad
  deriving DecidableEq

def PrintedPairColorType.canonicalWindow (ty : PrintedPairColorType) (upper : Prop) : PairWindowSpec where
  privatePart b := match ty with
    | .incomparable => true
    | .good | .bad => b
  distinct := Or.inr (by cases ty <;> rfl)
  occurs t := t=.twoSided ∨ upper ∧ (t=.rightOnly ∨ (t=.leftOnly ∧ ty≠.good))
  twoSided := Or.inl rfl

/-- All color tests for either orientation of a canonical chart get
exactly the same value, with no noncanonical test dropped. -/
theorem printedOrdinalPairTests_for_symmetric_invariant_colors
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    {I : Type v} {Y : I→Type w} [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
    (c : ∀ i, Diagram (printedDiagramSpec M.schedule) ×
      Diagram (printedDiagramSpec M.schedule) → Y i)
    (mc : ∀ i,Measurable (c i))
    (hInv : ∀ i x x' y y', Prefix (printedDiagramSpec M.schedule) a x x' →
      Prefix (printedDiagramSpec M.schedule) a y y' → c i (x,y)=c i (x',y'))
    (hSymm : ∀ i x y,c i (x,y)=c i (y,x)) :
    ∃ (q : ∀ i,Rank a→PrintedPairColorType→Y i) (T : PrintedOrdinalPairTests M.schedule I),
      ∀ i k P d ty,
        (P=ty.canonicalWindow (k.1+1<a) ∨
          P=(ty.canonicalWindow (k.1+1<a)).reverseSides) →
        (∀ n,d∈T.test i k P n) →
        c i (P.exactChartDiagram M.schedule k false d,P.exactChartDiagram M.schedule k true d) = q i k ty := by
  obtain ⟨q,T,hQ,h⟩ := printedOrdinalPairTests_for_invariant_colors M hc c mc hInv
  let _ : Countable (Rank a) := hc
  let gap := printedWidthTwo_of_ladder_spacing M.spacing
  refine ⟨fun i k ty => q i k (ty.canonicalWindow (k.1+1<a)),T,?_⟩
  intro i k P d ty hp ht
  apply (h i k P d ht).trans
  rcases hp with e | e
  · rw [e]
  · rw [e]
    exact (((ty.canonicalWindow (k.1+1<a))).exactChart_residual_color_reverse_eq
      M.schedule gap k (c i) (hInv i) (hSymm i) (hQ i k _) (hQ i k _)).symm

/-- The printed color domain: only inequivalent pairs are colored. -/
abbrev PrintedInequivalentPair {a : Ordinal.{u}} (D : DiagramSpec a) :=
  {p : Diagram D × Diagram D // ¬ Prefix D a p.1 p.2}

theorem printedInequivalentPair_nonempty {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a)) (ha : 0<a) :
    Nonempty (PrintedInequivalentPair (printedDiagramSpec M.schedule)) := by
  by_contra h
  have he : ∀ x y, Prefix (printedDiagramSpec M.schedule) a x y := by
    intro x y
    by_contra hn
    exact h ⟨⟨(x,y),hn⟩⟩
  have hRed : Chapter1.Reduces (Prefix (printedDiagramSpec M.schedule) a) Trivial.rel :=
    ⟨fun _ => (),measurable_const,fun x y => iff_of_true (he x y) trivial⟩
  exact FiberTests.positiveFS_not_reduces_trivial M.L hc
    ((FiberTests.fs_to_actual_prefix ha M).trans hRed)

/-- The symmetric, separately invariant Borel colors need only be given
on their original trace-Borel domain, not on all diagram pairs. -/
theorem printedOrdinalPairTests_for_inequivalent_colors
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (ha : 0<a)
    {I : Type v} {Y : I→Type w} [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
    (c : ∀ i, PrintedInequivalentPair (printedDiagramSpec M.schedule) → Y i)
    (mc : ∀ i,Measurable (c i))
    (hInv : ∀ i (p q : PrintedInequivalentPair (printedDiagramSpec M.schedule)),
      Prefix (printedDiagramSpec M.schedule) a p.1.1 q.1.1 →
      Prefix (printedDiagramSpec M.schedule) a p.1.2 q.1.2 → c i p=c i q)
    (hSymm : ∀ i (p q : PrintedInequivalentPair (printedDiagramSpec M.schedule)),
      p.1.1=q.1.2 → p.1.2=q.1.1 → c i p=c i q) :
    ∃ (q : ∀ i,Rank a→PrintedPairColorType→Y i) (T : PrintedOrdinalPairTests M.schedule I),
      ∀ i k P d ty,
        (P=ty.canonicalWindow (k.1+1<a) ∨
          P=(ty.canonicalWindow (k.1+1<a)).reverseSides) →
        (∀ n,d∈T.test i k P n) →
        ∀ h : ¬Prefix (printedDiagramSpec M.schedule) a (P.exactChartDiagram M.schedule k false d)
          (P.exactChartDiagram M.schedule k true d),
        c i ⟨(P.exactChartDiagram M.schedule k false d,P.exactChartDiagram M.schedule k true d),h⟩ =
          q i k ty := by
  let D := printedDiagramSpec M.schedule
  let R := Prefix D a
  let C := PrintedInequivalentPair D
  let N : Set (Diagram D×Diagram D) := {p | ¬R p.1 p.2}
  let _ := printedInequivalentPair_nonempty M hc ha
  let t : C := Classical.choice inferInstance
  let F (i : I) (p : Diagram D×Diagram D) :=
    if hp : p∈N then c i ⟨p,hp⟩ else c i t
  have hE : Equivalence R := prefixEquivalence M.L hc D a
  have mN : MeasurableSet N := (prefixBorel M.L hc D a).compl
  have mF (i : I) : Measurable (F i) := by
    unfold F
    exact (mc i).dite (s:=N) (measurable_const : Measurable (fun _ : ↥(Nᶜ) => c i t)) mN
  have hF (i : I) (x x' y y' : Diagram D) (hx : R x x') (hy : R y y') :
      F i (x,y)=F i (x',y') := by
    have e : R x y ↔ R x' y' :=
      ⟨fun hd => hE.trans (hE.symm hx) (hE.trans hd hy),
        fun hd => hE.trans hx (hE.trans hd (hE.symm hy))⟩
    by_cases h : R x y
    · have h' := e.mp h
      simp [F,N,h,h']
    · have h' : ¬R x' y' := fun hn => h (e.mpr hn)
      simp only [F,N,mem_ofPred_eq,dite_eq_left h,dite_eq_left h']
      exact hInv i ⟨(x,y),h⟩ ⟨(x',y'),h'⟩ hx hy
  have hS (i : I) (x y : Diagram D) : F i (x,y)=F i (y,x) := by
    by_cases h : R x y
    · have h' := hE.symm h
      simp [F,N,h,h']
    · have h' : ¬R y x := fun hn => h (hE.symm hn)
      simp only [F,N,mem_ofPred_eq,dite_eq_left h,dite_eq_left h']
      exact hSymm i ⟨(x,y),h⟩ ⟨(y,x),h'⟩ rfl rfl
  obtain ⟨q,T,h⟩ := printedOrdinalPairTests_for_symmetric_invariant_colors M hc F mF hF hS
  refine ⟨q,T,fun i k P d ty he ht hN => ?_⟩
  have e := h i k P d ty he ht
  unfold F at e
  exact (dite_eq_left hN).symm.trans e

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.exactChart_invariantDichotomy
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.exactChart_residual_color
#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinalPairTests_for_invariant_colors

#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.exactChart_residual_color_reverse_eq

#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinalPairTests_for_symmetric_invariant_colors

#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinalPairTests_for_inequivalent_colors
