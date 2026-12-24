import IUHeadlineFiberCanonizationClosedStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

/-- Equality of a successor's parent component and its neighbor set on
the common part of the predecessor roster. Raw duplicate neighbors
are interpreted by semantic membership, as in the diagram itself. -/
def PrintedRawSuccessorTrace {a : Ordinal.{u}} (D : DiagramSpec a) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D) (i j : ℕ) : Prop :=
  parentEq (fun t => vertexEq D x y t.1) p i j ∧
    ∀ l k : ℕ, vertexEq D x y s l k →
      ((∃ n, (Eq.mp (congrArg Shape.Entry h) (x r i)) n=true ∧ vertexEq D x x s n l) ↔
        (∃ n, (Eq.mp (congrArg Shape.Entry h) (y r j)) n=true ∧ vertexEq D y y s n k))

/-- Rho on the shared chart letters reads exactly the textbook trace
of actual values, without assuming the two predecessor rosters equal.
The parent is at a strictly earlier level by spacing, not a missing
constraint that can be discarded with the private neighbor columns. -/
theorem printedSharedLetter_actual_iff_rawTrace
    {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (hP : Prefix D s.1 x y) (hEarlier : ∀ q : ParentSpec r,p=some q→q.rank.1.1<s.1)
    (i j : ℕ) :
    PrintedSharedLetterTestEq D r s hs hlt p h x y (.actual r i) (.actual r j) ↔
      PrintedRawSuccessorTrace D r s hs hlt p h x y i j := by
  let lx : ℕ→Bool := Eq.mp (congrArg Shape.Entry h) (x r i)
  let ly : ℕ→Bool := Eq.mp (congrArg Shape.Entry h) (y r j)
  let px := printedSuccessorParentName D r s hs p i
  let py := printedSuccessorParentName D r s hs p j
  have hPar : (∀ n m : PrintedAlphabetName D s, AlphabetNameEq D x y n m →
      (alphabetParentIndicator D x px n ↔ alphabetParentIndicator D y py m)) ↔
      parentEq (fun t => vertexEq D x y t.1) p i j := by
    cases p with
    | none => simp [printedSuccessorParentName,alphabetParentIndicator,parentEq,px,py]
    | some q =>
      have hq := hEarlier q rfl
      let qx : PrintedAlphabetName D q.rank.1 := .actual q.rank.1 (q.parent i)
      let qy : PrintedAlphabetName D q.rank.1 := .actual q.rank.1 (q.parent j)
      let pX := printedNameLift D q.rank.1 qx s hq.le
      let pY := printedNameLift D q.rank.1 qy s hq.le
      have test (n m : PrintedAlphabetName D s) :
          (alphabetParentIndicator D x px n ↔ alphabetParentIndicator D y py m) ↔
          (AlphabetNameEq D x x n pX ↔ AlphabetNameEq D y y m pY) := by
        simp [px,py,printedSuccessorParentName,alphabetParentIndicator,pX,pY,qx,qy]
      have hLift : AlphabetNameEq D x y pX pY ↔ parentEq (fun t => vertexEq D x y t.1) (.some q) i j :=
        (printedNameLift_preserves_reflects D x y q.rank.1 s hq.le _ _).trans
          (alphabetNameEq_actual D x y q.rank.1 _ _)
      constructor
      · intro hh
        obtain ⟨z,hz⟩ := printedNameCounterpart_below_prefix D hP hq qx
        let Z := printedNameLift D q.rank.1 z s hq.le
        have hZ : AlphabetNameEq D x y pX Z :=
          (printedNameLift_preserves_reflects D x y q.rank.1 s hq.le _ _).mpr hz
        have he := (test pX Z).mp (hh pX Z hZ)
        exact hLift.mp (alphabetNameEq_trans D L hc hZ (he.mp (alphabetNameEq_refl D L hc x pX)))
      · intro hh n m hnm
        have hp := hLift.mpr hh
        apply (test n m).mpr
        constructor
        · intro hn
          exact alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc hnm)
            (alphabetNameEq_trans D L hc hn hp)
        · intro hm
          exact alphabetNameEq_trans D L hc hnm (alphabetNameEq_trans D L hc hm
            (alphabetNameEq_symm D L hc hp))
  have hNear : (∀ n m : PrintedAlphabetName D s, AlphabetNameEq D x y n m →
      (printedNeighborMembership D x s lx n ↔ printedNeighborMembership D y s ly m)) ↔
      ∀ l k : ℕ, vertexEq D x y s l k →
        ((∃ n, lx n=true ∧ vertexEq D x x s n l) ↔ (∃ n, ly n=true ∧ vertexEq D y y s n k)) := by
    constructor
    · intro hh l k he
      exact hh (.actual s l) (.actual s k) ((alphabetNameEq_actual D x y s l k).mpr he)
    · intro hh n m he
      cases n with
      | actual _ l =>
        cases m with
        | actual _ k => exact hh l k ((alphabetNameEq_actual D x y s l k).mp he)
        | dummy _ => exact (show False from he.2.2).elim
        | marker _ _ => have hn := he.1; simp [PrintedAlphabetName.code] at hn
      | dummy _ =>
        cases m with
        | actual _ _ => exact (show False from he.2.2).elim
        | dummy _ => rfl
        | marker _ _ => rfl
      | marker _ _ =>
        cases m with
        | actual _ _ => have hn := he.1; simp [PrintedAlphabetName.code] at hn
        | dummy _ => rfl
        | marker _ _ => rfl
  constructor
  · intro hTrace
    have H (n m : PrintedAlphabetName D s) (he : AlphabetNameEq D x y n m) :=
      (printedSuccessorRho_decode D x y s lx ly px py n m).mp (hTrace.2 n m he)
    exact ⟨hPar.mp (fun n m he => (H n m he).2), hNear.mp (fun n m he => (H n m he).1)⟩
  · rintro ⟨hp,hn⟩
    refine ⟨rfl,fun n m he=>?_⟩
    exact (printedSuccessorRho_decode D x y s lx ly px py n m).mpr
      ⟨hNear.mpr hn n m he,hPar.mpr hp n m he⟩

/-- On the smaller side, old marker and dummy letters already match.
Consequently the only obstruction is an unmatched actual trace. -/
theorem printedNextSharedAlphabet_iff_all_actual_traces
    {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (hP : Prefix D s.1 x y) (hEarlier : ∀ q : ParentSpec r,p=some q→q.rank.1.1<s.1)
    (hAll : ∀ e : PrintedAlphabetName D s, e∈PrintedSharedNamesLeft D x y s) :
    (∀ e : PrintedAlphabetName D r,e∈PrintedNextSharedNamesLeft D r s hs hlt p h x y) ↔
      ∀ i,∃ j,PrintedRawSuccessorTrace D r s hs hlt p h x y i j := by
  constructor
  · intro H i
    obtain ⟨q,hq⟩ := H (.actual r i)
    cases q with
    | actual _ j =>
      exact ⟨j,(printedSharedLetter_actual_iff_rawTrace D L hc r s hs hlt p h x y hP hEarlier i j).mp hq⟩
    | dummy _ => have he := hq.1; simp [PrintedAlphabetName.successorTag] at he
    | marker _ _ => have he := hq.1; simp [PrintedAlphabetName.successorTag] at he
  · intro H e
    cases e with
    | actual _ i =>
      obtain ⟨j,hj⟩ := H i
      exact ⟨.actual r j,(printedSharedLetter_actual_iff_rawTrace D L hc r s hs hlt p h x y hP hEarlier i j).mpr hj⟩
    | dummy _ => exact ⟨.dummy r,⟨rfl,fun _ _ _=>rfl⟩⟩
    | @marker _ t ht e =>
      have he := printedMarkerFromSuccessor_predecessor D r s hs hlt p h ht
      subst t
      exact printedImmediateMarker_in_next_shared D L hc r s hs hlt p h x y e (hAll e)

/-- On the comparable smaller side, this is exactly the printed
G/B test, at each genuine matching parent pair. No auxiliary
s_d letters are needed to identify this one-sided flag. -/
theorem printedPhysicalClassKind_leftOnly_iff_unmatched_rawTrace
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hP : Prefix (printedDiagramSpec S) s.1 x y) (hEarlier : ∀ q : ParentSpec r,p=some q→q.rank.1.1<s.1)
    (hAll : ∀ e : PrintedAlphabetName (printedDiagramSpec S) s,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) .leftOnly ↔
      ∃ i,¬∃ j,PrintedRawSuccessorTrace (printedDiagramSpec S) r s hs hlt p h x y i j := by
  have hh := printedSharedClass_singleton_oneSided_at_parent_iff S hc E r s hs hlt p h x y p₀ q₀ hPar hAll
  dsimp only at hh
  rw [printedPhysicalClassKind_leftOnly_iff,hh]
  simpa only [not_forall] using not_congr
    (printedNextSharedAlphabet_iff_all_actual_traces (printedDiagramSpec S) L hc r s hs hlt p h
      x y hP hEarlier hAll)

/-- A single unmatched upper letter generates a genuinely private
finite-word class at every prescribed left parent, even when neither
predecessor roster is contained in the other. -/
theorem printedPhysicalClassKind_leftOnly_of_unmatched_letter
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (e : PrintedAlphabetName (printedDiagramSpec S) r)
    (he : e∉PrintedNextSharedNamesLeft (printedDiagramSpec S) r s hs hlt p h x y) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) .leftOnly := by
  let D := printedDiagramSpec S
  let k := printedFirstNameIndex D L hc E x e
  have hF := printedFirstNameIndex_represents D L hc E x e
  have hLeg : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (0,[k],[]) := by
    simp [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames,k,hF.1]
  obtain ⟨i,hi,hA⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x p₀ _ hLeg
  apply (printedPhysicalClassKind_leftOnly_iff S hc E r s hs hlt p h x y p₀ q₀).mpr
  refine ⟨i,hi,?_⟩
  rintro ⟨j,hj,hKey⟩
  have H := (printedSharedClass_left_eq_right_iff S hc E r s hs hlt p h x y i j).mp hKey
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x p₀ i hi,hA] at H
  obtain ⟨q,_,eq⟩ := printedForall₂_exists_left H.2.2.2.1 (E.read r k)
    (List.mem_cons_self ..)
  exact he (printedNextSharedNamesLeft_semantic D L hc r s hs hlt p h x y
    (alphabetNameEq_symm D L hc hF.2) ⟨q,eq⟩)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedLetter_actual_iff_rawTrace
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassKind_leftOnly_iff_unmatched_rawTrace
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassKind_leftOnly_of_unmatched_letter
