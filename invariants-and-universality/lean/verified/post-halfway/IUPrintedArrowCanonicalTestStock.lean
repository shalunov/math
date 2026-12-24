import IUPrintedTheorem452Stock
import IUPrintedDegreePlacementSourceStock
import IUPrintedLimitTransferSourcePathReadoutStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 4700000
variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) [Countable (Rank a)]
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

def arrowReadRaw (x : ActualDiagram M) : RawPlacementPresentation a :=
  interpretedPlacement (DegreePlacement.pathRanks D) (DegreePlacement.fromDiagram D x)

theorem arrowReadRaw_measurable : Measurable (arrowReadRaw M) :=
  (interpretedPlacement_measurable _).comp (DegreePlacement.fromDiagram_measurable D)

theorem arrowRawRoster_iff (x y : ActualDiagram M) (r : Rank a) :
    rosterEq D x y r ↔ PlacementRosterLe (arrowReadRaw M x) (arrowReadRaw M y) r ∧
      PlacementRosterLe (arrowReadRaw M y) (arrowReadRaw M x) r := by
  rw [arrowReadRaw,arrowReadRaw,DegreePlacement.fromDiagram_roster, DegreePlacement.fromDiagram_roster]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun j=>?_⟩
    obtain ⟨i,hi⟩ := k j
    exact ⟨i,printedPairVertex_symm M.schedule inferInstance r hi⟩
  · rintro ⟨h,k⟩
    refine ⟨h,fun j=>?_⟩
    obtain ⟨i,hi⟩ := k j
    exact ⟨i,printedPairVertex_symm M.schedule inferInstance r hi⟩

theorem arrowReadRaw_eq (x y : ActualDiagram M) :
    ActualPrefix M a x y ↔ PlacementEq (arrowReadRaw M x) (arrowReadRaw M y) :=
  ⟨fun h r=>(arrowRawRoster_iff M x y r).mp (h r r.2),
    fun h r _=>(arrowRawRoster_iff M x y r).mpr (h r)⟩

theorem arrowReadRaw_usesPaths (lam : Rank a) (hLim : IsSuccLimit lam.1) :
    ∃ schema : ℕ→ℕ→Option (Before lam),SourceUsesTypedPaths schema (range (arrowReadRaw M)) := by
  have hShape (s : Shape lam) (e : (printedDiagramSpec M.schedule).shape lam=s) :
      ∃ schema : ℕ→ℕ→Option (Before lam),SourceUsesTypedPaths schema (range (arrowReadRaw M)) := by
    cases s with
    | base he=>exact False.elim ((Ordinal.isSuccLimit_iff.mp hLim).1 he)
    | successor q he _=>
      exact False.elim (not_isSuccLimit_succ q.1.1 (by rwa [Order.succ_eq_add_one,he]))
    | limit _ L code =>
      have hp : lam∈DegreePlacement.pathRanks D := by
        change DegreePlacement.isPath ((printedDiagramSpec M.schedule).shape lam)
        rw [e]
        trivial
      refine ⟨fun _ n=>some (L n),?_⟩
      rintro _ ⟨x,rfl⟩ i
      let v := Eq.mp (congrArg Shape.Entry e) (x lam i)
      refine ⟨⟨0,fun n=>prefixRead n (code n) v⟩,fun P=>?_⟩
      rw [arrowReadRaw,interpretedPlacement_path _ _ hp]
      have hL : actualPlacementWord (DegreePlacement.fromDiagram D x) lam i=
          (0,fun n=>some (L n,prefixRead n (code n) v)) := by
        unfold actualPlacementWord
        rw [DegreePlacement.fromDiagram_path D x _ e i]
        simp [DegreePlacement.shapePath,pathRefDecode_encode,v]
      rw [hL]
      rfl
  exact hShape ((printedDiagramSpec M.schedule).shape lam) rfl

def arrowNextColor {p : ℕ} (hp : 0<p) (s : Fin p) : Fin p :=
  ⟨(s.1+1)%p,Nat.mod_lt _ hp⟩

theorem arrowNextColor_ne {p : ℕ} (hp : 2≤p) (s : Fin p) :
    arrowNextColor (by omega) s≠s := by
  intro he
  have h := congrArg Fin.val he
  change (s.1+1)%p=s.1 at h
  have hh := s.2
  by_cases hz : s.1+1=p
  · rw [hz,Nat.mod_self] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

def arrowCanonicalSymbolColor {p : ℕ} (hp : 0<p) (part : Rank a→Fin p) (t : PrintedPairSymbols a) : Fin p :=
  if t.1.2=.incomparable then part t.1.1 else arrowNextColor hp (part t.1.1)

def arrowCanonicalActualColor {p : ℕ} (hp : 0<p) (part : Rank a→Fin p) : Pair→Fin p :=
  arrowCanonicalSymbolColor hp part ∘ printedPairSymbol M.schedule

theorem arrowCanonicalActualColor_valid {p : ℕ} (hp : 0<p) (part : Rank a→Fin p) :
    PrintedPairColoringValid M (arrowCanonicalActualColor M hp part) := by
  constructor
  · exact (measurable_of_countable _).comp (printedPairSymbol_measurable M.schedule inferInstance)
  · exact ⟨fun z t hx hy=>congrArg (arrowCanonicalSymbolColor hp part) (printedPairSymbol_invariance M.schedule inferInstance z t hx hy),
      fun z t hx hy=>congrArg (arrowCanonicalSymbolColor hp part) (printedPairSymbol_symm M.schedule inferInstance z t hx hy)⟩

theorem arrowColor_classifies_firsts {p : ℕ} (hp : 2≤p) (part : Rank a→Fin p)
    (s : Fin p) (G : Set (ActualDiagram M))
    (hCol : ∀ z : Pair,z.1.1∈G→z.1.2∈G→arrowCanonicalActualColor M (by omega) part z=s) :
    ComparableDifferencePattern (arrowReadRaw M '' G) {r | part r=s} := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r hf
  have hFail : ¬ActualPrefix M a x y := fun h=>hf.2 (arrowReadRaw_eq M x y |>.mp h r)
  let z : Pair := ⟨(x,y),hFail⟩
  have hPre : ActualPrefix M r.1 x y := fun q hq=>(arrowRawRoster_iff M x y q).mpr (hf.1 q hq)
  have hNe : ¬rosterEq D x y r := fun h=>hf.2 ((arrowRawRoster_iff M x y r).mp h)
  have hSym : printedPairSymbol M.schedule z =
      ⟨(r,printedPairOriginalType D r x y), by
        by_cases h : r.1+1<a
        · exact Or.inr h
        · exact Or.inl (printedPairOriginalType_notBad_terminal M.schedule r h _ _)⟩ :=
    (printedPairSymbol_fibre M.schedule z _).mpr ⟨⟨hPre,hNe⟩,rfl⟩
  have hC := hCol z hx hy
  unfold arrowCanonicalActualColor Function.comp at hC
  rw [hSym] at hC
  have tag : printedPairOriginalType D r x y=.incomparable ↔
      ¬PlacementRosterLe (arrowReadRaw M x) (arrowReadRaw M y) r ∧
      ¬PlacementRosterLe (arrowReadRaw M y) (arrowReadRaw M x) r := by
    rw [arrowReadRaw,arrowReadRaw,DegreePlacement.fromDiagram_roster,DegreePlacement.fromDiagram_roster]
    unfold printedPairOriginalType RawRosterLe
    dsimp only
    split
    · rename_i h
      exact ⟨fun _=>h,fun _=>rfl⟩
    · rename_i h
      split <;> exact ⟨fun he=>(by cases he),fun hc=>False.elim (h hc)⟩
  constructor
  · intro hs
    apply tag.mp
    by_contra hn
    have he : arrowNextColor (by omega) (part r)=s := by
      simpa only [arrowCanonicalSymbolColor,ite_eq_right hn] using hC
    exact arrowNextColor_ne hp (part r) (he.trans hs.symm)
  · intro hs
    by_contra! hn
    have he : part r=s := by
      simpa only [arrowCanonicalSymbolColor,ite_eq_left (tag.mpr hn)] using hC
    exact hs he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.arrowColor_classifies_firsts
#print axioms InvariantsUniversality.Chapter4.Interval.arrowReadRaw_usesPaths
