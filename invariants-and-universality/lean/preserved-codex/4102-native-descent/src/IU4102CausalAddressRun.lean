import IU4102CausalPlacementStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Only actual internally coded Kuratowski pairs are projected. -/
def PlaceEntry (isRaw : Bool) (T i c : V) : Prop :=
  ∃ p d f, val T i p ∧ pair p d f ∧ c = (if isRaw then d else f)

def placeEntryF (isRaw : Bool) (T i c : Nat) : F :=
  ex (ex (ex (both (valF (T+3) (i+3) 2)
    (both (pairF 2 1 0) (.eq (c+3) (if isRaw then 1 else 0))))))

theorem placeEntryS (s : Nat → V) (b : Bool) (T i c : Nat) :
    sat (placeEntryF b T i c) s ↔ PlaceEntry b (s T) (s i) (s c) := by
  cases b <;> simp only [placeEntryF,PlaceEntry,exS,andS,valS,pairS,sat,push,
    ↓reduceIte,Bool.false_eq_true]

def PlaceProjection (isRaw : Bool) (T i R : V) : Prop :=
  fam R (el i) ∧ ∀ j x, val R j x ↔ j ∈ i ∧ PlaceEntry isRaw T j x

def placeProjectionF (isRaw : Bool) (T i R : Nat) : F :=
  both (rankFamF i R) (.all (.all (iffF (valF (R+2) 1 0)
    (both (.mem 1 (i+2)) (placeEntryF isRaw (T+2) 1 0)))))

theorem placeProjectionS (s : Nat → V) (b : Bool) (T i R : Nat) :
    sat (placeProjectionF b T i R) s ↔ PlaceProjection b (s T) (s i) (s R) := by
  simp only [placeProjectionF,PlaceProjection,andS,rankFamS,sat,iffS,valS,placeEntryS,push]

theorem placeProjectionExists (H : ZF V) (isRaw : Bool) {T i : V}
    (gT : fam T (el i)) (pairs : ∀ j p, val T j p → ∃ d f, pair p d f) :
    ∃ R, PlaceProjection isRaw T i R := by
  exact makeGraph H ⟨i,fun _ => Iff.rfl⟩ (PlaceEntry isRaw T)
    (ex (both (pairF 1 2 0) (placeEntryF isRaw 3 2 0))) (fun _ => T)
    (by intros; simp only [exS,andS,pairS,placeEntryS,push]) (fun _ _ _ _ => trivial) (by
      intro j ji
      obtain ⟨p,jp⟩ := total gT ji
      obtain ⟨d,f,pf⟩ := pairs j p jp
      refine ⟨if isRaw then d else f,fun z => ⟨?_,fun e => ⟨p,d,f,jp,pf,e⟩⟩⟩
      rintro ⟨q,d',f',jq,k,e⟩
      have h := unique gT jq jp
      subst q
      obtain ⟨eq,eq'⟩ := pairInj k pf
      simpa only [eq,eq'] using e)

theorem placeProjectionUnique (H : ZF V) {b : Bool} {T i R R' : V}
    (p : PlaceProjection b T i R) (q : PlaceProjection b T i R') : R = R' :=
  graphValUnique H p.1 q.1 fun j x => (p.2 j x).trans (q.2 j x).symm

def PairedPlacement (w a L W C E A G K M P Base Sym Paths i T p : V) : Prop :=
  ∃ R d f, PlaceProjection false T i R ∧ pair p d f ∧ RankedRoster w C i f ∧
    CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R d f

def pairedPlacementF (w a L W C E A G K M P Base Sym Paths i T p : Nat) : F :=
  ex (ex (ex (both (placeProjectionF false (T+3) (i+3) 2)
    (both (pairF (p+3) 1 0) (both (rankedRosterF (w+3) (C+3) (i+3) 0)
      (causalPlacementValueF (w+3) (a+3) (L+3) (W+3) (C+3) (E+3)
        (A+3) (G+3) (K+3) (M+3) (P+3) (Base+3) (Sym+3) (Paths+3) (i+3) 2 1 0))))))

theorem pairedPlacementS (s : Nat → V)
    (w a L W C E A G K M P Base Sym Paths i T p : Nat) :
    sat (pairedPlacementF w a L W C E A G K M P Base Sym Paths i T p) s ↔
      PairedPlacement (s w) (s a) (s L) (s W) (s C) (s E) (s A) (s G) (s K) (s M)
        (s P) (s Base) (s Sym) (s Paths) (s i) (s T) (s p) := by
  simp only [pairedPlacementF,PairedPlacement,exS,andS,placeProjectionS,pairS,rankedRosterS,
    causalPlacementValueS,push]

def placementProgram : F := pairedPlacementF 3 4 5 6 7 8 9 10 11 12 13 14 15 16 1 2 0

def placementEnvironment (w a L W C E A G K M P Base Sym Paths : V) : Nat → V :=
  push w (push a (push L (push W (push C (push E (push A (push G (push K
    (push M (push P (push Base (push Sym fun _ => Paths))))))))))))

theorem placementProgramRead (w a L W C E A G K M P Base Sym Paths i T p : V) :
    FuncStep placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) i T p ↔
      PairedPlacement w a L W C E A G K M P Base Sym Paths i T p := by
  simp only [placementProgram,placementEnvironment,FuncStep,pairedPlacementS,push]

theorem causalPlacementRecTotal (H : ZF V)
    {w a L W C E Q A G K M P Base Sym Paths : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (hA : fam A (fun j => le j a)) (tA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tag : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a)) (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z) :
    RecTotal placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a := by
  intro i T ia t
  have old (j p : V) (ji : j ∈ i) (jp : val T j p) :
      ∃ d f, pair p d f ∧ RankedRoster w C j f := by
    obtain ⟨S,_,run⟩ := t.2 j p ji jp
    obtain ⟨_,d,f,_,pr,typed,_⟩ := (placementProgramRead w a L W C E A G K M P Base Sym Paths j S p).mp run
    exact ⟨d,f,pr,typed⟩
  obtain ⟨R,pr⟩ := placeProjectionExists H false t.1 (fun j p jp => by
    obtain ⟨d,f,e,_⟩ := old j p (IU4103.typed t.1 jp).1 jp
    exact ⟨d,f,e⟩)
  have good (j f : V) (jf : val R j f) : RankedRoster w C j f := by
    obtain ⟨ji,p,d,f',jp,e,h⟩ := (pr.2 j f).mp jf
    obtain ⟨d',f'',e',typed⟩ := old j p ji jp
    exact (h.trans (pairInj e e').2).symm ▸ typed
  obtain ⟨d,f,gf,ef⟩ := causalPlacementValueTotal H hw ha lad tw space word layout logical ia pr.1 good
    hA tA hG hK tag hM eM
  obtain ⟨p,e⟩ := pairExists H d f
  refine ⟨p,fun p' => (placementProgramRead w a L W C E A G K M P Base Sym Paths i T p').trans
    ⟨?_,fun eq => ⟨R,d,f,pr,eq.symm ▸ e,gf,(ef d f).mpr ⟨rfl,rfl⟩⟩⟩⟩
  rintro ⟨R',d',f',pr',e',_,st⟩
  have h := placeProjectionUnique H pr' pr
  subst R'
  obtain ⟨ed,ef'⟩ := (ef d' f').mp st
  subst d'; subst f'
  exact pairEq H e' e

/-- One true causal ordinal history of raw address payloads and their
ranked values. Neither projection is assumed to exist before the run. -/
theorem actualPairedAddressRun (H : ZF V)
    {w a L W C E Q A G K M P Base Sym Paths : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (hA : fam A (fun j => le j a)) (tA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tag : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a)) (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z) :
    ∃ T, RecGraph placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a T :=
  internalFunctionalRecursion H ha
    (causalPlacementRecTotal H hw ha lad tw space word layout logical hA tA hG hK tag hM eM) a (.inr rfl)

end IU4102.Native
