import IU13BNativeRule5DcpBank

/-!
Independent expansion of the original move. The unchanged declarations
below use a separate namespace. The packet is written out according to
the checked RoundFields equality. This is a local verification with
InternalMaps16410, not a replay of the original named import closure.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {M : ZFCModel.{0}}

def GStarPred (V : ZFCModel.{0}) (len oldLen t old : V.obj) : Prop :=
  V.mem oldLen V.omega ∧ len = V.succ oldLen ∧ V.Map old oldLen V.omega ∧
    ∀ i, V.mem i oldLen → V.app old i = V.app t i

def GStarNonroot (V : ZFCModel.{0}) (n l k t u oldLen oldWord oldSubtype exceeds : V.obj) : Prop :=
  V.mem l n ∧ ∃ j s w,
    V.atPair oldLen l j ∧ V.atPair oldWord l s ∧ V.atPair oldSubtype l w ∧
    GStarPred V k j t s ∧ V.atPair exceeds u w

structure GStarAtoms (V : ZFCModel.{0}) where
  X : V.obj
  types : V.obj
  arity : V.obj
  domain : V.obj
  elastic : V.obj
  root : V.obj
  exceeds : V.obj
  subtype : V.obj
  high : V.obj
  cap : V.obj
  node : V.obj → V.obj → V.obj → Prop

variable {V : ZFCModel.{0}}

/-- An actual each-round internal snapshot, populated by word append
during the chosen phase. The value x has not been recoded as a type move. -/
structure GStarRound (V : ZFCModel.{0}) where
  n : V.obj
  l : V.obj
  k : V.obj
  t : V.obj
  u : V.obj
  w : V.obj
  x : V.obj
  s : V.obj

def GStarII {V : ZFCModel.{0}} (b : GStarAtoms V) (r : GStarRound V)
    (rankX prevU lens words subtypes xs : V.obj) : Prop :=
  V.mem r.n V.omega ∧ V.mem r.k V.omega ∧ V.Map r.t r.k V.omega ∧
  V.mem r.u b.types ∧ V.atPair b.arity r.u (V.succ (V.succ r.k)) ∧
  V.mem r.u b.elastic ∧
  V.Map xs r.n b.X ∧ V.Map r.s r.k b.X ∧
  (∀ i, V.mem i r.k → V.mem i r.n ∧ V.app r.s i = V.app xs i) ∧
  b.node r.u r.s r.t ∧
  (∃ d, V.atPair b.domain r.u d ∧
    ((r.n = V.empty ∧ V.mem rankX d) ∨
     (r.n ≠ V.empty ∧ ∃ d', V.atPair b.domain prevU d' ∧ V.mem d' d))) ∧
  ((r.k = V.empty ∧ V.mem r.u b.root) ∨
   (r.k ≠ V.empty ∧ GStarNonroot V r.n r.l r.k r.t r.u lens words subtypes b.exceeds))

def ActualPayloadNode (M : ZFCModel.{0}) (Payload Marks u s t : M.obj) : Prop :=
  ∃ c, M.atPair Marks (M.ordered s t) c ∧ M.mem c (M.app Payload u)

def IITriple (M : ZFCModel.{0}) (l t u : M.obj) : M.obj :=
  M.ordered l (M.ordered t u)

private theorem coded_gstar_pred_iff {k j t old : M.obj} (tm : M.Map t k M.omega) :
    CodedGStarPred M M.omega k j t old ↔ GStarPred M k j t old := by
  constructor
  · rintro ⟨jw,kj,om,h⟩
    exact ⟨jw,kj,om,fun i hi => (map_at tm (h _ _ hi (om.2 _ hi).2)).symm⟩
  · rintro ⟨jw,kj,om,h⟩
    refine ⟨jw,kj,om,?_⟩
    intro i a hi ha
    have ik : M.mem i k := by
      rw [kj]
      exact (M.mem_succ _ _).mpr (.inl hi)
    rw [← map_at om ha,h _ hi]
    exact (tm.2 _ ik).2

private theorem coded_gstar_nonroot_iff {n l k t u lens words subtypes exceeds : M.obj}
    (tm : M.Map t k M.omega) :
    CodedGStarNonroot M M.omega n l k t u lens words subtypes exceeds ↔
      GStarNonroot M n l k t u lens words subtypes exceeds := by
  constructor
  · rintro ⟨nl,j,s,w,hl,hs,hw,h,ex⟩
    exact ⟨nl,j,s,w,hl,hs,hw,(coded_gstar_pred_iff tm).mp h,ex⟩
  · rintro ⟨nl,j,s,w,hl,hs,hw,h,ex⟩
    exact ⟨nl,j,s,w,hl,hs,hw,(coded_gstar_pred_iff tm).mpr h,ex⟩

theorem actual_coded_II_exact {Atoms : GStarAtoms M} (r : GStarRound M)
    {Payload Marks Types rankX prevU lens words subtypes xs : M.obj}
    (pm : M.Map Payload Atoms.types Types)
    (auth : ∀ u s t, Atoms.node u s t ↔ ActualPayloadNode M Payload Marks u s t) :
    CodedGStarII M M.omega M.empty Atoms.X Atoms.types Atoms.arity Atoms.domain
      Atoms.elastic Atoms.root Atoms.exceeds Payload Marks r.n r.l r.k r.t r.u r.s
      rankX prevU lens words subtypes xs ↔
      GStarII Atoms r rankX prevU lens words subtypes xs := by
  have parent (tm : M.Map r.t r.k M.omega) :
      (r.k = M.empty ∧ M.mem r.u Atoms.root ∨ r.k ≠ M.empty ∧
        CodedGStarNonroot M M.omega r.n r.l r.k r.t r.u lens words subtypes Atoms.exceeds) ↔
      (r.k = M.empty ∧ M.mem r.u Atoms.root ∨ r.k ≠ M.empty ∧
        GStarNonroot M r.n r.l r.k r.t r.u lens words subtypes Atoms.exceeds) :=
    or_congr Iff.rfl (and_congr Iff.rfl (coded_gstar_nonroot_iff tm))
  constructor
  · rintro ⟨nw,kw,tm,ut,ar,el,xm,sm,sread,⟨row,key,c,ur,rfl,mark,ct⟩,dom,pa⟩
    have node := (auth _ _ _).mpr ⟨c,mark,(map_at pm ur).symm ▸ ct⟩
    refine ⟨nw,kw,tm,ut,ar,el,xm,sm,?_,node,dom,(parent tm).mp pa⟩
    intro i hi
    exact ⟨(sread _ hi).1,(map_at xm ((sread _ hi).2 _ (sm.2 _ hi).2)).symm⟩
  · rintro ⟨nw,kw,tm,ut,ar,el,xm,sm,sread,node,dom,pa⟩
    obtain ⟨c,mark,ct⟩ := (auth _ _ _).mp node
    refine ⟨nw,kw,tm,ut,ar,el,xm,sm,?_,⟨_,_,c,(pm.2 _ ut).2,rfl,mark,ct⟩,dom,(parent tm).mpr pa⟩
    intro i hi
    obtain ⟨inN,ev⟩ := sread _ hi
    refine ⟨inN,fun a ea => ?_⟩
    rw [← map_at sm ea,ev]
    exact (xm.2 _ inN).2


def packet (r : GStarRound M) : M.obj :=
  M.ordered r.n (M.ordered r.l (M.ordered r.k (M.ordered r.t
    (M.ordered r.u (M.ordered r.w (M.ordered r.x r.s))))))

theorem packet_fields (r : GStarRound M) (p : M.obj) :
    RoundFields M p r.n r.l r.k r.t r.u r.w r.x r.s ↔ p = packet r := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def OriginalIIRowRead (M : ZFCModel.{0})
    (Atoms : GStarAtoms M) (h Moves Legal Ranked HistoryLength rankX prevU lens words subtypes xs : M.obj) :
    Prop :=
  ∀ y, M.mem y Moves →
    (M.atPair Legal h y ↔ ∃ r : GStarRound M,
      M.atPair Ranked h (packet r) ∧ r.n = M.app HistoryLength h ∧
      y = IITriple M r.l r.t r.u ∧ GStarII Atoms r rankX prevU lens words subtypes xs)

theorem actual_original_phase_A
    (Atoms : GStarAtoms M)
    {H Moves Payload Marks Types Ranked Length Prev Lens Words Subtypes Inputs
      PrevT LensT WordsT SubtypesT InputsT rankX : M.obj}
    (pm : M.Map Payload Atoms.types Types)
    (auth : ∀ u s t, Atoms.node u s t ↔ ActualPayloadNode M Payload Marks u s t)
    (lt : M.Map Length H M.omega) (pv : M.Map Prev H PrevT)
    (lt' : M.Map Lens H LensT) (wt : M.Map Words H WordsT)
    (st : M.Map Subtypes H SubtypesT) (it : M.Map Inputs H InputsT) :
    ∃ A,
      M.Rel H Moves A (CodedHistoryII M M.omega M.empty Atoms.X Atoms.types Atoms.arity
        Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
        Length Prev Lens Words Subtypes Inputs rankX) ∧
      ∀ h, M.mem h H →
        OriginalIIRowRead M Atoms h Moves A Ranked Length rankX (M.app Prev h)
          (M.app Lens h) (M.app Words h) (M.app Subtypes h) (M.app Inputs h) := by

  obtain ⟨A,a⟩ := original_phase_table M H Moves Atoms.X Atoms.types Atoms.arity
    Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
    Length Prev Lens Words Subtypes Inputs rankX
  refine ⟨A,a,?_⟩
  intro h hh y yy
  refine (a.2 _ _ hh yy).trans ⟨?_,?_⟩
  · rintro ⟨pkt,n,l,k,t,u,w,x,s,_,prev,lens,words,subtypes,xs,hr,
      ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ln,pread,lread,wread,sread,xread,rfl,ye,hcode⟩
    let r : GStarRound M := ⟨n,l,k,t,u,w,x,s⟩
    have ex := (actual_coded_II_exact r pm auth).mp hcode
    rw [← map_at pv pread,← map_at lt' lread,← map_at wt wread,← map_at st sread,← map_at it xread] at ex
    exact ⟨r,hr,(map_at lt ln).symm,ye,ex⟩
  · rintro ⟨r,hr,hrLen,rfl,ex⟩
    have hc := (actual_coded_II_exact r pm auth).mpr ex
    have read : M.atPair Length h r.n := hrLen.symm ▸ (lt.2 _ hh).2
    exact ⟨packet r,r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,_,_,_,_,_,_,hr,
      ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,read,(pv.2 _ hh).2,(lt'.2 _ hh).2,
      (wt.2 _ hh).2,(st.2 _ hh).2,(it.2 _ hh).2,rfl,rfl,hc⟩

end IU13B1.RankClock.Rule5
