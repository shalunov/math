import IU862NativeRationalOuter

/-! Countable continuity from below for the actual computed open
content, using compactness internally on the identical tapes. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5100000
set_option maxRecDepth 6100

variable {Γ : Type u} {A : Ctx M Γ}

theorem vNumericOpenMass {v E : Γ → M.obj} (dv : V A v) (dE : V A E) :
    V A (fun t => CanonicalOpenMass M (v t) (E t)) := by
  apply V.spec (r:=fun t out => ∀ x, M.mem x out ↔ M.mem x (CanonicalOpenMass M (v t) (E t)))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff (dOpenContentHas dv.up.up dE.up.up x)
  · exact fun t out => ⟨fun h => M.ext _ _ h,by rintro rfl; exact fun _ => Iff.rfl⟩

def OpenMassBank (M : Model.{u}) (v G : M.obj) :=
  InternalGraph M M.omega (fun i => CanonicalOpenMass M v (read M G i))

theorem openMassBank_graph (v G : M.obj) :
    GraphOn M M.omega (OpenMassBank M v G) (fun i => CanonicalOpenMass M v (read M G i)) :=
  internal_graph_spec (vNumericOpenMass (V.const v) ((V.const G).rd (V.root M)))

theorem openMassBank_read (v G : M.obj) (n : N M) :
    read M (OpenMassBank M v G) n.v = CanonicalOpenMass M v (read M G n.v) :=
  at_read (openMassBank_graph v G) n.ok

theorem numeric_open_continuous_below {v G E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (_e : ModelOpen M E) (o : ∀ i : N M, ModelOpen M (read M G i.v))
    (inc : Increasing M G) (cov : CoversByRoster M G E) :
    CanonicalOpenMass M v E = UnionValues M (OpenMassBank M v G) := by
  apply M.ext
  intro x
  rw [open_content_has,unionValues_spec]
  constructor
  · rintro ⟨n,h⟩
    let K := OpenTile M E n
    have hk : InternallyClopen M K := openTile_clopen E n
    obtain ⟨j,jc⟩ := compact_countable_open_cover (tapeLocal_closed hk.2.choose_spec)
      (fun i => (o i).2) (fun y h => (cov _).mp (openTile_sub E n _ h))
    have Kj : M.sub K (read M G j.v) := by
      intro t ht
      obtain ⟨r,rfl⟩ := (C_spec _).mp (hk.1 t ht)
      obtain ⟨i,ij,hi⟩ := jc r ht
      exact inc i j (.inr ij) _ hi
    refine ⟨j,?_⟩
    rw [openMassBank_read]
    apply numeric_open_mono w Kj
    rwa [numeric_open_clopen w hk]
  · rintro ⟨n,h⟩
    have s : M.sub (read M G n.v) E := fun a z => (cov a).mpr ⟨n,z⟩
    rw [openMassBank_read] at h
    exact (open_content_has _ _ _).mp (numeric_open_mono w s x h)

theorem numeric_open_directed_sup {v G E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : ModelOpen M E) (o : ∀ i : N M, ModelOpen M (read M G i.v))
    (inc : Increasing M G) (cov : CoversByRoster M G E) :
    CutSup M (NumberCuts M) (OpenMassBank M v G) (CanonicalOpenMass M v E) := by
  rw [numeric_open_continuous_below w e o inc cov]
  apply bounded_cuts_supremum
  intro i
  rw [openMassBank_read]
  exact numeric_open_mem w.1

def TapeUnion (M : Model.{u}) (E F : M.obj) := M.sUnion (M.pair E F)

theorem tapeUnion_spec (E F x : M.obj) :
    M.mem x (TapeUnion M E F) ↔ M.mem x E ∨ M.mem x F := by
  rw [TapeUnion,M.union_spec]
  constructor
  · rintro ⟨G,gh,h⟩
    rcases (M.pair_spec _ _ _).mp gh with rfl|rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨E,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨F,(M.pair_spec _ _ _).mpr (.inr rfl),h⟩

theorem vTapeUnion {E F : Γ → M.obj} (dE : V A E) (dF : V A F) :
    V A (fun t => TapeUnion M (E t) (F t)) := by
  apply V.spec (r:=fun t G => ∀ x, M.mem x G ↔ M.mem x (E t) ∨ M.mem x (F t))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem dE.up.up).or (x.mem dF.up.up))
  · exact fun t G => ⟨fun h => M.ext _ _ fun x => (h x).trans (tapeUnion_spec _ _ x).symm,
      by rintro rfl; exact tapeUnion_spec _ _⟩

theorem tapeUnion_mono {E F G H : M.obj} (e : M.sub E G) (f : M.sub F H) :
    M.sub (TapeUnion M E F) (TapeUnion M G H) := by
  intro x h
  rw [tapeUnion_spec] at h ⊢
  exact h.elim (fun a => .inl (e _ a)) (fun b => .inr (f _ b))

theorem tapeUnion_open {E F : M.obj} (e : ModelOpen M E) (f : ModelOpen M F) :
    ModelOpen M (TapeUnion M E F) := by
  refine ⟨fun x h => ((tapeUnion_spec _ _ _).mp h).elim (e.1 _) (f.1 _),?_⟩
  intro x h
  rcases (tapeUnion_spec _ _ _).mp h with a|b
  · obtain ⟨n,l⟩ := e.2 x a
    exact ⟨n,fun y r => (tapeUnion_spec _ _ _).mpr (.inl (l y r))⟩
  · obtain ⟨n,l⟩ := f.2 x b
    exact ⟨n,fun y r => (tapeUnion_spec _ _ _).mpr (.inr (l y r))⟩

theorem tapeUnion_clopen {E F : M.obj} (e : InternallyClopen M E) (f : InternallyClopen M F) :
    InternallyClopen M (TapeUnion M E F) := by
  obtain ⟨e,i,ie⟩ := e
  obtain ⟨f,j,jf⟩ := f
  refine ⟨fun x h => ((tapeUnion_spec _ _ _).mp h).elim (e _) (f _),plus i j,?_⟩
  intro x y l
  rw [tapeUnion_spec,tapeUnion_spec,tapeLocal_mono ie (leP i j) x y l,
    tapeLocal_mono jf (leQ i j) x y l]

theorem numeric_clopen_subadd {v E F : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : InternallyClopen M E) (f : InternallyClopen M F) :
    M.sub (read M v (TapeUnion M E F)) (CutAdd M (read M v E) (read M v F)) := by
  let K := ClopenDiff M F E
  have k := clopenDiff_clopen f e
  have check : Partition2 M (TapeUnion M E F) E K := by
    constructor
    · intro x
      rw [tapeUnion_spec,clopenDiff_spec]
      constructor
      · rintro (a|b)
        · exact .inl a
        · by_cases c : M.mem x E
          · exact .inl c
          · exact .inr ⟨b,c⟩
      · rintro (a|⟨b,_⟩)
        · exact .inl a
        · exact .inr b
    · rintro x ⟨a,b⟩
      exact ((clopenDiff_spec _ _ _).mp b).2 a
  have eV := w.1.2 _ ((clopenSpace_spec _).mpr e)
  have fV := w.1.2 _ ((clopenSpace_spec _).mpr f)
  have kV := w.1.2 _ ((clopenSpace_spec _).mpr k)
  rw [w.2.2.2 _ _ _ check e k,cutOperator_read false eV kV]
  exact cut_add_mono eV kV eV fV (fun _ h => h)
    (numeric_content_mono w k f (fun x h => ((clopenDiff_spec F E x).mp h).1))

def TwinOpenTiles (M : Model.{u}) (E F : M.obj) :=
  InternalGraph M M.omega (fun i => TapeUnion M (OpenTile M E (asN M i)) (OpenTile M F (asN M i)))

theorem twinOpenTiles_read (E F : M.obj) (n : N M) :
    read M (TwinOpenTiles M E F) n.v = TapeUnion M (OpenTile M E n) (OpenTile M F n) := by
  let j := Num.norm (V.root M)
  have h : GraphOn M M.omega (TwinOpenTiles M E F)
      (fun i => TapeUnion M (OpenTile M E (asN M i)) (OpenTile M F (asN M i))) :=
    internal_graph_spec (vTapeUnion (vOpenTile (V.const E) j) (vOpenTile (V.const F) j))
  rw [at_read h n.ok,asN_v]

theorem numeric_open_subadd {v E F : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : ModelOpen M E) (f : ModelOpen M F) :
    M.sub (CanonicalOpenMass M v (TapeUnion M E F)) (CutAdd M (CanonicalOpenMass M v E) (CanonicalOpenMass M v F)) := by
  intro q h
  obtain ⟨n,h⟩ := (open_content_has _ _ _).mp h
  let K := OpenTile M (TapeUnion M E F) n
  have hk := openTile_clopen (TapeUnion M E F) n
  let G := TwinOpenTiles M E F
  have clo (i : N M) : InternallyClopen M (read M G i.v) := by
    change InternallyClopen M (read M (TwinOpenTiles M E F) i.v)
    rw [twinOpenTiles_read]
    exact tapeUnion_clopen (openTile_clopen _ _) (openTile_clopen _ _)
  have inc : Increasing M G := by
    intro i j h
    change M.sub (read M (TwinOpenTiles M E F) i.v) (read M (TwinOpenTiles M E F) j.v)
    rw [twinOpenTiles_read,twinOpenTiles_read]
    exact tapeUnion_mono (openTile_increasing E h) (openTile_increasing F h)
  have cov (r : Real M) (hr : M.mem r.v K) : ∃ i : N M, M.mem r.v (read M G i.v) := by
    rcases (tapeUnion_spec _ _ _).mp (openTile_sub _ n _ hr) with a|b
    · obtain ⟨i,l⟩ := (openTile_union e.1 e.2 r.v).mp a
      exact ⟨i,by
        change M.mem r.v (read M (TwinOpenTiles M E F) i.v)
        rw [twinOpenTiles_read,tapeUnion_spec]
        exact .inl l⟩
    · obtain ⟨i,l⟩ := (openTile_union f.1 f.2 r.v).mp b
      exact ⟨i,by
        change M.mem r.v (read M (TwinOpenTiles M E F) i.v)
        rw [twinOpenTiles_read,tapeUnion_spec]
        exact .inr l⟩
  obtain ⟨j,hj⟩ := compact_countable_open_cover (tapeLocal_closed hk.2.choose_spec)
    (fun i => tapeLocal_open (clo i).2.choose_spec) cov
  have kj : M.sub K (read M G j.v) := by
    intro x xe
    obtain ⟨r,rfl⟩ := (C_spec _).mp (hk.1 x xe)
    obtain ⟨i,ij,l⟩ := hj r xe
    exact inc _ _ (.inr ij) _ l
  have b := numeric_content_mono w hk (clo j) kj _ h
  change M.mem q (read M v (read M (TwinOpenTiles M E F) j.v)) at b
  rw [twinOpenTiles_read] at b
  have qa := numeric_clopen_subadd w (openTile_clopen E j) (openTile_clopen F j) _ b
  exact cut_add_mono (w.1.2 _ ((clopenSpace_spec _).mpr (openTile_clopen E j)))
    (w.1.2 _ ((clopenSpace_spec _).mpr (openTile_clopen F j)))
    (numeric_open_mem w.1) (numeric_open_mem w.1)
    (fun x h => (open_content_has _ _ _).mpr ⟨j,h⟩)
    (fun x h => (open_content_has _ _ _).mpr ⟨j,h⟩) _ qa

end IU862.Native.Arithmetic
end
