import RelayShortSupportPositionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def SeedPositionProjection (M : ZFCModel.{0}) (r P : M.obj) :=
  ∀ u z, M.atPair P u z → SeedPullFunc M r u z

theorem actual_short_position_pullback {n m A r U V : M.obj}
    (rm : M.Map r n m) (cm : codes M m A U) (cn : codes M n A V) :
    ∃ P, M.Map P U V ∧ SeedPositionProjection M r P := by
  obtain ⟨P,pp⟩ := M.relate U V (M.env r)
    (fun q => SeedPullFunc M (q 2) (q 0) (q 1)) (by unfold SeedPullFunc; sets16410)
  change M.Rel U V P (SeedPullFunc M r) at pp
  obtain ⟨pm,rr⟩ := pp.map (by
    intro u uu
    have um := (cm _).mp uu
    obtain ⟨z,zm,zz⟩ := actual_seed_pull_function rm um
    refine ⟨z,(cn _).mpr zm,zz,?_⟩
    intro z' zz' r'
    have zm' := (cn _).mp zz'
    exact M.laws.ext _ _ (fun x => by
      constructor
      · intro h
        obtain ⟨i,ii,rfl⟩ := zm'.1 _ h
        exact (zz _ _).mpr ((r' _ _).mp h)
      · intro h
        obtain ⟨i,ii,rfl⟩ := zm.1 _ h
        exact (r' _ _).mpr ((zz _ _).mp h)))
  let _ := rr
  refine ⟨P,pm,?_⟩
  intro u z uz
  obtain ⟨uu,zv⟩ := pair_domain pm uz
  exact (pp.2 _ _ uu zv).mp uz

theorem actual_short_position_recovers_support {n m A s t r U V P : M.obj}
    (sm : M.Map s n A) (tm : M.Map t m A) (rm : M.Map r n m)
    (pos : SeedPosition M s t r) (cm : codes M m A U) (cn : codes M n A V)
    (pm : M.Map P U V) (pull : SeedPositionProjection M r P) :
    M.app P t = s := by
  have tt := (cm _).mpr tm
  have p := (pm.2 _ tt).2
  have zm := (cn _).mp (pm.2 _ tt).1
  have read i (ii : M.mem i n) : M.app (M.app P t) i = M.app s i := by
    exact (seed_pull_function_read rm tm zm (pull _ _ p) ii).trans (seed_position_reads sm tm rm pos _ ii)
  exact M.laws.ext _ _ (fun z => by
    constructor
    · intro h
      obtain ⟨i,ii,rfl⟩ := zm.1 _ h
      exact (read _ ii).symm ▸ (sm.2 _ ii).2
    · intro h
      obtain ⟨i,ii,rfl⟩ := sm.1 _ h
      exact (read _ ii) ▸ (zm.2 _ ii).2)

theorem actual_short_position_projection_cocycle {n m l A r r' r'' U V W P P' P'' : M.obj}
    (rm : M.Map r n m) (r'm : M.Map r' m l) (r''m : M.Map r'' n l)
    (co : ∀ i, M.mem i n → M.app r'' i = M.app r' (M.app r i))
    (cu : codes M n A U) (cv : codes M m A V) (cw : codes M l A W)
    (pm : M.Map P V U) (pm' : M.Map P' W V) (pm'' : M.Map P'' W U)
    (a : SeedPositionProjection M r P) (b : SeedPositionProjection M r' P')
    (c : SeedPositionProjection M r'' P'') :
    ∀ t, M.mem t W → M.app P'' t = M.app P (M.app P' t) := by
  intro t tw
  have tm := (cw _).mp tw
  have pv := (pm'.2 _ tw).1
  have vm := (cv _).mp pv
  have um := (cu _).mp (pm.2 _ pv).1
  have u'm := (cu _).mp (pm''.2 _ tw).1
  have read i (ii : M.mem i n) : M.app (M.app P'' t) i = M.app (M.app P (M.app P' t)) i := by
    rw [seed_pull_function_read r''m tm u'm (c _ _ (pm''.2 _ tw).2) ii,
      seed_pull_function_read rm vm um (a _ _ (pm.2 _ pv).2) ii,
      seed_pull_function_read r'm tm vm (b _ _ (pm'.2 _ tw).2) (rm.2 _ ii).1,co _ ii]
  exact M.laws.ext _ _ (fun z => by
    constructor
    · intro h
      obtain ⟨i,ii,rfl⟩ := u'm.1 _ h
      exact (read _ ii).symm ▸ (um.2 _ ii).2
    · intro h
      obtain ⟨i,ii,rfl⟩ := um.1 _ h
      exact (read _ ii) ▸ (u'm.2 _ ii).2)

end IU13B2.Dyadic.InternalTree.Loom
