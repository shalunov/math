import RelayShortPositionPullbackNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

def RelativePositionProjection (M : ZFCModel.{0}) (X r P : M.obj) :=
  ∀ u z, M.mem u X → M.mem z X → graphIn M X P u z →
    ∀ i x, M.mem i X → M.mem x X →
      (graphIn M X z i x ↔ ∃ j, M.mem j X ∧ graphIn M X r i j ∧ graphIn M X u j x)

private theorem relative_position_projection_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => RelativePositionProjection M X (q 0) (q 1)) := by
  have du := graphIn_adm_wide M 16 1 3 4 (by decide) (by decide) (by decide)
  have ix := graphIn_adm_wide M 16 4 5 6 (by decide) (by decide) (by decide)
  have ri := graphIn_adm_wide M 16 0 5 7 (by decide) (by decide) (by decide)
  have ux := graphIn_adm_wide M 16 3 7 6 (by decide) (by decide) (by decide)
  have test := (ix.iff ((ri.and ux).some 7)).all 6 |>.all 5
  refine ((du.imp test).all 4 |>.all 3).congr ?_
  intro X q
  simp (disch := decide) only [RelativePositionProjection,Function.update_self,Function.update_of_ne]
  constructor
  · intro h u z ux zx uz i x ii xx
    exact h _ ux _ zx uz _ ii _ xx
  · intro h u ux z zx uz i ii x xx
    exact h _ _ ux zx uz _ _ ii xx

theorem relative_position_projection_iff {X r P : M.obj} (tx : M.isTrans X)
    (rx : M.mem r X) (px : M.mem P X) :
    RelativePositionProjection M X r P ↔ SeedPositionProjection M r P := by
  constructor
  · intro h u z uz i x
    have ux := domain_mem_of_graph_in_transitive tx px uz
    have zx := Emb.edge_mem tx px uz
    have read := h _ _ ux zx ((graphIn_iff tx px ux zx).mpr uz)
    constructor
    · intro ixx
      have ix := domain_mem_of_graph_in_transitive tx zx ixx
      have xx := Emb.edge_mem tx zx ixx
      obtain ⟨j,jx,ij,jp⟩ := (read _ _ ix xx).mp ((graphIn_iff tx zx ix xx).mpr ixx)
      exact ⟨j,(graphIn_iff tx rx ix jx).mp ij,(graphIn_iff tx ux jx xx).mp jp⟩
    · rintro ⟨j,ij,jp⟩
      have ix := domain_mem_of_graph_in_transitive tx rx ij
      have jx := Emb.edge_mem tx rx ij
      have xx := Emb.edge_mem tx ux jp
      exact (graphIn_iff tx zx ix xx).mp ((read _ _ ix xx).mpr
        ⟨j,jx,(graphIn_iff tx rx ix jx).mpr ij,(graphIn_iff tx ux jx xx).mpr jp⟩)
  · intro h u z ux zx uz i x ix xx
    have k := h _ _ ((graphIn_iff tx px ux zx).mp uz) i x
    constructor
    · intro zix
      obtain ⟨j,ij,jx⟩ := k.mp ((graphIn_iff tx zx ix xx).mp zix)
      have jj := Emb.edge_mem tx rx ij
      exact ⟨j,jj,(graphIn_iff tx rx ix jj).mpr ij,(graphIn_iff tx ux jj xx).mpr jx⟩
    · rintro ⟨j,jj,ij,jx⟩
      exact (graphIn_iff tx zx ix xx).mpr (k.mpr
        ⟨j,(graphIn_iff tx rx ix jj).mp ij,(graphIn_iff tx ux jj xx).mp jx⟩)

theorem elementary_image_seed_projection {X Y p r P : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (rx : M.mem r X) (px : M.mem P X) (proj : SeedPositionProjection M r P) :
    SeedPositionProjection M (M.app p r) (M.app p P) :=
  (relative_position_projection_iff ty (el.1.2 _ rx).1 (el.1.2 _ px).1).mp
    ((el.transfer3 (relative_position_projection_adm M) rx px px).mp
      ((relative_position_projection_iff tx rx px).mpr proj))

theorem elementary_fixes_internal_index_map {X Y p n m r : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (nx : M.mem n X) (mx : M.mem m X) (rx : M.mem r X)
    (nw : M.mem n M.omega) (mw : M.mem m M.omega)
    (fix : ∀ i, M.mem i M.omega → M.app p i = i)
    (rm : M.Map r n m) :
    M.app p r = r := by
  have im := elementary_literal_map_image el tx ty nx mx rx rm
  rw [fix _ nw,fix _ mw] at im
  have value i (ii : M.mem i n) : M.app (M.app p r) i = M.app r i := by
    have ri := (rm.2 _ ii).1
    have test := elementary_atPair_image el tx ty rx (tx _ nx _ ii) (tx _ mx _ ri) (rm.2 _ ii).2
    rw [fix _ (M.omega_ord.1 _ nw _ ii),fix _ (M.omega_ord.1 _ mw _ ri)] at test
    exact map_at im test
  exact M.laws.ext _ _ (fun z => by
    constructor
    · intro h
      obtain ⟨i,ii,rfl⟩ := im.1 _ h
      exact (value _ ii).symm ▸ (rm.2 _ ii).2
    · intro h
      obtain ⟨i,ii,rfl⟩ := rm.1 _ h
      exact (value _ ii) ▸ (im.2 _ ii).2)

theorem actual_short_copied_seed_projection {X Y p n m K A s t r U V P : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (nx : M.mem n X) (mx : M.mem m X) (kx : M.mem K X)
    (rx : M.mem r X) (px : M.mem P X) (ux : M.mem U X) (vx : M.mem V X)
    (nw : M.mem n M.omega) (mw : M.mem m M.omega)
    (fix : ∀ i, M.mem i M.omega → M.app p i = i)
    (sm : M.Map s n A) (tm : M.Map t m A) (rm : M.Map r n m)
    (pos : SeedPosition M s t r) (sub : M.sub A (M.app p K))
    (cu : codes M m K U) (cv : codes M n K V)
    (tY : M.mem t Y) (pm : M.Map P U V) (proj : SeedPositionProjection M r P) :
    M.mem t (M.app p U) ∧ M.app (M.app p P) t = s := by
  have rm' := elementary_fixes_internal_index_map el tx ty nx mx rx nw mw fix rm
  have pull := elementary_image_seed_projection el tx ty rx px proj
  rw [rm'] at pull
  have t'm : M.Map t m (M.app p K) := ⟨tm.1,fun i ii => ⟨sub _ (tm.2 _ ii).1,(tm.2 _ ii).2⟩⟩
  have tt := (elementary_full_function_space el tx ty mx kx ux cu _ tY).mpr (fix _ mw |>.symm ▸ t'm)
  have pm' := elementary_literal_map_image el tx ty ux vx px pm
  have zu := (pm'.2 _ tt).1
  have zm := (elementary_full_function_space el tx ty nx kx vx cv _
    (ty _ (el.1.2 _ vx).1 _ zu)).mp zu
  rw [fix _ nw] at zm
  have sm' : M.Map s n (M.app p K) := ⟨sm.1,fun i ii => ⟨sub _ (sm.2 _ ii).1,(sm.2 _ ii).2⟩⟩
  have read i (ii : M.mem i n) : M.app (M.app (M.app p P) t) i = M.app s i :=
    (seed_pull_function_read rm t'm zm (pull _ _ (pm'.2 _ tt).2) ii).trans (seed_position_reads sm tm rm pos _ ii)
  refine ⟨tt,M.laws.ext _ _ (fun z => ?_)⟩
  constructor
  · intro h
    obtain ⟨i,ii,rfl⟩ := zm.1 _ h
    exact (read _ ii).symm ▸ (sm'.2 _ ii).2
  · intro h
    obtain ⟨i,ii,rfl⟩ := sm'.1 _ h
    exact (read _ ii) ▸ (zm.2 _ ii).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
