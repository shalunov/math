import RelayShortDistinctSupportNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def SeedPosition (M : ZFCModel.{0}) (s t r : M.obj) :=
  ∀ i j, M.atPair r i j ↔ ∃ a, M.atPair s i a ∧ M.atPair t j a

theorem actual_distinct_seed_positions {n m A s t : M.obj}
    (sm : M.Map s n A) (tm : M.Map t m A) (sd : DistinctSeedCoordinates M s)
    (td : DistinctSeedCoordinates M t) (sub : ∀ x, RangeSeen M s x → RangeSeen M t x) :
    ∃ r, M.Map r n m ∧ M.InjOn r n ∧ SeedPosition M s t r := by
  obtain ⟨r,rr⟩ := M.relate n m (push s (M.env t))
    (fun q => ∃ a, M.atPair (q 2) (q 0) a ∧ M.atPair (q 3) (q 1) a) (by sets16410)
  change M.Rel n m r (fun i j => ∃ a, M.atPair s i a ∧ M.atPair t j a) at rr
  obtain ⟨rm,rv⟩ := rr.map (by
    intro i ii
    have ia := (sm.2 _ ii).2
    obtain ⟨j,ja⟩ := sub _ ⟨i,ia⟩
    refine ⟨j,(pair_domain tm ja).1,⟨_,ia,ja⟩,?_⟩
    rintro k _ ⟨a,b,c⟩
    rw [← map_at sm b] at c
    exact td _ _ _ c ja)
  let _ := rv
  have pos : SeedPosition M s t r := by
    intro i j
    constructor
    · intro ij
      obtain ⟨ii,jj⟩ := pair_domain rm ij
      exact (rr.2 _ _ ii jj).mp ij
    · rintro ⟨a,ia,ja⟩
      exact (rr.2 _ _ (pair_domain sm ia).1 (pair_domain tm ja).1).mpr ⟨a,ia,ja⟩
  refine ⟨r,rm,?_,pos⟩
  intro i j ii jj eq
  obtain ⟨a,ia,ra⟩ := (pos _ _).mp (rm.2 _ ii).2
  obtain ⟨b,jb,rb⟩ := (pos _ _).mp (rm.2 _ jj).2
  rw [← eq] at rb
  have e := (map_at tm ra).symm.trans (map_at tm rb)
  exact sd _ _ _ ia (e.symm ▸ jb)

theorem seed_position_reads {n m A s t r : M.obj}
    (sm : M.Map s n A) (tm : M.Map t m A) (rm : M.Map r n m)
    (pos : SeedPosition M s t r) :
    ∀ i, M.mem i n → M.app t (M.app r i) = M.app s i := by
  intro i ii
  obtain ⟨a,ia,ra⟩ := (pos _ _).mp (rm.2 _ ii).2
  exact (map_at tm ra).trans (map_at sm ia).symm

theorem seed_position_cocycle {n m l A s t u r r' r'' : M.obj}
    (sm : M.Map s n A) (tm : M.Map t m A) (um : M.Map u l A)
    (rm : M.Map r n m) (r'm : M.Map r' m l) (r''m : M.Map r'' n l)
    (rr : SeedPosition M s t r) (rr' : SeedPosition M t u r')
    (rr'' : SeedPosition M s u r'') (uu : DistinctSeedCoordinates M u) :
    ∀ i, M.mem i n → M.app r'' i = M.app r' (M.app r i) := by
  intro i ii
  have a := seed_position_reads sm tm rm rr _ ii
  have b := seed_position_reads tm um r'm rr' _ (rm.2 _ ii).1
  have c := seed_position_reads sm um r''m rr'' _ ii
  have left := (um.2 _ (r''m.2 _ ii).1).2
  have right := (um.2 _ (r'm.2 _ (rm.2 _ ii).1).1).2
  rw [c] at left
  rw [b,a] at right
  exact uu _ _ _ left right

theorem seed_position_identity {n A s r : M.obj}
    (sm : M.Map s n A) (rm : M.Map r n n) (sd : DistinctSeedCoordinates M s)
    (p : SeedPosition M s s r) :
    ∀ i, M.mem i n → M.app r i = i := by
  intro i ii
  have eq := seed_position_reads sm sm rm p _ ii
  exact sd _ _ _ (eq ▸ (sm.2 _ (rm.2 _ ii).1).2) (sm.2 _ ii).2

end IU13B2.Dyadic.InternalTree.Loom
