import RelaySeedLosClosedNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def CodedSeedLosPair (M : ZFCModel.{0}) (n D F T H X q a b : M.obj) :=
  ∀ s W t, LevyGraph M s n H → LevyGraph M W D X → LevyGraph M t n T →
    (∀ i f y, M.atPair s i f → M.atPair q f y → M.atPair t i y) →
    (∀ d u, M.atPair W d u → SeedTupleRead M s d u) →
    (M.mem t b ↔ ∃ C, M.mem C F ∧
      ∀ d, M.mem d C ↔ M.mem d D ∧ ∃ u, M.atPair W d u ∧ M.mem u a)

theorem coded_seed_los_pair_iff {n D F A T H X q a b : M.obj} (qm : M.Map q H T) :
    CodedSeedLosPair M n D F T H X q a b ↔ SeedLosPair M n D F A T H X q a b := by
  have convert {W : M.obj} (wm : M.Map W D X) :
      (∃ C, M.mem C F ∧ ∀ d, M.mem d C ↔ M.mem d D ∧ ∃ u, M.atPair W d u ∧ M.mem u a) ↔
        SeedAccepted M D F (fun d => M.mem (M.app W d) a) := by
    have h d : (M.mem d D ∧ ∃ u, M.atPair W d u ∧ M.mem u a) ↔
        M.mem d D ∧ M.mem (M.app W d) a :=
      and_congr_right (fun dd => ⟨fun ⟨u,du,ua⟩ => (map_at wm du).symm ▸ ua,
        fun ua => ⟨_,(wm.2 _ dd).2,ua⟩⟩)
    exact ⟨fun ⟨C,cf,c⟩ => ⟨C,cf,fun d => (c _).trans (h _)⟩,
      fun ⟨C,cf,c⟩ => ⟨C,cf,fun d => (c _).trans (h _).symm⟩⟩
  constructor
  · intro h s W t sm wm tm st sw
    refine (h _ _ _ (LevyGraph.of_map sm) (LevyGraph.of_map wm) (LevyGraph.of_map tm) ?_ ?_).trans
      (convert wm)
    · intro i f y iff fy
      have in' := (pair_domain sm iff).1
      rw [← map_at qm fy,← map_at sm iff,← st _ in']
      exact (tm.2 _ in').2
    · intro d u du
      exact (map_at wm du) ▸ sw _ (pair_domain wm du).1
  · intro h s W t sm wm tm st sw
    refine (h _ _ _ sm.map wm.map tm.map ?_ ?_).trans (convert wm.map).symm
    · intro i ii
      exact map_at tm.map (st _ _ _ (sm.map.2 _ ii).2 (qm.2 _ (sm.map.2 _ ii).1).2)
    · intro d dd
      exact sw _ _ (wm.map.2 _ dd).2

theorem intrinsic_seed_los_all_relations {n D F A T H X Y q : M.obj}
    (uf : SeedUltra M D F) (a0 : ∃ a, M.mem a A)
    (hs : ∀ f, M.mem f H ↔ M.Map f D A)
    (cs : codes M n A X) (ct : codes M n T Y)
    (qm : M.Map q H T) (qo : M.Onto q H T)
    (atomic : ∀ f g c, M.mem f H → M.mem g H →
      (testAt M c (M.app q f) (M.app q g) ↔ modSeed M D F f g c)) :
    ∃ G, Closed M n A T X Y G ∧
      ∀ a b, M.atPair G a b → SeedLosPair M n D F A T H X q a b := by
  obtain ⟨G,g⟩ := M.relate (M.power X) (M.power Y)
    (push n (push D (push F (push T (push H (push X (M.env q)))))))
    (fun p => CodedSeedLosPair M (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 0) (p 1))
    (by unfold CodedSeedLosPair LevyGraph SeedTupleRead; sets16410)
  change M.Rel (M.power X) (M.power Y) G (CodedSeedLosPair M n D F T H X q) at g
  have showPair (a b : M.obj) (sa : M.sub a X) (sb : M.sub b Y) (h : SeedLosPair M n D F A T H X q a b) :
      M.atPair G a b :=
    (g.2 _ _ ((M.laws.power_spec _ _).mpr sa) ((M.laws.power_spec _ _).mpr sb)).mpr
      ((coded_seed_los_pair_iff qm).mpr h)
  have getPair {a b : M.obj} (h : M.atPair G a b) :
      M.sub a X ∧ M.sub b Y ∧ SeedLosPair M n D F A T H X q a b := by
    obtain ⟨x,y,ax,by',eq⟩ := g.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(M.laws.power_spec _ _).mp ax,(M.laws.power_spec _ _).mp by',
      (coded_seed_los_pair_iff qm).mp ((g.2 _ _ ax by').mp h)⟩
  refine ⟨G,⟨?_,?_,?_,?_⟩,fun _ _ h => (getPair h).2.2⟩
  · intro i j ii jj a b h
    rcases h with ⟨a',b'⟩ | ⟨a',b'⟩
    · have ar : ∀ f g, M.mem f H → M.mem g H →
          (testAt M true (M.app q f) (M.app q g) ↔ modSeed M D F f g true) :=
        fun f g => atomic f g true
      exact showPair _ _ (fun x ax => ((a' _).mp ax).1) (fun x bx => ((b' _).mp bx).1)
        (intrinsic_seed_los_atomic cs ct hs ii jj ar
          (fun x => (a' x).trans (by simp)) (fun x => (b' x).trans (by simp)))
    · have ar : ∀ f g, M.mem f H → M.mem g H →
          (testAt M false (M.app q f) (M.app q g) ↔ modSeed M D F f g false) :=
        fun f g => atomic f g false
      exact showPair _ _ (fun x ax => ((a' _).mp ax).1) (fun x bx => ((b' _).mp bx).1)
        (intrinsic_seed_los_atomic cs ct hs ii jj ar
          (fun x => (a' x).trans (by simp)) (fun x => (b' x).trans (by simp)))
  · intro a b h c d hc hd
    exact showPair _ _ (fun x xc => ((hc _).mp xc).1) (fun x xd => ((hd _).mp xd).1)
      (intrinsic_seed_los_neg uf ct hc hd (getPair h).2.2)
  · intro a b c d ab cd e f ae bf
    have ha := getPair ab
    have hb := getPair cd
    exact showPair _ _ (fun x xe => ha.1 _ ((ae _).mp xe).1)
      (fun x xf => ha.2.1 _ ((bf _).mp xf).1)
      (intrinsic_seed_los_meet uf.toSeedFilter ae bf ha.2.2 hb.2.2)
  · intro i ii a b ab c d hc hd
    have cx x (h : M.mem x c) : M.mem x X := by
      obtain ⟨_,_,v⟩ := (hc _).mp h
      exact (cs _).mpr v.1
    have dy y (h : M.mem y d) : M.mem y Y := by
      obtain ⟨_,_,v⟩ := (hd _).mp h
      exact (ct _).mpr v.1
    exact showPair _ _ cx dy
      (intrinsic_seed_los_projection uf.toSeedFilter a0 hs cs qm qo ii hc hd (getPair ab).2.2)

end IU13B2.Dyadic.InternalTree.Loom
