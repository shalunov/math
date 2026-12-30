import RelaySeedIntrinsicElementaryNative
import RelayElementaryCompositionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def SeedPullMeasure (M : ZFCModel.{0}) (D D' F F' p : M.obj) :=
  ∀ B B', M.sub B D → SeedTest M D' B' (fun x => M.mem (M.app p x) B) →
    (M.mem B F ↔ M.mem B' F')

theorem intrinsic_seed_acceptance_pull {D D' F F' p B : M.obj} {P : M.obj → Prop}
    (pm : M.Map p D' D) (pull : SeedPullMeasure M D D' F F' p)
    (test : SeedTest M D B P) :
    SeedAccepted M D F P ↔ SeedAccepted M D' F' (fun x => P (M.app p x)) := by
  obtain ⟨C,c⟩ := M.cut D' (push p (M.env B))
    (fun q => ∃ y, M.atPair (q 1) (q 0) y ∧ M.mem y (q 2)) (by sets16410)
  change ∀ x, M.mem x C ↔ M.mem x D' ∧ ∃ y, M.atPair p x y ∧ M.mem y B at c
  have raw x : M.mem x C ↔ M.mem x D' ∧ M.mem (M.app p x) B :=
    (c _).trans (and_congr_right (fun xd => ⟨fun ⟨y,xy,yb⟩ => (map_at pm xy).symm ▸ yb,
      fun h => ⟨_,(pm.2 _ xd).2,h⟩⟩))
  have tf x : M.mem x C ↔ M.mem x D' ∧ P (M.app p x) :=
    (raw _).trans (and_congr_right (fun xd => (test _).trans ⟨And.right,fun h => ⟨(pm.2 _ xd).1,h⟩⟩))
  exact (seed_accepted_iff_of_test test).trans
    ((pull _ _ (fun x xb => ((test _).mp xb).1) raw).trans (seed_accepted_iff_of_test tf).symm)

def SeedPullFunc (M : ZFCModel.{0}) (p f g : M.obj) :=
  ∀ x y, M.atPair g x y ↔ ∃ d, M.atPair p x d ∧ M.atPair f d y

theorem actual_seed_pull_function {D D' A p f : M.obj}
    (pm : M.Map p D' D) (fm : M.Map f D A) :
    ∃ g, M.Map g D' A ∧ SeedPullFunc M p f g := by
  obtain ⟨B,b⟩ := M.cartesian D' A
  obtain ⟨g,gm,_,read⟩ := internal_compose_graph pm fm b
  exact ⟨g,gm,read⟩

theorem seed_pull_function_read {D D' A p f g : M.obj}
    (pm : M.Map p D' D) (fm : M.Map f D A) (gm : M.Map g D' A)
    (pull : SeedPullFunc M p f g) {x : M.obj} (xd : M.mem x D') :
    M.app g x = M.app f (M.app p x) :=
  map_at gm ((pull _ _).mpr ⟨_,(pm.2 _ xd).2,(fm.2 _ (pm.2 _ xd).1).2⟩)

theorem actual_seed_pull_tuple {n D D' A H H' p s : M.obj}
    (pm : M.Map p D' D) (sm : M.Map s n H)
    (hs : ∀ f, M.mem f H → M.Map f D A) (ht : ∀ f, M.mem f H' ↔ M.Map f D' A) :
    ∃ t, M.Map t n H' ∧ ∀ i, M.mem i n → SeedPullFunc M p (M.app s i) (M.app t i) := by
  obtain ⟨t,tr⟩ := M.relate n H' (push s (M.env p))
    (fun q => ∃ f, M.atPair (q 2) (q 0) f ∧ SeedPullFunc M (q 3) f (q 1))
    (by unfold SeedPullFunc; sets16410)
  change M.Rel n H' t (fun i g => ∃ f, M.atPair s i f ∧ SeedPullFunc M p f g) at tr
  obtain ⟨w,tm,tv⟩ := select tr (by
    intro i ii
    obtain ⟨g,gm,pf⟩ := actual_seed_pull_function pm (hs _ (sm.2 _ ii).1)
    exact ⟨g,(ht _).mpr gm,_,(sm.2 _ ii).2,pf⟩)
  refine ⟨w,tm,?_⟩
  intro i ii
  obtain ⟨f,iff,read⟩ := tv _ ii
  rwa [← map_at sm iff] at read

theorem seed_pulled_tuple_transpose {n D D' A H H' X p s t W W' : M.obj}
    (pm : M.Map p D' D) (sm : M.Map s n H) (tm : M.Map t n H')
    (wm : M.Map W D X) (wm' : M.Map W' D' X) (code : codes M n A X)
    (hs : ∀ f, M.mem f H → M.Map f D A) (ht : ∀ g, M.mem g H' → M.Map g D' A)
    (pulled : ∀ i, M.mem i n → SeedPullFunc M p (M.app s i) (M.app t i))
    (w : ∀ d, M.mem d D → SeedTupleRead M s d (M.app W d))
    (w' : ∀ d, M.mem d D' → SeedTupleRead M t d (M.app W' d)) :
    ∀ x, M.mem x D' → M.app W' x = M.app W (M.app p x) := by
  intro x xd
  have dx := (pm.2 _ xd).1
  have um := (code _).mp (wm.2 _ dx).1
  have vm := (code _).mp (wm'.2 _ xd).1
  have values i (ii : M.mem i n) : M.app (M.app W' x) i = M.app (M.app W (M.app p x)) i := by
    rw [seed_tuple_read_at tm ht vm (w' _ xd) xd _ ii,seed_tuple_read_at sm hs um (w _ dx) dx _ ii]
    exact seed_pull_function_read pm (hs _ (sm.2 _ ii).1) (ht _ (tm.2 _ ii).1) (pulled _ ii) xd
  exact M.laws.ext _ _ (fun z => by
    constructor
    · intro h
      obtain ⟨i,ii,rfl⟩ := vm.1 _ h
      exact (values _ ii).symm ▸ (um.2 _ ii).2
    · intro h
      obtain ⟨i,ii,rfl⟩ := um.1 _ h
      exact (values _ ii) ▸ (vm.2 _ ii).2)

end IU13B2.Dyadic.InternalTree.Loom
