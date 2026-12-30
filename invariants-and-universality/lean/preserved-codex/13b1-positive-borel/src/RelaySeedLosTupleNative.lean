import RelaySeedLosBooleanNative
import RelayEmbeddingFunctionSpaceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def SeedTupleRead (M : ZFCModel.{0}) (S d u : M.obj) :=
  ∀ i x, M.atPair u i x ↔ ∃ f, M.atPair S i f ∧ M.atPair f d x

theorem intrinsic_seed_transpose_tuple {n S D H A X : M.obj}
    (s : M.Map S n H) (hs : ∀ f, M.mem f H → M.Map f D A) (code : codes M n A X) :
    ∃ U, M.Map U D X ∧ ∀ d, M.mem d D → SeedTupleRead M S d (M.app U d) := by
  have one (d : M.obj) (dd : M.mem d D) : ∃ u, M.mem u X ∧ SeedTupleRead M S d u := by
    obtain ⟨u,r⟩ := M.relate n A (push S (M.env d))
      (fun q => ∃ f, M.atPair (q 2) (q 0) f ∧ M.atPair f (q 3) (q 1)) (by sets16410)
    change M.Rel n A u (fun i x => ∃ f, M.atPair S i f ∧ M.atPair f d x) at r
    obtain ⟨m,ms⟩ := r.map (by
      intro i ii
      have fm := hs _ (s.2 _ ii).1
      refine ⟨_,(fm.2 _ dd).1,⟨_,(s.2 _ ii).2,(fm.2 _ dd).2⟩,?_⟩
      rintro x _ ⟨f,iff,df⟩
      rw [← map_at s iff] at df
      exact (map_at fm df).symm)
    let _ := ms
    refine ⟨u,(code _).mpr m,?_⟩
    intro i x
    constructor
    · intro ix
      obtain ⟨ii,xa⟩ := pair_domain m ix
      exact (r.2 _ _ ii xa).mp ix
    · rintro ⟨f,if',fx⟩
      obtain ⟨ii,fh⟩ := pair_domain s if'
      exact (r.2 _ _ ii (pair_domain (hs _ fh) fx).2).mpr ⟨f,if',fx⟩
  obtain ⟨U,v⟩ := M.relate D X (M.env S)
    (fun q => SeedTupleRead M (q 2) (q 0) (q 1)) (by unfold SeedTupleRead; sets16410)
  change M.Rel D X U (SeedTupleRead M S) at v
  refine ⟨U,v.map (by
    intro d dd
    obtain ⟨u,ux,ur⟩ := one _ dd
    refine ⟨u,ux,ur,?_⟩
    intro u' uu u'r
    have um := (code _).mp ux
    have um' := (code _).mp uu
    exact M.laws.ext _ _ (fun t => by
      constructor
      · intro tt
        obtain ⟨i,_,rfl⟩ := um'.1 _ tt
        exact (ur _ _).mpr ((u'r _ _).mp tt)
      · intro tt
        obtain ⟨i,_,rfl⟩ := um.1 _ tt
        exact (u'r _ _).mpr ((ur _ _).mp tt)))⟩

theorem intrinsic_seed_represent_target_tuple {n q H T t : M.obj}
    (qm : M.Map q H T) (onto : M.Onto q H T) (tm : M.Map t n T) :
    ∃ s, M.Map s n H ∧ ∀ i, M.mem i n → M.app t i = M.app q (M.app s i) := by
  obtain ⟨R,r⟩ := M.relate n H (push t (M.env q))
    (fun p => ∃ x, M.atPair (p 2) (p 0) x ∧ M.atPair (p 3) (p 1) x) (by sets16410)
  change M.Rel n H R (fun i f => ∃ x, M.atPair t i x ∧ M.atPair q f x) at r
  obtain ⟨s,sm,sr⟩ := select r (by
    intro i ii
    obtain ⟨f,fh,h⟩ := onto _ (tm.2 _ ii).1
    exact ⟨f,fh,_,(tm.2 _ ii).2,h ▸ (qm.2 _ fh).2⟩)
  refine ⟨s,sm,?_⟩
  intro i ii
  obtain ⟨x,ix,fx⟩ := sr _ ii
  exact (map_at tm ix).trans (map_at qm fx).symm

end IU13B2.Dyadic.InternalTree.Loom
