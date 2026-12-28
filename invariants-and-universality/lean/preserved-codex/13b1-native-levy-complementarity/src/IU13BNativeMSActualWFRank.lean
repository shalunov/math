import IU13BNativeMSTowerDescending
import RelayReachabilityClosureNative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_internal_wf_ordinal_rank {B R : M.obj}
    (wf : InternallyWellFounded M B R) :
    ∃ α f, M.Ordinal α ∧ M.Map f B α ∧
      ∀ x y, M.mem x B → M.mem y B → M.atPair R y x →
        M.mem (M.app f y) (M.app f x) := by
  classical
  obtain ⟨J,j⟩ := M.relate B B (M.env R)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change M.Rel B B J (fun x y => M.atPair R y x) at j
  obtain ⟨G,K,F,r,spec⟩ := rank_region_global M B M.empty M.empty J
  have all x (xb : M.mem x B) : M.mem x G := by
    by_contra out
    obtain ⟨D,d⟩ := M.cut B (M.env G) (fun s => ¬M.mem (s 0) (s 1)) (by sets16410)
    change ∀ y, M.mem y D ↔ M.mem y B ∧ ¬M.mem y G at d
    obtain ⟨y,hy,min⟩ := wf D (fun z zd => ((d _).mp zd).1) ⟨x,(d _).mpr ⟨xb,out⟩⟩
    obtain ⟨yb,yn⟩ := (d _).mp hy
    have children z (zb : M.mem z B) (yz : M.atPair J y z) : M.mem z G := by
      by_contra nz
      exact min _ ((d _).mpr ⟨zb,nz⟩) ((j.2 _ _ yb zb).mp yz)
    obtain ⟨a,ha⟩ := r.adjoin_owner yb (.inr (.inr ⟨M.laws.empty_spec _,children⟩))
    exact yn ((spec _).mpr (leastReachRank_exists ha))
  have eq : G = B := M.laws.ext _ _ (fun x => ⟨r.2.1 _,all _⟩)
  subst G
  have fm := r.2.2.1.map
  refine ⟨K,F,r.1,fm,fun x y xb yb yx => ?_⟩
  rcases r.2.2.2 _ _ (fm.2 _ xb).2 with base | ⟨base,_⟩ | ⟨_,p⟩
  · exact (M.laws.empty_spec _ base).elim
  · exact (M.laws.empty_spec _ base).elim
  · obtain ⟨_,_,a,ay,lt⟩ := p _ yb ((j.2 _ _ xb yb).mpr yx)
    exact (map_at fm ay).symm ▸ lt

end IU13B1.Large
