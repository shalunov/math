import IU13BMountPolicyRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
variable (m₀ : Stable M Clock H N L Y I Z O raw A typ act start)
include m₀
variable (im : M.Map ii H Y) (legal : ∀ h, M.mem h H → M.atPair A h (M.app ii h))
include im

include legal

theorem Stable.execute (r : M.obj) :
    ∃ G p, Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧
      ∀ i, M.mem i M.omega → (M.app p (M.succ (M.app Clock i)) = M.one ↔ M.mem i r) := by
  obtain ⟨d,a,dm,am,w⟩ := m₀.step im legal r
  obtain ⟨G,gm,run⟩ := M.iterate am m₀.root
  have ord : ∀ i, M.mem i M.omega → ∀ h, M.atPair G i h → M.atPair L h i := by
    refine M.induct (push G (M.env L))
      (fun s => ∀ h, M.atPair (s 1) (s 0) h → M.atPair (s 2) h (s 0))
      (by sets16410) ?_ ?_
    · intro h gh
      change M.atPair G M.empty h at gh
      change M.atPair L h M.empty
      rw [←map_at gm gh,map_at gm run.1]
      exact m₀.zero ▸ (m₀.len.2 _ (m₀.inside _ m₀.root)).2
    intro i iw ih h gh
    obtain ⟨hn,hp⟩ := gm.2 _ iw
    have le : M.app L (M.app G i) = i := map_at m₀.len (ih _ hp)
    have e := (w _ hn).2.2.2
    rw [le] at e
    change M.atPair G (M.succ i) h at gh
    change M.atPair L h (M.succ i)
    rw [←map_at gm gh,M.run_eval am gm run i iw]
    exact e ▸ (m₀.len.2 _ (m₀.inside _ (am.2 _ hn).1)).2
  obtain ⟨p,pm,ev⟩ := gstar_history_track gm dm
  refine ⟨G,p,⟨gm,pm,run.1,?_⟩,?_⟩
  · intro i h gh
    obtain ⟨iw,hn⟩ := pair_domain gm gh
    have lp := ord _ iw _ gh
    have eh : M.app p i = M.app d h := (ev _ iw).trans (congrArg (M.app d) (map_at gm gh))
    have dp := (pm.2 _ iw).2
    rw [eh] at dp
    refine ⟨lp,_,_,_,_,_,(m₀.atPost im (m₀.inside _ hn)).2.1,dp,rfl,(w _ hn).2.2.1,
      rfl,run.2 _ _ _ _ gh (am.2 _ hn).2 rfl,?_⟩
    intro e
    rw [(w _ hn).1 (by rw [map_at m₀.len lp]; exact e)]
    exact (m₀.actions.2 _ (m₀.atPost im (m₀.inside _ hn)).1).2
  intro i iw
  have ow := M.laws.infinity.1.2 _ (m₀.clock.1.2 _ iw).1
  obtain ⟨hn,hp⟩ := gm.2 _ ow
  rw [ev _ ow]
  exact (w _ hn).2.1 _ iw (map_at m₀.len (ord _ ow _ hp))

end Policies
end Arena
end IU13B1.Neeman
