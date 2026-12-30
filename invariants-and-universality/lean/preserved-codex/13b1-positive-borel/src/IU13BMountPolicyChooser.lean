import IU13BMountPolicyHistory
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
theorem Stable.choose :
    ∃ f, M.Map f (M.power M.omega) (M.power M.omega) ∧
      ∀ r, real M r → ∃ G p, Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧
        Current.Read M Clock p (M.app f r) r := by
  obtain ⟨C,rc⟩ := M.relate (M.power M.omega) (M.power M.omega)
    (push M.omega (push M.empty (push M.two (push Clock (push N (push L (push ii (push typ
      (push raw (push act (push start (M.env M.one))))))))))))
    (fun s => ∃ G p, Trace M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 12) G p ∧ Reads M (s 5) (s 13) p (s 1) (s 0))
    (by unfold Trace Reads Datum Half; sets16410)
  change M.Rel _ _ C (fun r l => ∃ G p,
    Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧ Reads M Clock M.one p l r) at rc
  obtain ⟨f,fm,w⟩ := select rc fun r rr => by
    obtain ⟨G,p,t,a⟩ := m₀.execute im legal r
    obtain ⟨l,u,rl,ru,read⟩ := Current.split m₀.clock t.2.1
    have eq : u = r := by
      apply M.laws.ext
      intro i
      have eq' (iw : M.mem i M.omega) := (read.2 _ iw).2.symm.trans (a _ iw)
      exact ⟨fun h => (eq' ((M.laws.power_spec _ _).mp ru _ h)).mp h,
        fun h => (eq' ((M.laws.power_spec _ _).mp rr _ h)).mpr h⟩
    exact ⟨l,rl,G,p,t,(reads_iff m₀.clock t.2.1).mpr (eq ▸ read)⟩
  refine ⟨f,fm,?_⟩
  intro r rr
  obtain ⟨G,p,t,a⟩ := w _ rr
  exact ⟨_,_,t,(reads_iff m₀.clock t.2.1).mp a⟩

end Policies
end Arena
end IU13B1.Neeman
