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
variable (τ : Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p)
include τ

theorem Stable.eval (iw : M.mem i M.omega) :
    M.app L (M.app G i) = i ∧
    M.app G (M.succ i) = M.app raw (M.ordered (post M ii typ (M.app G i)) (M.app p i)) ∧
    (Half M Clock i → M.app p i = M.app act (post M ii typ (M.app G i))) := by
  obtain ⟨hn,hp⟩ := τ.1.2 _ iw
  obtain ⟨ln,z,x,y,k,m,v,px,rfl,ar,rfl,gy,req⟩ := τ.2.2.2 _ _ hp
  obtain rfl := (m₀.atPost im (m₀.inside _ hn)).2.2 _ v
  obtain rfl := map_at τ.2.1 px
  exact ⟨map_at m₀.len ln,(map_at τ.1 gy).trans (map_at m₀.advance ar).symm,
    fun e => (map_at m₀.actions (req e)).symm⟩

omit m₀ im in
theorem Trace.output (sub : M.sub N H) (lm : M.Map L H M.omega) :
    ∃ x, real M x ∧ OutputHistory M H M.two L ii typ raw start x p G := by
  obtain ⟨x,hx⟩ := M.cut M.omega (push p (M.env M.one))
    (fun s => M.atPair (s 1) (s 0) (s 2)) (by sets16410)
  refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ m => ((hx _).mp m).1),τ.2.1,
    ⟨τ.1.1,fun _ iw => ⟨sub _ (τ.1.2 _ iw).1,(τ.1.2 _ iw).2⟩⟩,map_at τ.1 τ.2.2.1,?_⟩
  intro i iw
  have bit : M.app p i = M.one ↔ M.mem i x :=
    (Current.one_at τ.2.1 iw).symm.trans ((and_iff_right iw).symm.trans (hx _).symm)
  obtain ⟨ln,z,b,y,k,m,⟨u,a,ip,rfl,tz⟩,pb,rfl,ar,rfl,gy,_⟩ := τ.2.2.2 _ _ (τ.1.2 _ iw).2
  refine ⟨?_,bit,map_at lm ln,?_⟩
  · rw [←bit]
    rcases (IU11121.Forcing.two_iff M.laws _).mp (τ.2.1.2 _ iw).1 with e|e
    · rw [e]
      exact iff_of_true rfl (Ne.symm (IU11121.Forcing.one_ne M.laws))
    rw [e]
    exact iff_of_false (IU11121.Forcing.one_ne M.laws) (fun ne => ne rfl)
  rw [map_at τ.1 gy]
  exact ⟨_,_,_,_,_,_,ln,ip,rfl,tz,pb,rfl,ar⟩

end Policies
end Arena
end IU13B1.Neeman
