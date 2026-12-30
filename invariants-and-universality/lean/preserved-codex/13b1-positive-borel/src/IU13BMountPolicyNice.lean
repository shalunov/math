import IU13BMountPolicyCausal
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

theorem same_play (clk : GStarBinaryClock M Clock) (u : Current.Read M Clock p l r)
    (v : Current.Read M Clock p' l r) : p = p' := by
  apply M.map_ext u.1 v.1
  intro k kw
  have iff1 : M.app p k = M.one ↔ M.app p' k = M.one := by
    obtain ⟨i,iw,rfl|rfl⟩ := clk.2.2.2.2 _ kw
    · exact (u.2 _ iw).1.trans (v.2 _ iw).1.symm
    exact (u.2 _ iw).2.trans (v.2 _ iw).2.symm
  rcases (IU11121.Forcing.two_iff M.laws _).mp (u.1.2 _ kw).1 with e|e
  · rcases (IU11121.Forcing.two_iff M.laws _).mp (v.1.2 _ kw).1 with b|b
    · exact e.trans b.symm
    exact (iff1.mpr b).trans b.symm
  exact e.trans (iff1.mp e).symm

structure Nice (M : ZFCModel.{0})
    (Clock H N L Y I Z O raw A typ act start W F ii V f : M.obj) : Prop where
  policy : Stable M Clock H N L Y I Z O raw A typ act start
  offers : M.Map F M.omega W
  indexes : M.Map V H M.omega
  responses : M.Map ii H Y
  first : ∀ h, M.mem h H → LeastLegal M A F h (M.app V h) ∧
    M.app ii h = M.app F (M.app V h) ∧ M.atPair A h (M.app ii h)
  strategy : LeadCausal M f
  expanded : ∀ r, real M r → ∃ G p x,
    Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧
    Current.Read M Clock p (M.app f r) r ∧ real M x ∧ OutputHistory M H M.two L ii typ raw start x p G

theorem Nice.for_live (a : Nice M Clock H N L Y I Z O raw A typ act start W F ii V f)
    (live : Current.Live M Clock Γ S f) :
    ∃ G p x u, Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧
      real M x ∧ OutputHistory M H M.two L ii typ raw start x p G ∧ Current.Every M Γ S p u := by
  obtain ⟨r,rr,q,u,read,e⟩ := live
  obtain ⟨G,p,x,t,rp,xr,h⟩ := a.expanded _ rr
  obtain rfl := same_play a.policy.clock read rp
  exact ⟨_,_,_,_,t,xr,h,e⟩

end Policies
end Arena
end IU13B1.Neeman
