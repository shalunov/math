import IU13BMountPolicyMatching
import IU13BMountPolicyChooser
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
theorem Stable.causal :
    ∃ f, LeadCausal M f ∧ ∀ r, real M r →
      ∃ G p x, Trace M M.omega M.empty M.two Clock N L ii typ raw act start G p ∧
        Current.Read M Clock p (M.app f r) r ∧ real M x ∧
        OutputHistory M H M.two L ii typ raw start x p G := by
  obtain ⟨f,fm,trace⟩ := m₀.choose im legal
  refine ⟨f,⟨fm,?_⟩,?_⟩
  · intro i iw r s rr rs same
    obtain ⟨G,p,t,a⟩ := trace _ rr
    obtain ⟨E,u,w,d⟩ := trace _ rs
    have eq := m₀.matching im t w a d _ iw same
    rw [←(a.2 _ iw).1,←(d.2 _ iw).1,(m₀.even im t w iw eq).1]
  intro r rr
  obtain ⟨G,p,t,a⟩ := trace _ rr
  obtain ⟨x,xr,h⟩ := t.output m₀.inside m₀.len
  exact ⟨G,p,x,t,a,xr,h⟩

end Policies
end Arena
end IU13B1.Neeman
