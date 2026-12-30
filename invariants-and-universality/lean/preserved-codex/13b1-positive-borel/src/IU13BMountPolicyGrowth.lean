import IU13BMountPolicyRising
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

theorem Stable.growth {M' : ZFCModel.{0}} (ι : Inclusion M M')
    (a₀ : Rising M δ D H N L Y raw A typ) :
    Rising M' (ι.j δ) (ι.j D) (ι.j H) (ι.j N) (ι.j L) (ι.j Y) (ι.j raw) (ι.j A) (ι.j typ) := by
  refine ⟨lift_map ι a₀.doms,?_⟩
  intro h y x h' y' hn yy move xb hh' yy' second edge pos
  rw [← Current.two_check ι] at xb
  obtain ⟨a,an,rfl⟩ := (ι.members _ _).mp hn
  obtain ⟨b,by₀,rfl⟩ := (ι.members _ _).mp yy
  obtain ⟨c,cb,rfl⟩ := (ι.members _ _).mp xb
  obtain ⟨v,vh,rfl⟩ := (ι.members _ _).mp hh'
  obtain ⟨w,wy,rfl⟩ := (ι.members _ _).mp yy'
  have k := (m₀.keys _).mpr ⟨_,_,m₀.inside _ an,by₀,rfl⟩
  rw [←ι.ordered,lift_app ι m₀.posts k,←ι.ordered] at edge
  rw [lift_app ι m₀.len vh] at pos
  rw [lift_app ι a₀.doms by₀,lift_app ι a₀.doms wy]
  exact (ι.mem _ _).mpr (a₀.higher _ _ _ _ _ an by₀ ((ι.graph _ _ _).mp move)
    cb vh wy ((ι.graph _ _ _).mp second) ((ι.graph _ _ _).mp edge)
    (fun e => pos ((congrArg ι.j e).trans ι.zero)))

end Policies
end Arena
end IU13B1.Neeman
