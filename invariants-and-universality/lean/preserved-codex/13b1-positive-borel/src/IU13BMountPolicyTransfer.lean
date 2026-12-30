import IU13BMountPolicyStable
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

theorem Stable.lift {M' : ZFCModel.{0}} (ι : Inclusion M M') :
    Stable M' (ι.j Clock) (ι.j H) (ι.j N) (ι.j L) (ι.j Y) (ι.j I) (ι.j Z)
      (ι.j O) (ι.j raw) (ι.j A) (ι.j typ) (ι.j act) (ι.j start) := by
  have up : M'.Map (ι.j L) (ι.j H) M'.omega := ι.natural ▸ lift_map ι m₀.len
  have two := Current.two_check ι
  refine ⟨Current.clock_check ι m₀.clock,sub_image ι m₀.inside,(ι.mem _ _).mpr m₀.root,up,
    ?_,lift_product ι m₀.keys,lift_map ι m₀.posts,two ▸ lift_map ι m₀.actions,
    two ▸ lift_product ι m₀.inputs,lift_map ι m₀.advance,?_⟩
  · rw [lift_app ι m₀.len (m₀.inside _ m₀.root),m₀.zero,ι.zero]
  intro h y hn₀ yy₀ move
  obtain ⟨h,hn,rfl⟩ := (ι.members _ _).mp hn₀
  obtain ⟨y,yy,rfl⟩ := (ι.members _ _).mp yy₀
  have hh := m₀.inside _ hn
  have key := (m₀.keys _).mpr ⟨_,_,hh,yy,rfl⟩
  have z := (m₀.posts.2 _ key).1
  rw [←ι.ordered,lift_app ι m₀.posts key,lift_app ι m₀.len hh]
  intro _ x xb choose
  rw [← two] at xb
  obtain ⟨x,xm,rfl⟩ := (ι.members _ _).mp xb
  have cell := (m₀.inputs _).mpr ⟨_,_,z,xm,rfl⟩
  have act₀ : Half M Clock (M.app L h) → x = M.app act (M.app typ (M.ordered h y)) := by
    rintro ⟨i,w⟩
    apply ι.inj
    have e := choose ⟨_,(ι.graph _ _ _).mpr w⟩
    exact e.trans (lift_app ι m₀.actions z)
  obtain ⟨n,d⟩ := m₀.next h y hn yy ((ι.graph _ _ _).mp move) x xm act₀
  have next := (m₀.advance.2 _ cell).1
  rw [←ι.ordered,lift_app ι m₀.advance cell]
  exact ⟨(ι.mem _ _).mpr n,(lift_app ι m₀.len next).trans ((congrArg ι.j d).trans (ι.succ _))⟩

end Policies
end Arena
end IU13B1.Neeman
