import IU13BMountPolicyNice
import IU13BMountPolicyTransfer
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

structure Starts (M : ZFCModel.{0}) (H Y W A : M.obj) : Prop where
  bounded : M.sub Y W
  choices : ∀ h, M.mem h H → ∃ y, M.mem y Y ∧ M.atPair A h y
  target : ∀ h y, M.mem h H → M.mem y W → M.atPair A h y → M.mem y Y

theorem Starts.up {E : ZFCModel.{0}} (ι : Inclusion M E) (a : Starts M H Y W A) :
    Starts E (ι.j H) (ι.j Y) (ι.j W) (ι.j A) := by
  refine ⟨sub_image ι a.bounded,?_,?_⟩
  · intro h hh
    obtain ⟨v,vh,rfl⟩ := (ι.members _ _).mp hh
    obtain ⟨y,yv,legal⟩ := a.choices _ vh
    exact ⟨_,(ι.mem _ _).mpr yv,(ι.graph _ _ _).mpr legal⟩
  intro h y hv yw p
  obtain ⟨h,hh,rfl⟩ := (ι.members _ _).mp hv
  obtain ⟨y,yy,rfl⟩ := (ι.members _ _).mp yw
  exact (ι.mem _ _).mpr (a.target _ _ hh yy ((ι.graph _ _ _).mp p))

theorem Stable.nice (m₀ : Stable M Clock H N L Y I Z O raw A typ act start)
    (a : Starts M H Y W A) (fm : M.Map F M.omega W) (onto : M.Onto F M.omega W) :
    ∃ ii V f, Nice M Clock H N L Y I Z O raw A typ act start W F ii V f := by
  obtain ⟨V,ii,vm,im,t⟩ := legal_move_table (R := A) (X := H) fm
    (fun y yw => by
      obtain ⟨i,iw,rfl⟩ := onto _ yw
      exact ⟨i,iw,(fm.2 _ iw).2⟩)
    (fun h hh => by
      obtain ⟨y,ym,hy⟩ := a.choices _ hh
      exact ⟨y,a.bounded _ ym,hy⟩)
  have y : M.Map ii H Y := ⟨im.1,fun _ hh => ⟨a.target _ _ hh (im.2 _ hh).1 (t _ hh).2.2,(im.2 _ hh).2⟩⟩
  obtain ⟨f,causal,w⟩ := m₀.causal y (fun h hh => (t _ hh).2.2)
  exact ⟨ii,V,f,m₀,fm,vm,y,t,causal,w⟩

end Policies
end Arena
end IU13B1.Neeman
