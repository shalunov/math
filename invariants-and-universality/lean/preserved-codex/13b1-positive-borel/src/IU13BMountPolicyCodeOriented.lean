import IU13BMountPolicyCodeSelection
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

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise
open Current
/-- Retain the actual boards and the two different delays as well as
complementarity. In particular, the empty node and the one-letter test
apply to those very trees. -/
theorem retained (src : Signed M δ κ V Clock B)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock) (abc : Alphabet M κ Γ) :
    ∃ Z Y D O X N, Dual M δ κ Clock Γ B Z Y ∧
      Delay M D X Γ Z ∧ Delay M O N Γ Y ∧ Advance M D ∧ Stay M O := by
  obtain ⟨π,U,L,grid,⟨_,_,left⟩,⟨_,_,right⟩,sgn,cov,_⟩ := src
  obtain ⟨⟨O,stay⟩,D,adv⟩ := offsets M
  obtain ⟨X,bx,xx⟩ := Current.board left grid clk abc
  obtain ⟨N,bn,nn⟩ := Current.board right grid clk abc
  obtain ⟨Z,z⟩ := delay M D X Γ
  obtain ⟨Y,y⟩ := delay M O N Γ
  refine ⟨Z,Y,D,O,X,N,⟨π,U,L,grid,sgn,⟨clk,abc,fun _ r => bx.lead clk z adv r.2,
    bn.follow clk y stay⟩,?_,cov⟩,z,y,adv,stay⟩
  intro E ι
  have c := clock_check ι clk
  refine ⟨c,alphabet_check ι abc,fun _ r => (xx ι).lead c (delay_check ι adv.1 z)
    ⟨offset_check ι adv.1,?_⟩ r.2,(nn ι).follow c (delay_check ι stay.1 y) ⟨offset_check ι stay.1,?_⟩⟩
  · intro n nw
    obtain ⟨i,iw,rfl⟩ := nat_down ι nw
    rw [lift_app ι adv.1.1 iw,adv.2 _ iw,ι.succ]
  intro n nw
  obtain ⟨i,iw,rfl⟩ := nat_down ι nw
  rw [lift_app ι stay.1.1 iw,stay.2 _ iw]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
