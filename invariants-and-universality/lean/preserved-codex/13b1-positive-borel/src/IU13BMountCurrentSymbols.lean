import IU13BMountCurrentWindow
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

variable {z' a' x' g' : M.obj}

theorem Digit.restrict (u : Digit M M.one w i z a x g)
    (gm : M.Map g M.omega δ) (gg : M.Map g' n δ) (gs : M.sub g' g)
    (zb : BitsAt M z n z') (ab : BitsAt M a n a') (xb : BitsAt M x n x')
    (hi : M.mem i n) : Digit M M.one w i z' a' x' g' := by
  obtain ⟨b,c,e,β,v,bz,ca,ex,gb⟩ := u
  refine ⟨_,_,_,_,v,bz.trans (zb.2 _ hi).symm,ca.trans (ab.2 _ hi).symm,
    ex.trans (xb.2 _ hi).symm,?_⟩
  rw [← map_at gm gb,map_at gm (gs _ (gg.2 _ hi).2)]
  exact (gg.2 _ hi).2

theorem Spells.recover (u : Spells M Γ f z a x g)
    (nw : M.mem n M.omega) (zn : M.sub z' n) (an : M.sub a' n) (xn : M.sub x' n)
    (gg : M.Map g' n δ) (digits : ∀ i, M.mem i n →
      ∃ w, M.atPair f i w ∧ Digit M M.one w i z' a' x' g') :
    BitsAt M z n z' ∧ BitsAt M a n a' ∧ BitsAt M x n x' ∧ M.sub g' g := by
  have local_read i (hi : M.mem i n) :
      (M.mem i z' ↔ M.mem i z) ∧ (M.mem i a' ↔ M.mem i a) ∧
      (M.mem i x' ↔ M.mem i x) ∧ M.atPair g i (M.app g' i) := by
    obtain ⟨w,fw,b,c,e,β,l,bz,ca,ex,ig⟩ := digits i hi
    obtain ⟨b₀,c₀,e₀,β₀,r,bz₀,ca₀,ex₀,ig₀⟩ := u.2 _ (M.omega_ord.1 _ nw _ hi)
    rw [map_at u.1 fw] at r
    obtain ⟨rfl,rfl,rfl,rfl⟩ := l.unique r
    exact ⟨bz.symm.trans bz₀,ca.symm.trans ca₀,ex.symm.trans ex₀,by rwa [map_at gg ig]⟩
  refine ⟨⟨zn,fun _ h => (local_read _ h).1⟩,⟨an,fun _ h => (local_read _ h).2.1⟩,
    ⟨xn,fun _ h => (local_read _ h).2.2.1⟩,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := gg.1 _ hp
  exact (local_read _ hi).2.2.2
end Current
end Arena
end IU13B1.Neeman
