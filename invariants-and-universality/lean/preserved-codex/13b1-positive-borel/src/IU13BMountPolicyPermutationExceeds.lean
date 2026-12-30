import IU13BMountPolicyReorder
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

open IU13B1.RankClock
variable {α β ν η θ σ d₁ d₂ ρ U₁ U₂ args oldArgs newArgs perm arity dom rank rel exceeds : M.obj}

theorem permuted_exceeds
    (table : M.Rel U₁ U₂ exceeds (NativeActualRankExceeds M arity dom rank rel))
    (uu : M.mem u U₁) (ww : M.mem w U₂)
    (ua : M.atPair arity u (M.succ (M.succ n))) (wa : M.atPair arity w (M.succ n))
    (ud : M.atPair dom u d₂) (wd : M.atPair dom w d₁) (lt : M.mem d₁ d₂)
    (on₀ : M.Ordinal ν) (oe : M.Ordinal η) (gap : M.mem (M.succ ν) η)
    (low : M.atPair rank ν U)
    (old : M.Map oldArgs (M.succ n) U)
    (new : M.Map newArgs (M.succ (M.succ n)) U)
    (p : Perm M (M.succ n) σ)
    (prior : ∀ i, M.mem i (M.succ n) → M.mem (M.app σ i) n →
      M.app oldArgs i = M.app newArgs (M.app σ i))
    (last : ∀ i, M.mem i (M.succ n) → M.app σ i = n →
      M.app oldArgs i = M.app newArgs (M.succ n))
    (oldTruth : M.atPair rel w (M.ordered η oldArgs))
    (newTruth : M.atPair rel u (M.ordered ν newArgs)) :
    M.atPair exceeds u w := by
  obtain ⟨base,P,bm,pp,sub,same⟩ := permuted_arguments old new p prior last
  apply (table.2 _ _ uu ww).mpr
  refine ⟨_,_,_,_,_,_,_,_,_,_,P,ua,wa,fun _ h => (M.mem_succ _ _).mpr (.inl h),ud,wd,lt,
    on₀,oe,⟨_,rfl,gap⟩,low,bm,old,new,pp.1,?_,?_,?_,?_,⟨_,rfl,oldTruth⟩,⟨_,rfl,newTruth⟩⟩
  · exact fun _ _ _ hi hj a b => pp.2.1 _ _ hi hj ((map_at pp.1 a).trans (map_at pp.1 b).symm)
  · intro x hx
    obtain ⟨i,ii,rfl⟩ := pp.2.2 _ hx
    exact ⟨i,ii,(pp.1.2 _ ii).2⟩
  · exact fun _ ii => ⟨_,(old.2 _ ii).2,sub _ (old.2 _ ii).2⟩
  intro i ii
  exact ⟨_,_,(pp.1.2 _ ii).2,(new.2 _ ii).2,(same _ ii).symm ▸ (bm.2 _ (pp.1.2 _ ii).1).2⟩

end Policies
end Arena
end IU13B1.Neeman
