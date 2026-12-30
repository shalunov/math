import IU13BMountPolicyPermutationExceeds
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

theorem crossing_permutation
    (table : M.Rel U₁ U₂ exceeds (NativeActualRankExceeds M arity dom rank rel))
    (uu : M.mem u U₁) (ww : M.mem w U₂)
    (ua : M.atPair arity u (M.succ (M.succ (M.succ k)))) (wa : M.atPair arity w (M.succ (M.succ k)))
    (ud : M.atPair dom u d₂) (wd : M.atPair dom w d₁) (lt : M.mem d₁ d₂)
    (on₀ : M.Ordinal ν) (oe : M.Ordinal η) (gap : M.mem (M.succ ν) η)
    (low : M.atPair rank ν U)
    (old : M.Map oldArgs (M.succ (M.succ k)) H)
    (new : M.Map newArgs (M.succ (M.succ (M.succ k))) U)
    (p : Perm M (M.succ (M.succ k)) σ)
    (kw : M.mem k M.omega) (vm : M.Map V (M.succ k) Γ)
    (gm : M.Map g M.omega H) (hm : M.Map h M.omega U)
    (priorTuple : NativeRule6Tuple M S V k β g) (next : NativeRule6Tuple M S V (M.succ k) β h)
    (shift : ∀ i, M.mem i (M.succ (M.succ k)) → M.app oldArgs i = M.app g (M.app σ i))
    (actual : ∀ i, M.mem i (M.succ (M.succ (M.succ k))) → M.app newArgs i = M.app h i)
    (oldTruth : M.atPair rel w (M.ordered η oldArgs))
    (newTruth : M.atPair rel u (M.ordered ν newArgs)) :
    M.atPair exceeds u w := by
  obtain ⟨early,_,last⟩ := native_rule6_tuple_alignment kw vm gm hm priorTuple next
  have prior i (ii : M.mem i (M.succ (M.succ k))) (dd : M.mem (M.app σ i) (M.succ k)) :
      M.app oldArgs i = M.app newArgs (M.app σ i) := by
    rw [shift _ ii,early _ dd,actual _ (below_top (p.1.2 _ ii).1)]
  have tail' i (ii : M.mem i (M.succ (M.succ k))) (dd : M.app σ i = M.succ k) :
      M.app oldArgs i = M.app newArgs (M.succ (M.succ k)) := by
    rw [shift _ ii,dd,last,actual _ (at_top _ _)]
  have bounded : M.Map oldArgs (M.succ (M.succ k)) U := by
    refine ⟨old.1,fun i ii => ⟨?_,(old.2 _ ii).2⟩⟩
    rcases (M.mem_succ _ _).mp (p.1.2 _ ii).1 with a|a
    · rw [prior _ ii a]
      exact (new.2 _ (below_top (p.1.2 _ ii).1)).1
    rw [tail' _ ii a]
    exact (new.2 _ (at_top _ _)).1
  exact permuted_exceeds table uu ww ua wa ud wd lt on₀ oe gap low bounded new p
    prior tail' oldTruth newTruth

end Policies
end Arena
end IU13B1.Neeman
