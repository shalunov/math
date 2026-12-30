import IU13BMountPolicyAllLetters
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

theorem drop_one (o : M.Ordinal θ) (lev : levels M θ H)
    (lt : M.mem (M.succ β) (M.succ θ))
    (hi : M.mem A (M.app H (M.succ β))) : M.sub A (M.app H β) := by
  obtain ⟨b,h,s⟩ := (lev.2 _ lt _).mp hi
  rcases (M.mem_succ _ _).mp h with lt' | rfl
  · exact fun _ y => lev.mono o (below_top (below_le o lt (at_top _ _))) lt' _ (s _ y)
  exact s

theorem below_three (o : M.Ordinal θ) (lev : levels M θ H)
    (lt : M.mem (M.succ (M.succ (M.succ β))) (M.succ θ))
    (hi : M.mem S (M.app H (M.succ (M.succ (M.succ β)))))
    (node : M.mem (M.ordered x V) S) (at₀ : M.atPair V M.empty (M.ordered y (M.ordered z a)))
    (oa : M.Ordinal a) : M.mem a β := by
  have t₂ := below_top (below_le o lt (at_top _ _))
  have t₁ := below_top (below_le o t₂ (at_top _ _))
  have t₀ := below_top (below_le o t₁ (at_top _ _))
  have u := drop_one o lev lt hi _ node
  have v := drop_one o lev t₂ u (M.pair x V) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have p := drop_one o lev t₁ v V ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have tr := lev.trans o t₀
  have code := (Current.fields tr (tr _ p _ at₀)).2
  exact Rule5.ordinal_in_actual_rank o lev t₀ oa (Current.fields tr (Current.fields tr code).2).2

end Policies
end Arena
end IU13B1.Neeman
