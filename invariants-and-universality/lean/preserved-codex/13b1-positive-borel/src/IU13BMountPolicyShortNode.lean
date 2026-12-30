import IU13BMountPolicyRecoverTree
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

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ex : Expansion ι q enumE moveE indexE leadE) (t₀ : Track ι q moveE histE playE)
include ex t₀

open IU13B1.RankClock
variable {α β ν η θ σ d₁ d₂ ρ U₁ U₂ args oldArgs newArgs perm arity dom rank rel exceeds : M.obj}

omit ex in
theorem Ground.short_node (live : Current.Every 𝓔 (ι.j Γ) (ι.j S) playE labE)
    (pr : Previous ι q histE moveE j k t u w)
    (inc : Inaccessible M κ) (abc : Current.Alphabet M κ Γ)
    (delay : Current.Delay M D T Γ S)
    (o : M.Ordinal θ) (lev : levels M θ H)
    (lt : M.mem (M.succ (M.succ (M.succ β))) (M.succ θ))
    (hi : M.mem S (M.app H (M.succ (M.succ (M.succ β))))) :
    let U := M.app H (M.succ β)
    M.mem κ (M.succ β) ∧ M.mem S U ∧
    ∃ s t' v g, M.Map s (M.succ k) M.two ∧ 𝓔.sub (ι.j s) playE ∧
      M.Map t' (M.succ k) M.omega ∧ GStarPred M (M.succ k) k t' t ∧
      M.Map v (M.succ k) Γ ∧ 𝓔.sub (ι.j v) labE ∧ M.Map g M.omega U ∧
      NativeRule6Tuple M S v (M.succ k) β g ∧ Current.NodeAt M (M.succ k) s t' g ∧
      ∀ i, M.mem i M.omega → ¬M.mem i (M.succ (M.succ (M.succ k))) → M.atPair g i S := by
  have z := M.laws.infinity.1.1
  obtain ⟨r,rm,_⟩ := successor_word z (Calculus.empty_map M M.omega)
  obtain ⟨_,_,_,_,vm,_,hit⟩ := q.old_node t₀ live (M.laws.infinity.1.2 _ z) rm
  obtain ⟨bound,small⟩ := recover_tree inc abc delay hit vm o lev lt hi
  have cut := below_top (below_le o (below_top (below_le o lt (at_top _ _))) (at_top _ _))
  exact ⟨bound,small,q.current t₀ live pr (lev.trans o cut) small (lev.ordinals o cut _ (at_top _ _))⟩

end Policies
end Arena
end IU13B1.Neeman
