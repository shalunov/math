import IU13BMountPolicyBelowThree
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

theorem recover_tree (inc : Inaccessible M κ) (abc : Current.Alphabet M κ Γ)
    (delay : Current.Delay M D T Γ S)
    (hit : M.mem (M.ordered (M.ordered s t) V) S) (vm : M.Map V M.one Γ)
    (o : M.Ordinal θ) (lev : levels M θ H)
    (lt : M.mem (M.succ (M.succ (M.succ β))) (M.succ θ))
    (hi : M.mem S (M.app H (M.succ (M.succ (M.succ β))))) :
    M.mem κ (M.succ β) ∧ M.mem S (M.app H (M.succ β)) := by
  have t₂ := below_top (below_le o lt (at_top _ _))
  have t₁ := below_top (below_le o t₂ (at_top _ _))
  have t₀ := below_top (below_le o t₁ (at_top _ _))
  have ob := ordinal_le o t₀
  have z : M.mem M.empty M.two := (IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl)
  have sub : M.sub κ β := by
    intro a ak
    have letter := (abc _).mpr ⟨_,_,_,_,z,z,z,ak,rfl⟩
    obtain ⟨v,at₀,node⟩ := one_letter delay hit vm letter
    exact below_three o lev lt hi node at₀ (ord_mem inc.1.1 ak)
  have kk : M.mem κ (M.succ β) := by
    rcases ord_compare inc.1.1 ob with s' | h
    · exact (M.mem_succ _ _).mpr (.inr (M.laws.ext _ _ (fun a => ⟨sub a,s' a⟩)))
    exact below_top h
  refine ⟨kk,(lev.2 _ t₁ _).mpr ⟨κ,kk,?_⟩⟩
  obtain ⟨F,f⟩ := lev.restrict o (below_le o t₁ kk)
  rw [lev.agree f o (below_top (below_le o t₁ kk)) (at_top _ _)]
  exact tree_inside inc f abc delay

end Policies
end Arena
end IU13B1.Neeman
