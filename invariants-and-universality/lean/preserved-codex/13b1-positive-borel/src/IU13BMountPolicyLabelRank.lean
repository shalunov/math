import IU13BMountPolicyForcedLast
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

theorem labels_inside (inc : Inaccessible M κ) (lev : levels M κ H)
    (abc : Current.Alphabet M κ Γ) (kw : M.mem k M.omega) (vm : M.Map V k Γ) :
    M.mem V (M.app H κ) := by
  have omega := Rule5.rank_omega_mem inc lev
  have tr := lev.trans inc.1.1 (at_top _ _)
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have bt := tr _ omega _ tw
  have pair {x y : M.obj} := Rule5.rank_limit_closed_ordered (x := x) (y := y) lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
  have vv : M.Map V k (M.app H κ) := by
    refine ⟨vm.1,fun i ik => ⟨?_,(vm.2 i ik).2⟩⟩
    obtain ⟨l,r,e,z,l₂,r₂,e₂,zk,eq⟩ := (abc _).mp (vm.2 i ik).1
    rw [eq]
    exact pair (pair (tr _ bt _ l₂) (tr _ bt _ r₂))
      (pair (tr _ bt _ e₂) (lev.ordinals inc.1.1 (at_top _ _) _ zk))
  have kk := inc.1.1.1 _ inc.2.1 _ kw
  obtain ⟨B,bj,values⟩ := rank_map_image inc lev ⟨_,kk,M.refl_bound _⟩ vv
  exact Rule5.rank_map_mem inc lev (tr _ omega _ kw) bj
    ⟨vm.1,fun i ik => ⟨(values _).mpr ⟨i,ik,(vm.2 _ ik).2⟩,(vm.2 _ ik).2⟩⟩

theorem tree_inside (inc : Inaccessible M κ) (lev : levels M κ H)
    (abc : Current.Alphabet M κ Γ) (d : Current.Delay M D T Γ S) :
    M.sub S (M.app H κ) := by
  intro node hnode
  obtain ⟨k,s,t,v,rfl,kw,sm,tm,vm,_⟩ := (d _).mp hnode
  have omega := Rule5.rank_omega_mem inc lev
  have tr := lev.trans inc.1.1 (at_top _ _)
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have pair {x y : M.obj} := Rule5.rank_limit_closed_ordered (x := x) (y := y) lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
  have km := tr _ omega _ kw
  exact pair (pair (Rule5.rank_map_mem inc lev km (tr _ omega _ tw) sm)
    (Rule5.rank_map_mem inc lev km omega tm)) (labels_inside inc lev abc kw vm)

end Policies
end Arena
end IU13B1.Neeman
