import IU13BMountPolicyRootMarker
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

theorem force_tree (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M S V k α g)
    (hm : M.Map h M.omega H) (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app h i = M.app args (M.app σ i))
    (top : M.app σ (M.succ k) = M.succ k)
    (node : Current.NodeAt M M.empty M.empty M.empty h) :
    M.app σ M.empty = M.empty ∧ M.app h M.empty = S := by
  have z : M.mem M.empty (M.succ k) := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 kw with e|e|e
    · exact e.symm ▸ at_top M k
    · exact below_top e
    exact (M.laws.empty_spec _ e).elim
  have je : M.mem (M.app σ M.empty) (M.succ k) := by
    rcases (M.mem_succ _ _).mp (p.1.2 _ (below_top z)).1 with h|e
    · exact h
    have eq := p.2.1 _ _ (below_top z) (at_top _ _) (e.trans top.symm)
    exact (not_self M (M.succ k) (eq ▸ z)).elim
  have eh := (order _ (below_top z)).trans (front _ je)
  have mark := (blank_test hm).mp node
  rw [eh] at mark
  have jw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ je
  rcases M.pred _ jw with e|⟨i,iw,e⟩
  · exact ⟨e,eh.trans (by rw [e,map_at gm tu.1])⟩
  rw [e] at je mark
  have ik : M.mem i k := by
    rcases (M.mem_succ _ _).mp je with a|a
    · exact M.omega_ord.2.1 _ kw _ a _ (at_top _ _)
    exact a ▸ at_top _ _
  rw [map_at gm (tu.2.1 _ _ ik (vm.2 _ ik).2)] at mark
  exact (no_indexed_blank iw mark).elim

end Policies
end Arena
end IU13B1.Neeman
