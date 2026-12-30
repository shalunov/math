import IU13BMountPolicyIndirect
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

theorem pair_not_transitive (x y : M.obj) : ¬ M.isTrans (M.ordered x y) := by
  intro h
  have a : M.mem (M.pair x x) (M.ordered x y) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have b : M.mem x (M.pair x x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  apply not_self M x
  rcases (M.laws.pair_spec _ _ _).mp (h _ a _ b) with e|e
  · exact (congrArg (M.mem x) e).mpr b
  exact (congrArg (M.mem x) e).mpr ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem prefix_not_ordinal
    (tree : M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) S)
    (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (gm : M.Map g M.omega U) (t : NativeRule6Tuple M S V k β g)
    (ik : M.mem i (M.succ k)) : ¬M.Ordinal (M.app g i) := by
  have iw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ ik
  rcases M.pred i iw with e|⟨j,_,rfl⟩
  · rw [e,map_at gm t.1]
    exact fun h => pair_not_transitive _ _ (h.2.1 _ tree)
  have jk : M.mem j k := by
    rcases (M.mem_succ _ _).mp ik with lt|e
    · exact M.omega_ord.2.1 _ kw _ lt _ (at_top _ _)
    exact e ▸ at_top _ _
  rw [map_at gm (t.2.1 _ _ jk (vm.2 _ jk).2)]
  exact fun h => pair_not_transitive _ _ h.1

theorem forced_last
    (tree : M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) S)
    (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (gm : M.Map g M.omega U) (t : NativeRule6Tuple M S V k β g)
    (s : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app oldArgs i = M.app args (M.app σ i))
    (last : M.Ordinal (M.app oldArgs (M.succ k))) :
    M.app σ (M.succ k) = M.succ k ∧ M.app args (M.succ k) = M.app oldArgs (M.succ k) := by
  have e := order _ (at_top _ _)
  rw [e] at last
  rcases (M.mem_succ _ _).mp (s.1.2 _ (at_top _ _)).1 with lt|fix
  · rw [front _ lt] at last
    exact (prefix_not_ordinal tree kw vm gm t lt last).elim
  rw [fix] at e
  exact ⟨fix,e.symm⟩

end Policies
end Arena
end IU13B1.Neeman
