import IU13BMountPolicyLower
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

def Perm (M : ZFCModel.{0}) (A p : M.obj) :=
  M.Map p A A ∧ M.InjOn p A ∧ M.Onto p A A

theorem carry_permutation (pr : Perm M A p) :
    ∃ r, Perm M (M.succ A) r ∧ M.sub p r ∧ M.app r A = A := by
  have s : M.sub A (M.succ A) := fun _ h => (M.mem_succ _ _).mpr (.inl h)
  have pm : M.Map p A (M.succ A) := ⟨pr.1.1,fun _ i => ⟨s _ (pr.1.2 _ i).1,(pr.1.2 _ i).2⟩⟩
  obtain ⟨r,m,b,c⟩ := levy_extend_domain pm s (at_top _ _)
  have top := map_at m (c _ (at_top _ _) (not_self M _))
  have e (i) (ia : M.mem i A) := map_at m (b _ (pm.2 _ ia).2)
  refine ⟨r,⟨m,?_,?_⟩,b,top⟩
  · intro i j ia ja eq
    rcases (M.mem_succ _ _).mp ia with u|ue <;> rcases (M.mem_succ _ _).mp ja with v|ve
    · exact pr.2.1 _ _ u v ((e i u).symm.trans (eq.trans (e j v)))
    · rw [ve,top,e _ u] at eq
      exact (not_self M A (eq ▸ (pr.1.2 _ u).1)).elim
    · rw [ue,top,e _ v] at eq
      exact (not_self M A (eq.symm ▸ (pr.1.2 _ v).1)).elim
    exact ue.trans ve.symm
  intro i ia
  rcases (M.mem_succ _ _).mp ia with u|rfl
  · obtain ⟨j,ja,rfl⟩ := pr.2.2 _ u
    exact ⟨j,s _ ja,e _ ja⟩
  exact ⟨_,at_top _ _,top⟩

theorem compose_permutation (a : Perm M A p) (b : Perm M A r) :
    ∃ t, Perm M A t ∧ ∀ i, M.mem i A → M.app t i = M.app r (M.app p i) := by
  obtain ⟨t,m,e⟩ := gstar_history_track a.1 b.1
  refine ⟨t,⟨m,?_,?_⟩,e⟩
  · intro x y hx hy eq
    rw [e _ hx,e _ hy] at eq
    exact a.2.1 _ _ hx hy (b.2.1 _ _ (a.1.2 _ hx).1 (a.1.2 _ hy).1 eq)
  intro y hy
  obtain ⟨j,hj,rfl⟩ := b.2.2 _ hy
  obtain ⟨i,hi,rfl⟩ := a.2.2 _ hj
  exact ⟨i,hi,e _ hi⟩

end Policies
end Arena
end IU13B1.Neeman
