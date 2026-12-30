import IU13BMountPolicyPermutation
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

theorem permuted_arguments
    (old : M.Map oldArgs (M.succ n) U)
    (new : M.Map newArgs (M.succ (M.succ n)) U)
    (p : Perm M (M.succ n) σ)
    (prior : ∀ i, M.mem i (M.succ n) → M.mem (M.app σ i) n →
      M.app oldArgs i = M.app newArgs (M.app σ i))
    (last : ∀ i, M.mem i (M.succ n) → M.app σ i = n →
      M.app oldArgs i = M.app newArgs (M.succ n)) :
    ∃ base P, M.Map base (M.succ (M.succ n)) U ∧ Perm M (M.succ (M.succ n)) P ∧
      M.sub oldArgs base ∧ ∀ i, M.mem i (M.succ (M.succ n)) →
        M.app newArgs i = M.app base (M.app P i) := by
  obtain ⟨p₁,pm,sub,_⟩ := carry_permutation p
  obtain ⟨s,m,inj,onto,top,_,fix⟩ := native_rule6_tail_permutation (V := M) n
  obtain ⟨t,r,e⟩ := compose_permutation pm (show Perm M _ s from ⟨m,inj,onto⟩)
  obtain ⟨base,bm,b⟩ := gstar_history_track r.1 new
  obtain ⟨P,x,y,z,inv⟩ := IU16410.ZFCModel.inverse r.1 r.2.1 r.2.2
  refine ⟨base,P,bm,⟨x,y,z⟩,?_,?_⟩
  · intro a h
    obtain ⟨i,ii,rfl⟩ := old.1 _ h
    have iq : M.mem i (M.succ (M.succ n)) := (M.mem_succ _ _).mpr (.inl ii)
    have eq := b _ iq
    rw [e _ iq,map_at pm.1 (sub _ (p.1.2 _ ii).2)] at eq
    rcases (M.mem_succ _ _).mp (p.1.2 _ ii).1 with lt|lt
    · rw [map_at m (fix _ lt),←prior _ ii lt] at eq
      exact eq ▸ (bm.2 _ iq).2
    rw [lt,map_at m top,←last _ ii lt] at eq
    exact eq ▸ (bm.2 _ iq).2
  intro i iq
  obtain ⟨j,jq,rfl⟩ := r.2.2 _ iq
  rw [inv _ jq,b _ jq]

end Policies
end Arena
end IU13B1.Neeman
