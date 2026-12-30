import IU13BMountPolicyForceTree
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

theorem strict_tree {Sat C₀ B₀ mark : M.obj}
    (tree : M.mem (blank M) S)
    (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M S V k α g)
    (o : M.Ordinal θ) (lev : levels M θ H) (ad : M.mem α θ)
    (smaller : M.mem η (M.succ α)) (m : M.Map h M.omega (M.app H η))
    (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app h i = M.app args (M.app σ i))
    (last : M.Ordinal (M.app h (M.succ k)))
    (cap : MaxOrdinal M (M.app H η) (M.succ (M.succ (M.app h (M.succ k)))))
    (high : M.mem (M.app h M.empty) (M.app H (M.app h (M.succ k))))
    (truth : typeTruth M C₀ Sat h B₀)
    (actual : M.mem mark B₀)
    (reg : M.atPair Sat mark h ↔ Current.NodeAt M M.empty M.empty M.empty h) :
    let β := M.app h (M.succ k)
    M.mem β α ∧ η = M.succ (M.succ (M.succ β)) ∧ M.mem S (M.app H β) ∧
      M.app σ M.empty = M.empty ∧ M.app σ (M.succ k) = M.succ k ∧ M.app args (M.succ k) = β := by
  obtain ⟨decrease,height,_,top,l⟩ := read_height tree kw vm gm tu o lev ad smaller m p front order last cap
  obtain ⟨z,e⟩ := force_tree kw vm gm tu m p front order top (reg.mp ((truth _).mp actual).2)
  rw [e] at high
  exact ⟨decrease,height,high,z,top,l⟩

theorem stamped {Sat C₀ B₀ mark : M.obj}
    (tree : M.mem (blank M) S)
    (gm : M.Map g M.omega U) (first : M.atPair g M.empty S)
    (truth : typeTruth M C₀ Sat g B₀)
    (lang : M.mem mark C₀)
    (reg : M.atPair Sat mark g ↔ Current.NodeAt M M.empty M.empty M.empty g) :
    M.mem mark B₀ :=
  (truth _).mpr ⟨lang,reg.mpr ((blank_test gm).mpr (by rw [map_at gm first]; exact tree))⟩

end Policies
end Arena
end IU13B1.Neeman
