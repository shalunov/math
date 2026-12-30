import IU13BMountPolicyCapHeight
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

theorem read_height
    (tree : M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) S)
    (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M S V k α g)
    (o : M.Ordinal θ) (lev : levels M θ H) (ad : M.mem α θ)
    (smaller : M.mem η (M.succ α)) (m : M.Map h M.omega (M.app H η))
    (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app h i = M.app args (M.app σ i))
    (last : M.Ordinal (M.app h (M.succ k)))
    (cap : MaxOrdinal M (M.app H η) (M.succ (M.succ (M.app h (M.succ k))))) :
    let β := M.app h (M.succ k)
    M.mem β α ∧ η = M.succ (M.succ (M.succ β)) ∧ M.mem S (M.app H η) ∧
      M.app σ (M.succ k) = M.succ k ∧ M.app args (M.succ k) = β := by
  have lt : M.mem η θ := by
    rcases (M.mem_succ _ _).mp smaller with e|e
    · exact o.1 _ ad _ e
    exact e.symm ▸ ad
  have z : M.mem M.empty (M.succ k) := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 kw with e|e|e
    · exact e.symm ▸ at_top M k
    · exact below_top e
    exact (M.laws.empty_spec _ e).elim
  have ht := actual_height o lev (below_top lt) cap
  obtain ⟨i,ii,iz⟩ := p.2.2 _ (below_top z)
  have e := order _ ii
  rw [iz,front _ z,map_at gm tu.1] at e
  have sw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  have be := Rule5.ordinal_in_actual_rank o lev (below_top lt) last (m.2 _ (M.omega_ord.1 _ sw _ (at_top _ _))).1
  exact ⟨below_le (ord_mem o ad) smaller be,ht,e ▸ (m.2 _ (M.omega_ord.1 _ sw _ ii)).1,
    forced_last tree kw vm gm tu p front order last⟩

end Policies
end Arena
end IU13B1.Neeman
