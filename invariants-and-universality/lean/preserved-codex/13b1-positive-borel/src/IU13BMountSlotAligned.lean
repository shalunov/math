import IU13BMountSlotMarks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


theorem Crossing.at_slots (c : Crossing e w u (M.succ p) (M.succ (M.succ k)) η ξ args σ f h)
    (sv : RuleSeven e) (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ p))
    (pw : M.mem p M.omega) (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
    (gm : M.Map g M.omega (M.app Tower α))
    (first : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats α) g (M.app e.payload w))
    (high : M.atPair e.atoms.high w p) (cap : M.atPair e.atoms.cap w p)
    (start : e.atoms.node w M.empty M.empty)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (here : e.atoms.node u s t) (indexed : Indexed M k h) :
    M.app h M.empty = M.app f M.empty ∧ M.app h (M.succ k) = M.app f p ∧
      ξ = M.succ (M.app f p) ∧ Current.NodeAt M k s t h := by
  obtain ⟨_,_,_,eq,top,found,empty,seen,hit⟩ :=
    c.marked sv wt ar pw at₀ da gm first high cap start kw sm tm here
  have last := found.height kw indexed top.1 c.hm hit
  have rank := (c.fixed_rank sv wt ar pw at₀ da gm first high cap).2.2
  have ht := Shows.occurs c.pr c.order (c.size _ (at_top M p)) (c.front _ (at_top M p))
  have big := (c.fixed_rank sv wt ar pw at₀ da gm first high cap).1.1
  exact ⟨seen.tree kw empty indexed (last.symm ▸ top.1),ht.height kw indexed big c.hm hit,rank,hit⟩

theorem crossing_anchored
    (c : Crossing e w u (M.succ (M.succ j)) (M.succ (M.succ (M.succ j))) (triple M νL) ξ args σ f h)
    (jw : M.mem j M.omega) (vm : M.Map V j Γ) (old : NativeRule6Tuple M Tree V j νL f)
    (delay : Current.Delay M D S Γ Tree) (indexed : Indexed M (M.succ j) h)
    (sm : M.Map s (M.succ j) M.two) (tm : M.Map t (M.succ j) M.omega)
    (ut : M.mem u e.atoms.types) (node : e.atoms.node u s t) :
    ξ = M.succ νL ∧ ∃ X, M.Map X (M.succ j) Γ ∧ M.sub V X ∧ M.mem (M.ordered (M.ordered s t) X) Tree ∧
      NativeRule6Tuple M Tree X (M.succ j) νL h ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree (M.succ j) X u νL := by
  have hold := carries jw vm c.fm old c.pr c.front c.order
  have v := hold.last
  have small : M.mem νL (M.app Tower ξ) := by
    have z := (c.am.2 _ (c.size _ (at_top M (M.succ j)))).1
    rwa [c.front _ (at_top _ _),map_at c.fm old.2.2] at z
  have vo := ord_mem a₀.ord (below_le a₀.ord a₀.anchor (at_top _ _))
  have ht := crossing_height (ordinal_le a₀.ord c.oldLevel) c.gap rfl
    (Rule5.ordinal_in_actual_rank a₀.ord a₀.lev c.nextLevel vo small)
  subst ξ
  have kw := M.laws.infinity.1.2 _ jw
  have top := last_level a₀.ord a₀.lev c.nextLevel
  have test := ((e.current kw sm tm c.nextLevel a₀.high c.hm c.nextTruth).mp node).2
  have endAt := v.height kw indexed vo c.hm test
  exact hold.restore delay jw vm kw indexed c.nextLevel c.hm (endAt.symm ▸ top)
    sm tm ut c.nextTruth node

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
