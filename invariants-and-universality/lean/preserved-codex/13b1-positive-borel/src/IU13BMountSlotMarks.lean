import IU13BMountSlotSqueeze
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


theorem Crossing.marked (c : Crossing e w u (M.succ p) (M.succ (M.succ k)) η ξ args σ f h)
    (sv : RuleSeven e) (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ p))
    (pw : M.mem p M.omega) (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
    (gm : M.Map g M.omega (M.app Tower α))
    (first : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats α) g (M.app e.payload w))
    (high : M.atPair e.atoms.high w p) (cap : M.atPair e.atoms.cap w p)
    (start : e.atoms.node w M.empty M.empty)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (here : e.atoms.node u s t) :
    ∃ β, M.mem δ β ∧ η = triple M β ∧ ξ = M.succ β ∧
      MaxOrdinal M (M.app Tower ξ) β ∧ Shows M k h β ∧
      M.mem (Policies.blank M) (M.app f M.empty) ∧ Shows M k h (M.app f M.empty) ∧
      Current.NodeAt M k s t h := by
  obtain ⟨big,rfl,rfl⟩ := c.fixed_rank sv wt ar pw at₀ da gm first high cap
  have old := ((e.current M.laws.infinity.1.1 (Calculus.empty_map M M.two)
    (Calculus.empty_map M M.omega) c.oldLevel (below_top (below_top big.2.1))
    c.fm c.oldTruth).mp start).2
  have holds (i) (hi : M.mem i (M.succ p)) :=
    Shows.occurs c.pr c.order (c.size _ hi) (c.front _ hi)
  exact ⟨_,big.2.1,rfl,rfl,last_level a₀.ord a₀.lev c.nextLevel,
    holds _ (at_top _ _),(blank_test c.fm).mp old,holds _ (zero_successor pw),
    ((e.current kw sm tm c.nextLevel big.2.1 c.hm c.nextTruth).mp here).2⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
