import IU13BMountSlotCross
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


theorem crossing_height (o : M.Ordinal η)
    (gap : M.mem (M.succ ξ) η) (eq : η = triple M β) (lt : M.mem β ξ) :
    ξ = M.succ β := by
  subst η
  have od := ord_mem o (at_top M (M.succ (M.succ β)))
  have le := below_le od gap (at_top _ _)
  rcases (M.mem_succ _ _).mp le with h|h
  · exact (not_self M β (below_le (ord_mem od (below_top (at_top M β))) h lt)).elim
  exact h

theorem Crossing.fixed_rank (c : Crossing e w u (M.succ p) q η ξ args σ f h)
    (sv : RuleSeven e) (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ p))
    (pw : M.mem p M.omega) (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
    (gm : M.Map g M.omega (M.app Tower α))
    (first : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats α) g (M.app e.payload w))
    (high : M.atPair e.atoms.high w p) (cap : M.atPair e.atoms.cap w p) :
    Tall M (M.app Tower η) δ (M.app f M.empty) (M.app f p) ∧
      η = triple M (M.app f p) ∧ ξ = M.succ (M.app f p) := by
  obtain ⟨big,eq⟩ := high_transfer sv wt ar pw at₀ da gm first high cap c.oldLevel c.fm c.oldTruth
  have point := at_top M p
  have old := (c.am.2 _ (c.size _ point)).1
  rw [c.front _ point] at old
  have lt := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev c.nextLevel big.1 old
  exact ⟨big,eq,crossing_height (ordinal_le a₀.ord c.oldLevel)
    c.gap eq lt⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
