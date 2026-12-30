import IU13BMountSlotTransfer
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


theorem unpack_row (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w q)
    (r : M.atPair e.realTable w (M.ordered η args)) :
    M.mem η (M.succ θ) ∧ ∃ g, M.Map g M.omega (M.app Tower η) ∧
      (∀ i, M.mem i q → M.app args i = M.app g i) ∧
      Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats η) g (M.app e.payload w) := by
  obtain ⟨_,_,_,_,_,_,g,_,eq,rk,wa,_,lg,py,st,gm,am,read,truth⟩ :=
    (e.real.2 _ _ wt (Scope.frozen_target e.real r)).mp r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
  obtain ⟨_,rank⟩ := a₀.lev.1
  have ht := (pair_domain a₀.satMap st).1
  obtain rfl := (map_at e.ar ar).symm.trans (map_at e.ar wa)
  rw [←map_at rank rk] at gm
  refine ⟨ht,g,gm,fun i hi => (map_at gm (read _ _ hi (am.2 _ hi).2)).symm,?_⟩
  rw [map_at e.lm lg,map_at e.pm py,map_at a₀.satMap st]
  exact truth

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
