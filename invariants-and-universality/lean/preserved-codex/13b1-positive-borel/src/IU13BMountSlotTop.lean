import IU13BMountSlotTransport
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

open Rule5.Frame.Uniform
variable {g' : M.obj}

variable (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ q)) (qw : M.mem q M.omega)
  (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
  (gm : M.Map g M.omega (M.app Tower α))
  (first : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats α) g (M.app e.payload u))
  (bt : M.mem β (M.succ θ)) (db : M.mem δ β)
  (hm : M.Map h M.omega (M.app Tower β))
  (second : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats β) h (M.app e.payload u))
include ut ar qw at₀ da gm first bt db hm second

theorem last_transport (top : MaxOrdinal M (M.app Tower α) (M.app g q)) :
    MaxOrdinal M (M.app Tower β) (M.app h q) := by
  have read := same_slots ut ar qw at₀ da gm first bt db hm second
    (fun Z U z _ => Z.Ordinal z ∧ ∀ y, Z.mem y U → Z.Ordinal y → ¬Z.mem z y)
    (Scope.ciAnd (ordinal_code 0) (Scope.ciAll (Scope.ciImp (ordinal_code 0)
      (Scope.ciNot (Scope.ciMem 1 0))))) (at_top M q) (at_top M q)
  have init : ∀ y, M.mem y (M.app Tower α) → M.Ordinal y → ¬M.mem (M.app g q) y := by
    intro y ym yo lt
    rcases top.2.2 y ym yo with rfl|gt
    · exact not_self M _ lt
    exact not_self M _ (yo.1 _ lt _ gt)
  obtain ⟨o,notHigher⟩ := read.mp ⟨top.1,init⟩
  have bound := (hm.2 _ qw).1
  have here := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev bt o bound
  refine ⟨o,bound,?_⟩
  intro y ym yo
  have hy := Rule5.ordinal_in_actual_rank a₀.ord a₀.lev bt yo ym
  exact ((ordinal_le a₀.ord bt).2.2 _ _ hy here).imp_right (fun a => a.resolve_right (notHigher _ ym yo))

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
