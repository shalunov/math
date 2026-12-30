import IU13BMountSlotSame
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

variable (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k))) (kw : M.mem k M.omega)
  (at₀ : M.mem α (M.succ θ)) (da : M.mem δ α)
  (gm : M.Map g M.omega (M.app Tower α))
  (first : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats α) g (M.app e.payload u))
  (bt : M.mem β (M.succ θ)) (db : M.mem δ β)
  (hm : M.Map h M.omega (M.app Tower β))
  (second : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats β) h (M.app e.payload u))
include ut ar kw at₀ da gm first bt db hm second

theorem indexed_transport (ind : Indexed M k g) : Indexed M k h := by
  have qw := M.laws.infinity.1.2 _ kw
  have stage {i j : M.obj} := same_slots (i:=i) (j:=j) ut ar qw at₀ da gm first bt db hm second
  refine indexed_of_chain kw hm ?_ ?_
  · intro zk
    have bound := below_top (Frame.succ_lt kw zk)
    exact (stage (fun Z _ z _ => Starts Z z) (starts_formula 0) bound bound).mp (ind _ zk)
  intro i ik
  have lt := M.omega_ord.2.1 _ kw _ ik _ (at_top M i)
  obtain ⟨v,x⟩ := ind _ lt
  obtain ⟨w,y⟩ := ind _ ik
  exact (stage (fun Z _ => Adjacent Z) (adjacent_formula 0 1) (below_top (Frame.succ_lt kw lt))
    (below_top (Frame.succ_lt kw ik))).mp ⟨i,v,w,x,y⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
