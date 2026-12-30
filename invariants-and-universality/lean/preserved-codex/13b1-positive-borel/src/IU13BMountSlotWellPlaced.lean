import IU13BMountSlotTop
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


def Placed (e : Equipped a₀ Tree Subtype High Cap) (u : M.obj) :=
  ∃ k β g, M.mem k M.omega ∧ M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧
    M.mem (M.succ β) (M.succ θ) ∧ M.mem δ β ∧ M.Map g M.omega (M.app Tower (M.succ β)) ∧
    Indexed M k g ∧ M.app g (M.succ k) = β ∧
    Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u)

theorem placed_of_tuple
    (kw : M.mem k M.omega) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β))) (vm : M.Map V k Γ)
    (old : NativeRule6Tuple M Tree V k β g)
    (at₀ : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u)) :
    Placed e u :=
  ⟨k,β,g,kw,ar,bt,db,gm,fun i ik => ⟨_,map_at gm (old.2.1 i _ ik (vm.2 i ik).2)⟩,
    map_at gm old.2.2,at₀⟩

theorem Placed.reread (placed : Placed e u)
    (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (kw : M.mem k M.omega)
    (ht : M.mem η (M.succ θ)) (dh : M.mem δ η)
    (hm : M.Map h M.omega (M.app Tower η))
    (truth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) h (M.app e.payload u)) :
    Indexed M k h ∧ MaxOrdinal M (M.app Tower η) (M.app h (M.succ k)) := by
  obtain ⟨l,β,g,lw,la,bt,db,gm,ind,last,old⟩ := placed
  have arity := (map_at e.ar la).symm.trans (map_at e.ar ar)
  have sw := M.laws.infinity.1.2
  have eq := M.succ_inj lw kw (M.succ_inj (sw _ lw) (sw _ kw) arity)
  subst l
  exact ⟨indexed_transport ut ar kw bt (below_top db) gm old ht dh hm truth ind,
    last_transport ut ar (sw _ kw) bt (below_top db) gm old ht dh hm truth
      (by rw [last]; exact last_level a₀.ord a₀.lev bt)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
