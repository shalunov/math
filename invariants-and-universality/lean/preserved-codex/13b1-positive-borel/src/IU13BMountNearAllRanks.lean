import IU13BMountNearScreened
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


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

structure AllRanks (e : Equipped a₀ Tree Subtype High Cap) (L E : M.obj) : Prop where
  levelsTest : ∀ u, M.mem u L ↔ M.mem u e.atoms.elastic ∧ Everywhere e u
  slots : Stock e L E

theorem all_ranks (e : Equipped a₀ Tree Subtype High Cap) : ∃ L E, AllRanks e L E := by
  obtain ⟨L,row⟩ := screened e e.atoms.elastic
  obtain ⟨E,p⟩ := stock e L
  exact ⟨L,E,row,p⟩

variable (strong : AllRanks e L E)
include strong

theorem AllRanks.exact (m : M.mem u E) :
    M.mem u e.atoms.elastic ∧ Everywhere e u ∧ Placed e u := by
  obtain ⟨ul,_,pl⟩ := (strong.slots u).mp m
  obtain ⟨el,all⟩ := (strong.levelsTest u).mp ul
  exact ⟨el,all,pl⟩

theorem AllRanks.issue (wood : Woodin M δ) (bt : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (kw : M.mem k M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (vm : M.Map V k Γ) (tu : NativeRule6Tuple M Tree V k β g)
    (kept : ∀ i, M.mem i (M.succ k) → M.mem (M.app g i) (M.app Tower β)) (zd : M.mem z δ) :
    ∃ d u, M.mem z d ∧ M.mem d δ ∧ M.mem u e.atoms.types ∧ M.atPair e.atoms.domain u d ∧
      M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧ M.mem u E ∧
      Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) := by
  obtain ⟨d,u,lt,dd,_,ut,ud,ua,_,hit,el,all,_⟩ :=
    e.certified wood bt db (M.laws.infinity.1.2 _ kw) gm kept zd
  exact ⟨d,u,lt,dd,ut,ud,ua,(strong.slots _).mpr
    ⟨(strong.levelsTest _).mpr ⟨el,all⟩,ut,placed_of_tuple kw ua bt db gm vm tu hit⟩,hit⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
