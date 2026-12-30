import IU13BMountWitnessAttach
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

variable {νH X v Γ ρ : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}

theorem linked (cmp : OddComparison e νH k X s t u d x τ w g h)
    (link : Attached e)
    (kw : M.mem k M.omega)
    (ut : M.mem u e.atoms.types)
    (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (full : AcrossRanks a₀ (M.succ k) p query)
    (ok : WitnessedReply e u d x k p v) :
    M.atPair e.atoms.subtype v u := by
  obtain ⟨vt,sm,ar,mem,_⟩ := ok
  obtain ⟨hit,free⟩ := (cmp.cut _).mp mem
  exact (link _ _ vt ut).mpr ⟨_,_,_,_,kw,ua,ar,ud,(e.dm.2 _ vt).2,sm,full,hit,free⟩

theorem valid_link (link : Attached e)
    (ut : M.mem u e.atoms.types) (vt : M.mem v e.atoms.types)
    (hit : M.atPair e.atoms.subtype v u) :
    Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity v u := by
  obtain ⟨k,d,τ,p,kw,ua,_,_,_,_,ac,hp,_⟩ := (link _ _ vt ut).mp hit
  have pair := Rule5.rank_limit_closed_ordered a₀.stages a₀.inc.1.1
    (Rule5.inaccessible_no_last_rank a₀.inc) (key_small a₀ (M.laws.infinity.1.2 _ kw)) (e.sub _ vt)
  exact forces e kw vt ua hp pair ac

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
