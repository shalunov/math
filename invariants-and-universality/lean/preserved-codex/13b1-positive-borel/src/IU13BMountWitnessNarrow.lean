import IU13BMountWitnessOld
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

theorem narrow (e : Equipped a₀ Tree Subtype High Cap)
    (kw : M.mem k M.omega) (bt : M.mem β (M.succ θ))
    (dd : M.mem d δ) (vd : M.mem w (M.app W d)) (wt : M.mem w e.atoms.types)
    (rc : RecordAt a₀ k w β a) :
    M.mem (M.app e.atoms.domain w) d ∧ M.atPair e.atoms.arity w (M.succ (M.succ k)) := by
  obtain ⟨η,α,τ,B,A,s,f,_,eb,de,ad,ina,ta,word,_,_,_,_,cert⟩ := rc
  have td := a₀.inc.1.1.1 _ ad _ ta
  have qw := M.laws.infinity.1.2 _ kw
  obtain ⟨_,_,lang,truth⟩ :=
    cert.read (rank_succ_le a₀.ord (below_le a₀.ord bt eb)) de ad ina ta (M.laws.infinity.1.2 _ qw)
  have sub : M.sub B a₀.codes := fun _ b => ((lang _).mp ((truth _).mp b).1).1.1
  obtain ⟨_,dom,ar,_⟩ := e.tokens _ _ _ td qw sub (word ▸ e.sub _ wt)
  rw [←word] at dom ar
  have ot := ord_mem a₀.inc.1.1 td
  have small := ordered_parts (a₀.stages.trans a₀.inc.1.1 (below_top dd))
    (show M.mem (M.ordered τ (M.ordered (M.succ (M.succ k)) B)) (M.app W d) from (show M.mem (Rule5.token M τ (M.succ k) B) (M.app W d) from word ▸ vd))
  rw [map_at e.dm dom]
  exact ⟨Rule5.ordinal_in_actual_rank a₀.inc.1.1 a₀.stages (below_top dd) ot small.1,ar⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
