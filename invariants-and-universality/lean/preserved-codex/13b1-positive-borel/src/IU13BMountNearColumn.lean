import IU13BMountNearLaw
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

theorem old_column {Q : LocalQuery}
    (low : AcrossCovers a₀ p c Q) (high : AcrossCovers a₀ p r (Face.oneDown Q))
    (dt : M.mem τ δ) (inc : Inaccessible M τ) (kt : M.mem K (M.app W τ))
    (ht : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (fm : M.Map f M.omega (M.app Tower (M.succ β)))
    (pad : NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty p f a)
    (lang : LanguageRow a₀ p τ L) (truth : Loom.typeTruth M L (M.app a₀.sats β) a x)
    (old : Loom.typeTruth M L (M.app a₀.sats (M.succ β)) f y)
    (col : Column M (M.app W τ) c (M.app a₀.enc M.empty) K x R) :
    Column M (M.app W τ) r (M.app a₀.enc M.empty) K y R := by
  intro v
  refine (col _).trans (and_congr_right fun vt => ?_)
  obtain ⟨W',lev⟩ := a₀.stages.restrict a₀.inc.1.1 dt
  have eq := a₀.stages.agree lev a₀.inc.1.1 (below_top dt) (at_top _ _)
  have pair := Rule5.rank_limit_closed_ordered lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
    (show M.mem K (M.app W' τ) from eq ▸ kt) (show M.mem v (M.app W' τ) from eq ▸ vt)
  rw [←eq] at pair
  have kd := a₀.stages.mono a₀.inc.1.1 (at_top _ _) dt _ pair
  have bt := below_top (below_le a₀.ord ht (at_top _ _))
  have lower := low.2 _ bt db _ kd _ pad.1
  have upper := high.2 _ ht (below_top db) _ kd _ fm
  have lowTruth := (truth _).trans (and_iff_right (low.1.packet dt pair lang))
  have highTruth := (old _).trans (and_iff_right (high.1.packet dt pair lang))
  refine lowTruth.trans (lower.trans (Iff.trans ?_ ((upper.trans (Face.down_iff a₀ ht db kd)).symm.trans highTruth.symm)))
  have ag i (ip : M.mem i p) : M.app f i = M.app a i := by
    obtain ⟨z,zf,za⟩ := pad.2.1 _ ip
    exact (map_at fm zf).trans (map_at pad.1 za).symm
  exact ⟨fun resp => pads resp (fun _ h => (ag _ h).symm),fun resp => pads resp ag⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
