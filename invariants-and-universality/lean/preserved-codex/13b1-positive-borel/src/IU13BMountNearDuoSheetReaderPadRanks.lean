import IU13BMountNearDuoSheetReaderPadMatch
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}

def PadRanks (N : ZFCModel.{0}) (U δ : N.obj) :=
  ∀ i, N.mem i δ → ∃ β, N.mem β δ ∧ N.mem i β ∧ RankInaccessibleAt N U β ∧
    ∃ A, N.mem A U ∧ WideRank N U β A ∧ ∃ B, N.mem B U ∧ WideRank N U i B

theorem pad_ranks_code (δ : Nat) :
    Scope.codesIn (fun N U r => PadRanks N U (r δ)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciBex (δ+1) (Scope.ciAnd (Scope.ciMem 1 0)
    (Scope.ciAnd (native_rank_inaccessible_code 0) (Scope.ciSome (Scope.ciAnd (wide_code 1 0)
      (Scope.ciSome (wide_code 3 0)))))))) (fun _ _ _ => Iff.rfl)

theorem StageLevel.pad_ranks (stage : StageLevel p₀ I₀ E₀ d u R Z X f)
    (wood : Woodin M δ) : PadRanks M X δ := by
  have m := stage.cut
  have k := stage.kit
  have sub := m.source _ k.rank
  have law : PadRanks M Z δ := by
    intro i id
    obtain ⟨β,ib,bd,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₁.stages
      (show M.sub M.empty (M.app W δ) from fun _ h => (M.laws.empty_spec _ h).elim) id
    obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 bd
    obtain ⟨az,wa⟩ := below_rank a₁.inc a₁.stages m.source sub bd
    obtain ⟨bz,wb⟩ := below_rank a₁.inc a₁.stages m.source sub id
    have ax := m.source _ az
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top bd) (at_top _ _)] at ax
    exact ⟨β,bd,ib,native_rank_inaccessible_true ina lev ax,_,az,wa,_,bz,wb⟩
  have up := (transport_local (pad_ranks_code 0) m.arrow m.source m.target 0
    (fun _ => δ) k.stock.dx (fun _ _ => k.stock.dx)).mp law
  rwa [stage.fix] at up

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
