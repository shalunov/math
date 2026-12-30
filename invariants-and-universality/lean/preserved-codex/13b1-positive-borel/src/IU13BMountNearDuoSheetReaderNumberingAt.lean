import IU13BMountNearDuoSheetReaderNumbered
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

def NumberingAt (N : ZFCModel.{0}) (U E Dom W δ : N.obj) :=
  ∀ u, N.mem u E → ∀ d, N.mem d δ → N.atPair Dom u d →
    ∃ B, N.mem B U ∧ Val N W d B ∧ NumberedBelow N U d B

theorem numberingat_code (E Dom W δ : Nat) :
    Scope.codesIn (fun N U r => NumberingAt N U (r E) (r Dom) (r W) (r δ)) := by
  exact Scope.changeCode (Scope.ciBall E (Scope.ciBall (δ+1) (Scope.ciImp (Scope.ciEntry (Dom+2) 1 0)
    (Scope.ciSome (Scope.ciAnd (val_code (W+3) 1 0)
    (numbered_code 1 0)))))) (fun _ _ _ => Iff.rfl)
theorem lift_numberingat {E Dom W δ : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem E X) (h1 : M.mem Dom X) (h2 : M.mem W X) (h3 : M.mem δ X)
    (law : NumberingAt M X E Dom W δ) :
    NumberingAt M P (M.app f E) (M.app f Dom) (M.app f W) (M.app f δ) := by
  let row : Nat → M.obj := push E (push Dom (push W (fun _ => δ)))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (fun _ => h3)))
  exact (transport_local (numberingat_code 0 1 2 3) el tx tp 3 row h3 (fun i _ => valid i)).mp law

theorem numbering_source (rank : AllRanks e₁ L E₀) (tr : M.isTrans Z)
    (rx : M.mem (M.app W δ) Z) : NumberingAt M Z E₀ e₁.atoms.domain W δ := by
  intro u ue i id dom
  have cut := accepted_cut rank ue dom
  obtain ⟨D,lev⟩ := a₁.stages.restrict a₁.inc.1.1 id
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top id) (at_top _ _)
  have bx : M.mem (M.app W i) Z := tr _ rx _
    ((a₁.stages.2 _ (at_top _ _) _).mpr ⟨i,id,fun _ h => h⟩)
  refine ⟨_,bx,val_at a₁.stages.1.choose_spec (below_top id),?_⟩
  rw [eq] at bx ⊢
  exact numbered_at cut lev (tr _ bx)

theorem sitting_numbered (rank : AllRanks e₁ L E₀)
    (turn : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i) :
    NumberedBelow M X i (M.app (M.app f W) i) := by
  have m := turn.stage.cut
  have kit := turn.stage.kit
  have st := kit.stock
  have plan := lift_numberingat m.arrow m.source m.target st.data.d20 m.dom kit.stages st.dx
    (numbering_source rank m.source kit.rank)
  rw [turn.stage.fix] at plan
  obtain ⟨B,_,b,n⟩ := plan _ turn.move.accepted _ turn.book.below turn.book.image.2.1
  rwa [b.read]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
