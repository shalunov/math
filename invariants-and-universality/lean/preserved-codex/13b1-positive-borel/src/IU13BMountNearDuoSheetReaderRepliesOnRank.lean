import IU13BMountNearDuoSheetReaderPairRanks
import IU13BMountNearDuoSheetReaderReadIssue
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
variable {r₂ : Loom.GStarRound M}

theorem Returns.low (path : Returns e₁ τ w R Z P f L) : M.sub L (M.app W δ) := by
  have vd : M.mem (M.app W τ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨τ,path.step.below,fun _ a => a⟩
  have m₀ := path.step
  have small := a₁.stages.mono a₁.inc.1.1 (at_top _ _) m₀.below
  have lift := (m₀.arrow.sub_iff m₀.source m₀.target (m₀.source _ path.rank _ vd) path.rank).mpr small
  exact fun _ h => path.sub _ (lift _ (path.large _ h))

theorem replies_on_rank (linked : Attached e₁) (path : Returns e₁ τ w R Z P f L)
    (kw : M.mem r₂.k M.omega) (book : Booked e₁ f' r₂ i)
    (cut : Shorter e₁ r₂.k r₂.u i x)
    (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query) (al : M.mem A L) (ca : M.mem C A)
    (decl : Link M (M.app f a₁.codes) i (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) (M.app e₁.payload x) C) :
    M.sub C (M.app W δ) ∧ ∀ v, M.mem v C → M.atPair e₁.atoms.subtype v r₂.u ∧
      WitnessedReply e₁ r₂.u i x r₂.k p v := by
  have small : M.sub C (M.app W δ) := fun _ hv =>
    path.low _ (path.cut _ (path.cut _ al _ ca) _ hv)
  have read := restored linked kw book.original book.domain book.arity cut full decl path.codes_back small
  have rows := decl.rows (e₁ := e₁) (M.laws.infinity.1.2 _ kw) book.below path.codes_back small
  refine ⟨small,?_⟩
  intro v vr
  obtain ⟨vt,va,n,nd,vd,_⟩ := rows _ vr
  obtain ⟨_,_,_,_,_,test⟩ := decl _ vr
  have h := read _ vr
  exact ⟨h.1,vt,by rwa [map_at e₁.dm vd],va,test,h.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
