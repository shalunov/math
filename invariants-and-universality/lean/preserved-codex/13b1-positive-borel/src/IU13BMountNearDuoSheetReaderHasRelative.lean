import IU13BMountNearDuoSheetReaderRelativeStart
import IU13BMountNearDuoSheetReaderHasShared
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

def HasRelative (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ : M.obj) :=
  M.mem (ready M (origin M)) I₀ ∧
  ∃ r : Loom.GStarRound M, Turn p₀ (origin M) r ∧
    r.n = M.empty ∧ r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
    M.mem r.u e₁.atoms.root ∧
    ∃ d x g h c, M.mem M.two d ∧ M.atPair e₁.atoms.domain r.u d ∧
      MovesAt a₁ νH d (M.succ r.k) g ∧ AcrossRanks a₁ (M.succ r.k) c Witness.query ∧
      ∃ raw, Coupled a₁ (M.succ r.k) raw (tuning a₁ (M.succ r.k)) run_test ∧
      ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e₁ νH r.k M.empty r.s r.t r.u d x τ w g h ∧
        Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e₁.payload w) ∧
        M.mem (sample a₁ (M.succ r.k) raw τ) (M.app e₁.payload w) ∧
        RelativeStart p₀ (origin M) r I₀ E₀ Γ d x τ w g c

theorem has_relative (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (linked : Attached e₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (ht : M.mem (triple M νL) (M.succ θ))
    (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (init : HasShared p₀ I₀ E₀ Γ) : HasRelative p₀ I₀ E₀ Γ := by
  have empty : M.mem (Policies.blank M) Tree :=
    delay.read.mpr ⟨M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
      Calculus.empty_map M _,fun j _ je => (M.laws.empty_spec j je).elim⟩
  obtain ⟨active,r,turn,n,k,s,t,root,d,x,g,h,c,low,ud,moves,all,raw,cpl,ans⟩ := init
  refine ⟨active,r,turn,n,k,s,t,root,d,x,g,h,c,low,ud,moves,all,raw,cpl,?_⟩
  intro z zd
  obtain ⟨τ,w,lt,ready,slice,paid,old⟩ := ans _ zd
  exact ⟨τ,w,lt,ready,slice,paid,
    relative_start names wood sv linked rank gap agree present tree empty stable cf dt ht delay k ready cpl paid old⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
