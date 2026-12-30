import IU13BMountNearDuoSheetReaderMatched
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
def JoinedStart (p₀ : Policy e₁ Clock νH) (I₀ E₀ : M.obj) :=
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
        MatchedStart p₀ (origin M) r I₀ E₀ d x τ w g c

theorem joined_start (stable : Stable a₁) (ht : M.mem (triple M νL) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (blank : M.mem (Policies.blank M) Tree)
    (init : Armed p₀ I₀ E₀) : JoinedStart p₀ I₀ E₀ := by
  obtain ⟨active,r,turn,n,k,s,t,root,d,x,g,h,c,low,ud,moves,all,ans⟩ := init
  have kw := turn.legal.2.1
  have qw := M.laws.infinity.1.2 _ kw
  have st : M.mem (M.app W M.omega) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨_,a₁.inc.2.1,fun _ h => h⟩
  have kd := tuning_mem a₁ a₁.inc a₁.stages a₁.varδ st qw
  obtain ⟨raw,cpl⟩ := a₁.couple run_test_code kd qw
  have vm : M.Map M.empty r.k M.empty := by rw [k]; exact Calculus.empty_map M _
  have node : M.mem (M.ordered (M.ordered r.s r.t) M.empty) Tree := by rw [s,t]; exact blank
  refine ⟨active,r,turn,n,k,s,t,root,d,x,g,h,c,low,ud,moves,all,raw,cpl,?_⟩
  intro z zd
  obtain ⟨τ,w,lt,ready,slice,old⟩ := ans _ zd
  have paid := sample_hit stable ready tree kw vm node ht cpl
  exact ⟨τ,w,lt,ready,slice,paid,matched_start stable kw cpl paid old⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
