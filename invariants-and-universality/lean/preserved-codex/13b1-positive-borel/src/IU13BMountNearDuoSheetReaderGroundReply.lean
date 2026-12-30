import IU13BMountNearDuoSheetReaderReplyLaw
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
theorem ground_reply (linked : Attached e₁) (p₀ : Policy e₁ Clock νH)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (mk : M.atPair a₁.marks (M.ordered M.empty M.empty) m) :
    ReplyLaw M Z (M.app W δ) a₁.codes δ e₁.atoms.types e₁.atoms.domain e₁.atoms.arity
      e₁.payload e₁.atoms.subtype p₀.filter (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) m := by
  intro u ut d dd ud ua b _ ub v vl paid i id h _ y _ yc ve he
  subst h v
  let w := Rule5.token M i (M.succ k) y
  obtain ⟨vt,vd,va,vb⟩ := e₁.tokens i _ y (a₁.inc.1.1.1 _ dd _ id)
    (M.laws.infinity.1.2 _ kw) yc vl
  have hit : M.mem (fitted a₁ p (key a₁ (M.succ k)) w) (M.app e₁.payload u) := by
    rw [map_at e₁.pm ub]
    exact paid
  have free : Rule5FreeInPrefix M a₁.free (fitted a₁ p (key a₁ (M.succ k)) w) (M.succ k) := by
    have pc := (M.laws.power_spec _ _).mp (e₁.pm.2 _ ut).1 _ hit
    obtain ⟨c,l,cr,ln,eq⟩ := (a₁.prod _).mp pc
    have sides := ordered_inj (M := M) eq
    rw [←sides.1] at cr
    rw [←sides.2] at ln
    intro i hi
    obtain ⟨iw,fi⟩ := (a₁.lift _ _ cr ln _).mp hi
    exact full.1.2 _ iw fi
  have sub := (linked _ _ vt ut).mpr ⟨k,d,i,p,kw,ua,va,ud,vd,id,full,hit,free⟩
  refine ⟨vt,vd,va,vb,sub,fun a => (p₀.choices _ _ vt ut).mpr
    ⟨sub,(e₁.auth _ _ _).mpr ⟨m,mk,?_⟩,valid_link linked ut vt sub⟩⟩
  rwa [map_at e₁.pm vb]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
