import IU13BMountNearDuoSheetLink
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
set_option maxHeartbeats 2200000
theorem restored (link : Attached e₁)
    (kw : M.mem k M.omega) (ut : M.mem u e₁.atoms.types)
    (ud : M.atPair e₁.atoms.domain u d) (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k)))
    (cut : Shorter e₁ k u d x)
    (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (decl : Link M C d (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) (M.app e₁.payload x) R)
    (codes : M.sub C a₁.codes) (small : M.sub R (M.app W δ)) :
    ∀ v, M.mem v R → M.atPair e₁.atoms.subtype v u ∧
      Repeats M M.omega Tower a₁.sats e₁.lang e₁.payload δ θ e₁.atoms.arity v u := by
  have rc := (rawCut_iff a₁ ((M.laws.power_spec _ _).mp (e₁.pm.2 _ ut).1)).mp cut.2.2.2.2
  intro v vr
  obtain ⟨n,nd,B,sub,eq,test⟩ := decl _ vr
  have nd' := a₁.inc.1.1.1 _ (pair_domain e₁.dm ud).2 _ nd
  change v = Rule5.token M n (M.succ k) B at eq
  obtain ⟨vt,vd,va,_⟩ := e₁.tokens n (M.succ k) B nd' (M.laws.infinity.1.2 _ kw)
    (fun _ h => codes _ (sub _ h)) (eq ▸ small _ vr)
  rw [←eq] at vt vd va
  obtain ⟨hit,free⟩ := (rc _).mp test
  have ok := (link _ _ vt ut).mpr ⟨k,d,n,p,kw,ua,va,ud,vd,nd,full,hit,free⟩
  exact ⟨ok,valid_link link ut vt ok⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
