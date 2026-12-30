import IU13BMountNearDuoSheetKeep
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
variable {flag want I₀ E₀ : M.obj}

theorem keep_source (turn : Turn p₀ h₀ r₁) (pref : Preferred p₀ I₀ E₀)
    (active : M.mem (ready M h₀) I₀) (pick : Pick M Clock r₁.n flag want)
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) :
    Keep M U R p₀.filter e₁.atoms.high e₁.atoms.cap (M.succ r₁.k)
      r₁.n r₁.l r₁.k r₁.t r₁.u M.empty r₁.s M.two h₀ p₀.raw p₀.book.H flag p₀.first I₀ := by
  intro v vr sub high cap b _ y yh Z _ Y _ eq contact given
  obtain ⟨B,_,D,_,A,_,pkt,rfl,rfl,raw,rfl⟩ := contact
  let reply := NodeCode.respond r₁ v
  have be : B = packet₀ reply := pkt
  subst B Y
  have uv := ok _ vr
  have leg : Loom.GStarI (e₁.selected p₀.filter).atoms reply :=
    ⟨uv.1,uv.2.2.1,sub,high,cap⟩
  have po := post turn leg
  have q := p₀.scheme
  have owns := (q.graph.history turn.hist).2
  have offered := pref.own _ active owns
  obtain ⟨yg,step,_⟩ := q.policies.open_answer turn.active owns
  obtain ⟨i,id,valid⟩ := (q.graph.first turn.hist (q.policies.exactG.1 _ yg)).mp step
  have no := (q.graph.answer (q.key valid).2.2).2
  rw [turn.move] at offered id
  rw [←id] at no
  have now := pref.other _ _ offered no (q.graph.post po.saved) po.step
  have len := (q.mount.len.2 _ turn.hist).2
  obtain ⟨k,kw,h|h⟩ := pick
  · have clock := turn.date.symm.trans h.1
    have other := q.graph.even q.clk kw po.saved q.mount.len (clock ▸ len)
    have vp := (q.graph.history yh).1
    exact pref.other _ _ now other vp ((q.graph.third po.saved vp).mpr ⟨b,_,rfl,raw⟩)
  have clock := turn.date.symm.trans h.1
  have own := q.graph.odd q.clk kw po.saved (clock ▸ len)
  have pair := given.resolve_left (fun eq => (tags M).1 (eq.symm.trans h.2.1))
  exact (map_at q.policies.openMap pair) ▸ pref.own _ now own
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
