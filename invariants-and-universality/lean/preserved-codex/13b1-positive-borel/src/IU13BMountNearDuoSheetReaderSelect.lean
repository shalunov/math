import IU13BMountNearDuoSheetReaderPack
import IU13BMountNearDuoSheetReaderTransfer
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
theorem script_at (tr : M.isTrans U) (o : Data p₀ I₀ E₀ U) (pref : Preferred p₀ I₀ E₀) :
    Script M U M.empty M.one M.omega M.two e₁.atoms.types e₁.atoms.arity e₁.atoms.domain e₁.atoms.elastic e₁.atoms.root e₁.atoms.exceeds e₁.payload a₁.marks p₀.book.Length p₀.book.Prev p₀.book.Lens p₀.book.Words p₀.book.Subtypes p₀.book.Inputs p₀.book.H I₀ E₀ p₀.first p₀.score := by
  intro h hh a ha eq
  subst a
  obtain ⟨r,turn⟩ := p₀.choose hh (pref.sub _ ha)
  have q := p₀.scheme
  have own := (q.graph.history hh).2
  have dom := (q.policies.openDomain _).mpr ⟨turn.active,own⟩
  have sel := val_at q.policies.openMap dom
  have posted := pref.own _ ha own
  rw [turn.move] at sel posted
  have ru := (ordered_parts tr (tr _ o.d19 _ posted)).2
  have qu := (ordered_parts tr ru).2
  have pu := (ordered_parts tr qu).2
  have tu := (ordered_parts tr pu).1
  obtain ⟨nw,kw,_,_,_,_,_,_,_,auth,_⟩ := turn.legal
  obtain ⟨_,mark,_⟩ := (e₁.auth _ _ _).mp auth
  have su := (ordered_parts tr (cell tr o.d11 mark).1).1
  have ranks := q.policies.ranked.2.2.1.map
  have na := val_at ranks turn.issued
  have nb := val_at ranks turn.active
  have tag := val_at q.mount.len hh
  rw [←turn.date] at tag
  have prev := val_at q.mount.prev hh
  have lens := val_at q.mount.lens hh
  have words := val_at q.mount.words hh
  have subs := val_at q.mount.subtypes hh
  have inputs := val_at q.mount.inputs hh
  exact ⟨_,nw,_,turn.pointer,_,kw,_,pref.accepts _ _ turn ha,_,tu,_,su,
    _,(cell tr o.d13 prev.1).2,_,(cell tr o.d14 lens.1).2,_,(cell tr o.d15 words.1).2,
    _,(cell tr o.d16 subs.1).2,_,(cell tr o.d17 inputs.1).2,_,posted,_,pu,_,qu,_,ru,
    _,(cell tr o.d22 na.1).2,_,(cell tr o.d22 nb.1).2,rfl,rfl,rfl,rfl,
    sel,na,nb,turn.decrease,tag,prev,lens,words,subs,inputs,rule_at turn tr o.d10 o.d11 o.d6 o.d9 o.d15⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
