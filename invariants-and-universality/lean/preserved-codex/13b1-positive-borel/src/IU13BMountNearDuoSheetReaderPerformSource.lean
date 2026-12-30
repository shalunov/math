import IU13BMountNearDuoSheetReaderPerform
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

theorem perform_source (tr : M.isTrans X) (o : Data p₀ I₀ E₀ X) (pref : Preferred p₀ I₀ E₀)
    (tm : M.mem p₀.book.Tape X) (pm : M.mem p₀.book.Ranked X) (ps : M.mem p₀.posts X)
    (rx : M.mem p₀.reach X) (rm : M.mem p₀.raw X) (sel : Pick M Clock n flag want) :
    Perform M X M.empty M.one M.omega M.two e₁.atoms.types e₁.atoms.arity p₀.filter
      e₁.atoms.high e₁.atoms.cap n p₀.book.Tape p₀.book.Inputs (M.succ n)
      p₀.raw p₀.edges p₀.reach p₀.score p₀.first p₀.book.H p₀.book.Length flag want I₀ := by
  intro h hh a ha eq date
  subst a
  obtain ⟨r,turn⟩ := p₀.choose hh (pref.sub _ ha)
  have q := p₀.scheme
  have de := (map_at q.mount.len date).symm.trans turn.date.symm
  subst n
  have own := (q.graph.history hh).2
  have dom := (q.policies.openDomain _).mpr ⟨turn.active,own⟩
  have move := val_at q.policies.openMap dom
  have posted := pref.own _ ha own
  rw [turn.move] at move posted
  have ru := (ordered_parts tr (tr _ o.d19 _ posted)).2
  have qu := (ordered_parts tr ru).2
  have pu := (ordered_parts tr qu).2
  have tu := (ordered_parts tr pu).1
  obtain ⟨_,kw,word,ut,_,_,xm,sm,front,auth,_⟩ := turn.legal
  rw [e₁.bx] at xm sm
  obtain ⟨_,mark,_⟩ := (e₁.auth _ _ _).mp auth
  have su := (ordered_parts tr (cell tr o.d11 mark).1).1
  have inputs := val_at q.mount.inputs hh
  have sw := M.laws.infinity.1.2 _ kw
  refine ⟨_,turn.pointer,_,kw,_,tu,_,ut,_,su,_,(cell tr o.d17 inputs.1).2,_,posted,
    _,pu,_,qu,_,ru,_,sw,_,M.laws.infinity.1.2 _ sw,rfl,rfl,rfl,rfl,move,inputs,word,sm,?_,rfl,rfl,
    react_source tr o pref tm pm ps rx rm turn ha sel⟩
  intro i ik
  obtain ⟨ni,e⟩ := front _ ik
  exact ⟨_,(sm.2 _ ik).1,(sm.2 _ ik).2,by rw [e]; exact (xm.2 _ ni).2⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
