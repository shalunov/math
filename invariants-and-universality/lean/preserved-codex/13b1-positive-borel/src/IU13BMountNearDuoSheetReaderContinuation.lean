import IU13BMountNearDuoSheetReaderImageReact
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

structure Continuation (p₀ : Policy e₁ Clock νH) (I₀ E₀ h g h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (v flag want x y : M.obj) (r₂ : Loom.GStarRound M) : Prop where
  bit : M.mem x M.two
  external : flag = M.empty → x = want
  internal : flag ≠ M.empty →
    M.atPair (M.app h p₀.first) (answered M (M.app g h₀) (shiftAnswer M g r₁ v)) (ready M y)
  raw : M.atPair (M.app h p₀.raw) (enterBit M (M.app g h₀) (shiftAnswer M g r₁ v) x) y
  edge : M.atPair (M.app h p₀.edges) (answered M (M.app g h₀) (shiftAnswer M g r₁ v)) (ready M y)
  down : M.mem (M.app (M.app h p₀.score) (ready M y)) (M.app (M.app h p₀.score) (ready M (M.app g h₀)))
  extendsTape : M.sub (M.app (M.app h p₀.book.Tape) (M.app g h₀)) (M.app (M.app h p₀.book.Tape) y)
  last : M.atPair (M.app (M.app h p₀.book.Tape) y) r₁.n
      (packet₀ (NativeGstar.withRaw (shiftAnswer M g r₁ v) x))
  inputs : M.Map (M.app (M.app h p₀.book.Inputs) y) (M.succ r₁.n) M.two
  digit : M.app (M.app (M.app h p₀.book.Inputs) y) r₁.n = x
  next : ImageTurn p₀ I₀ E₀ h y r₂
  date : r₂.n = M.succ r₁.n

theorem continue_image (m : AtCut e₁ d u R Z P h)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z) (pref : Preferred p₀ I₀ E₀)
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) h) (shiftAnswer M g r₁ v))
    (up : React M P M.empty M.two (M.app h e₁.atoms.types) (M.app h e₁.atoms.arity)
      (M.app h p₀.filter) (M.app h e₁.atoms.high) (M.app h e₁.atoms.cap)
      (M.succ r₁.k) (M.succ (M.succ r₁.k)) r₁.n r₁.l r₁.k r₁.t (M.app g r₁.u) r₁.s (M.app g h₀)
      (M.app h p₀.book.Tape) (M.app h p₀.book.Inputs) (M.succ r₁.n)
      (M.app h p₀.raw) (M.app h p₀.edges) (M.app h p₀.reach) (M.app h p₀.score)
      (M.app h p₀.first) (M.app h p₀.book.H) (M.app h p₀.book.Length) flag want (M.app h I₀)) :
    ∃ x y, ∃ r₂ : Loom.GStarRound M, Continuation p₀ I₀ E₀ h g h₀ r₁ v flag want x y r₂ := by
  obtain ⟨x,bit,y,hist,A,_,written,contact,progress,Y,yi,a,_,i,_,j,_,rfl,rfl,na,nb,ij⟩ :=
    up v leg.1 leg.2.1 leg.2.2.1 leg.2.2.2.1 leg.2.2.2.2
  obtain ⟨B,_,D,_,L,_,pkt,rfl,rfl,raw,rfl⟩ := contact
  have eq : B = packet₀ (shiftAnswer M g r₁ v) := pkt
  subst B
  obtain ⟨O,_,_,_,_,_,_,_,date,rfl,edge,_,_,_,_,ext,own⟩ := progress
  obtain ⟨r₂,turn⟩ := next_turn m.arrow m.source m.target o pref hist yi
  have len := image_map m.arrow m.source m.target o.d18 o.d2 o.d12 p₀.scheme.mount.len
  have tapes := image_map m.arrow m.source m.target o.d18 rows.tapes rows.tape p₀.scheme.mount.tape
  have inputs := image_map m.arrow m.source m.target o.d18 rows.inputs o.d17 p₀.scheme.mount.inputs
  obtain ⟨old,_,new,_,packet,_,_,_,ot,nt,sub,hit,pack,read,map,atb⟩ := written
  have atp : packet = packet₀ (NativeGstar.withRaw (shiftAnswer M g r₁ v) x) := pack
  refine ⟨x,y,r₂,bit,ext,own,raw,edge,?_,?_,?_,?_,?_,turn,turn.date.trans (map_at len date)⟩
  · change M.mem (M.app _ (M.ordered M.empty y)) (M.app _ (M.ordered M.empty (M.app g h₀)))
    rwa [na.read,nb.read]
  · rwa [map_at tapes ot,map_at tapes nt]
  · rw [map_at tapes nt,←atp]
    exact hit
  · rwa [map_at inputs read]
  · rw [map_at inputs read]
    exact map_at map atb

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
