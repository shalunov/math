import IU13BMountNearDuoSheetReaderTape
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
theorem history_table (tr : M.isTrans U) (o : Data p₀ I₀ E₀ U) (tape : M.mem p₀.book.Tape U) :
    Agrees M U p₀.book.H p₀.book.Length p₀.book.Tape p₀.book.Prev p₀.book.Lens p₀.book.Words p₀.book.Subtypes p₀.book.Inputs := by
  intro h hh
  have q := p₀.scheme.mount
  have len := val_at q.len hh
  have ta := val_at q.tape hh
  have prev := val_at q.prev hh
  have lens := val_at q.lens hh
  have words := val_at q.words hh
  have subs := val_at q.subtypes hh
  have inputs := val_at q.inputs hh
  refine ⟨_,(cell tr o.d12 len.1).2,_,(cell tr tape ta.1).2,_,(cell tr o.d13 prev.1).2,
    _,(cell tr o.d14 lens.1).2,_,(cell tr o.d15 words.1).2,_,(cell tr o.d16 subs.1).2,
    _,(cell tr o.d17 inputs.1).2,len,ta,prev,lens,words,subs,inputs,?_⟩
  intro j jn z _ entry i _ l _ k _ t _ u _ w _ b _ s _ pkt
  let r : Loom.GStarRound M := ⟨i,l,k,t,u,w,b,s⟩
  have eq : M.app (M.app p₀.book.Tape h) j = Loom.packet r :=
    (map_at (q.decode _ hh).1 entry).trans pkt
  obtain ⟨lm,wm,sm,xm,_,_,_,read⟩ := q.reads _ hh
  obtain ⟨le,we,se,xe,pr⟩ := read _ jn r eq
  change _ = k at le
  change _ = t at we
  change _ = w at se
  change _ = b at xe
  exact ⟨le ▸ val_at lm jn,we ▸ val_at wm jn,se ▸ val_at sm jn,xe ▸ val_at xm jn,pr⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
