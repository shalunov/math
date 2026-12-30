import IU13BMountReplyDrop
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem Advanced.input (adv : Advanced p₀ h₀ r₁ f P w flag y' x y)
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (rows : ActRows p₀ h₀ r₁ X) (im : M.mem p₀.book.InputsT X) :
    M.Map (M.app (M.app f p₀.book.Inputs) y) (M.succ r₁.n) M.two ∧
    M.app (M.app (M.app f p₀.book.Inputs) y) r₁.n = x := by
  have inputs := image_map el tx tp rows.m25 im rows.m21 p₀.scheme.mount.inputs
  obtain ⟨_,_,_,_,_,_,xs,_,_,_,_,_,_,read,m,bit⟩ := adv.written
  rw [map_at inputs read]
  exact ⟨m,map_at m bit⟩

theorem Advanced.tape (adv : Advanced p₀ h₀ r₁ f P w flag y' x y)
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (rows : ActRows p₀ h₀ r₁ X) (tm : M.mem p₀.book.Y X) :
    M.sub (M.app (M.app f p₀.book.Tape) (M.app f h₀)) (M.app (M.app f p₀.book.Tape) y) ∧
    M.atPair (M.app (M.app f p₀.book.Tape) y) r₁.n
      (packet₀ (NativeGstar.withRaw (shiftAnswer M f r₁ w) x)) := by
  have tapes := image_map el tx tp rows.m25 tm rows.m20 p₀.scheme.mount.tape
  obtain ⟨old,_,new,_,packet,_,_,_,ot,nt,sub,hit,pkt,_⟩ := adv.written
  rw [map_at tapes ot,map_at tapes nt]
  have eq : packet = packet₀ (NativeGstar.withRaw (shiftAnswer M f r₁ w) x) := pkt
  exact ⟨sub,eq ▸ hit⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
