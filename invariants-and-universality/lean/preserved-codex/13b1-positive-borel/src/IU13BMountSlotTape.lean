import IU13BMountSlotAligned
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

open IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {flag want h' : M.obj}

theorem read_nonroot (turn : Turn p₀ h₀ r₁) (nonzero : r₁.k ≠ M.empty)
    (cell : M.atPair (M.app p₀.book.Tape h₀) r₁.l (Loom.packet r₂)) :
    M.mem r₁.l r₁.n ∧ Loom.GStarPred M r₁.k r₂.k r₁.t r₂.t ∧ M.atPair e₁.atoms.exceeds r₁.u r₂.w ∧
    M.app (M.app p₀.book.Inputs h₀) r₁.l = r₂.x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tail⟩ := turn.legal
  obtain ⟨_,ln,j,v,b,lj,lv,lb,pred,hit⟩ := tail.resolve_left (fun z => nonzero z.1)
  have ll : M.mem r₁.l (M.app p₀.book.Length h₀) := turn.date ▸ ln
  have mounted := p₀.scheme.mount
  have packet := map_at (mounted.decode _ turn.hist).1 cell
  obtain ⟨lm,wm,bm,_,_,_,_,reads⟩ := mounted.reads _ turn.hist
  obtain ⟨lk,lt,lw,lx,_⟩ := reads _ ll r₂ packet
  rw [← map_at lm lj,← map_at wm lv,lk,lt] at pred
  rw [← map_at bm lb,lw] at hit
  exact ⟨ln,pred,hit,lx⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
