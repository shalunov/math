import IU13BMountNearDuoSheetReaderContinuation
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

open IU13B1.NativeGstar.Rule5Mount

theorem trace_prefix (hh : M.mem h₀ p₀.book.H) (yy : M.mem y p₀.book.H)
    (sub : M.sub (M.app p₀.book.Tape h₀) (M.app p₀.book.Tape y)) :
    M.sub (M.app p₀.book.Inputs h₀) (M.app p₀.book.Inputs y) := by
  have q := p₀.scheme.mount
  have ah := q.reads _ hh
  have ay := q.reads _ yy
  have ht := (q.decode _ hh).1
  have yt := (q.decode _ yy).1
  intro z zh
  obtain ⟨i,ih,rfl⟩ := ah.2.2.2.1.1 _ zh
  obtain ⟨pm,cell⟩ := ht.2 _ ih
  obtain ⟨r,pr,_⟩ := (history_packet_nominal q.packets _).mp pm
  have iy := (pair_domain yt (sub _ cell)).1
  have eq := (map_at yt (sub _ cell)).trans pr
  have a := (ah.2.2.2.2.2.2.2 _ ih r pr).2.2.2.1
  have b := (ay.2.2.2.2.2.2.2 _ iy r eq).2.2.2.1
  rw [a,←b]
  exact (ay.2.2.2.1.2 _ iy).2

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
