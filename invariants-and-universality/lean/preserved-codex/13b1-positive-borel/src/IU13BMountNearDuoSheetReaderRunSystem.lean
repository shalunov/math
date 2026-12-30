import IU13BMountNearDuoSheetReaderInternalLog
import IU13BMountNearDuoSheetReaderInaugural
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

def BeginInput (M : ZFCModel.{0}) (left right z a : M.obj) :=
  (M.mem M.empty z ∧ a = right) ∨ (¬M.mem M.empty z ∧ a = left)

structure RunSystem (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right : M.obj) : Prop where
  keys : OpeningKeys p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ left right
  book : UniformBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ D K
  zero : M.mem left D
  one : M.mem right D
  clk : HistoryMark.GStarBinaryClock M Clock

theorem RecordedOpening.system
    (op : RecordedOpening p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (ok : DefaultEmpty M) (clk : HistoryMark.GStarBinaryClock M Clock) :
    ∃ D K left right, RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right := by
  obtain ⟨l,r,keys⟩ := op.keys
  obtain ⟨D,K,sub,book⟩ := op.1.uniform ok clk (M.pair l r)
  exact ⟨D,K,l,r,keys,book,sub _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    sub _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),clk⟩

theorem RunSystem.initial
    (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)
    (a0 : BeginInput M left right z a) :
    M.mem a D ∧ StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ M.empty a ∧
      ∃ b q, a = M.ordered b q ∧ (b = M.one ↔ M.mem M.empty z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,le,ls,_⟩,⟨_,_,_,re,rs,_⟩⟩ := sys.keys
  rcases a0 with ⟨hz,rfl⟩|⟨hz,rfl⟩
  · exact ⟨sys.one,rs,_,_,re,iff_of_true rfl hz⟩
  exact ⟨sys.zero,ls,_,_,le,iff_of_false (Ne.symm (IU11121.Forcing.one_ne M.laws)) hz⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

