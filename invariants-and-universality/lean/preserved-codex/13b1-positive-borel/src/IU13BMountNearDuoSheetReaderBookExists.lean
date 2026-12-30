import IU13BMountNearDuoSheetReaderJointProduce
import IU13BMountNearDuoSheetReaderRoundBook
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

theorem pick_value (clk : HistoryMark.GStarBinaryClock M Clock) (nw : M.mem n M.omega)
    (bb : M.mem b M.two) :
    ∃ flag want, Pick M Clock n flag want ∧ (flag = M.empty → want = b) := by
  obtain ⟨k,kw,even|odd⟩ := clk.2.2.2.2 _ nw
  · exact ⟨M.empty,b,⟨k,kw,.inl ⟨even,rfl,bb⟩⟩,fun _ => rfl⟩
  refine ⟨M.one,M.empty,⟨k,kw,.inr ⟨odd,rfl,rfl⟩⟩,?_⟩
  intro eq
  have z : M.mem M.empty M.one := at_top _ _
  rw [eq] at z
  exact (M.laws.empty_spec _ z).elim

theorem Charted.offer
    (cur : Charted p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ i models labels charts r₁)
    (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (clk : HistoryMark.GStarBinaryClock M Clock) :
    ∃ result, RoundBook p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ i models labels charts r₁ result := by
  obtain ⟨P,F,H,N,g,h,v,ξ,models',labels',charts',_,joint,respond⟩ :=
    cur.1.await_input o cur.2 a₁.inc.2.1
  have nw := (cur.1.live o).turn.valid.move.legal.1
  have tryBit (b) (bb : M.mem b M.two) :
      ∃ key, RealizedTurn p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ f h₀ i r₁ N g h v ξ models' labels' charts' b key := by
    obtain ⟨flag,want,move,rule⟩ := pick_value clk nw bb
    obtain ⟨x,y,r₂,k,a,good⟩ := respond _ _ move
    exact ⟨_,flag,want,x,y,k,r₂,rfl,move,rule,a,good⟩
  obtain ⟨left,l⟩ := tryBit M.empty ((IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl))
  obtain ⟨right,r⟩ := tryBit M.one ((IU11121.Forcing.two_iff M.laws _).mpr (.inr rfl))
  refine ⟨_,P,F,H,N,g,h,v,ξ,models',labels',charts',left,right,rfl,joint,?_⟩
  intro b bb
  rcases (IU11121.Forcing.two_iff M.laws _).mp bb with rfl|rfl
  · exact ⟨left,.inl ⟨rfl,rfl⟩,l⟩
  exact ⟨right,.inr ⟨rfl,rfl⟩,r⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

