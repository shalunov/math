import IU13BMountNearAllSplit
import IU13BMountNearAllExclude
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

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

theorem uniform_sign (gate : Gate e νH E) (other : Equipped a₀ Tree' Subtype' High' Cap')
    (wood : Woodin M δ) (dk : M.mem δ κ) (seven : RuleSeven e) (seven' : RuleSeven other)
    (low : M.mem Tree (M.app Tower νL)) (low' : M.mem Tree' (M.app Tower νL))
    (d : Current.Delay M D T Γ Tree) (d' : Current.Delay M D' T' Γ Tree')
    (orig : Current.Dual M δ κ Clock Γ B Tree Tree')
    {𝒢 : Set M.obj} (gen : Generic (levyOrder M δ) 𝒢) :
    UniformPreferred e Clock νH ∨ UniformPreferred other Clock νH := by
  obtain ⟨clk,abc⟩ : NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ := by
    obtain ⟨_,_,_,_,_,gnd,_⟩ := orig
    exact ⟨gnd.1,gnd.2.1⟩
  obtain ⟨B',gt⟩ := other.gate gate.gap gate.bound
  obtain ⟨L,K,st⟩ := all_ranks e
  obtain ⟨L',K',st'⟩ := all_ranks other
  rcases AllRanks.split st gate wood clk low d.start with win|⟨a,q,c,ha,hp,hr⟩
  · exact .inl win
  rcases AllRanks.split st' gt wood clk low' d'.start with win|⟨b,r,i,ka,kp,kr⟩
  · exact .inr win
  obtain ⟨_,av,test⟩ := same_extension gen a₀.inc a₀.stages orig q r
  rcases test with left|right
  · exact (AllRanks.exclude st ha hp hr wood seven c abc dk d av left).elim
  exact (AllRanks.exclude st' ka kp kr wood seven' i abc dk d' av right).elim

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
