import IU13BMountSlotSelect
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


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}
variable {E' : M.obj}

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' : M.obj}

theorem prefer_sign (gate : Gate e νH E) (other : Equipped a₀ Tree' Subtype' High' Cap')
    (wood : Woodin M δ) (dk : M.mem δ κ) (seven : RuleSeven e) (seven' : RuleSeven other)
    (low : M.mem Tree (M.app Tower νL)) (low' : M.mem Tree' (M.app Tower νL))
    (d : Current.Delay M D T Γ Tree) (d' : Current.Delay M D' T' Γ Tree')
    (orig : Current.Dual M δ κ Clock Γ B Tree Tree')
    {𝒢 : Set M.obj} (gen : Generic (levyOrder M δ) 𝒢) :
    HasPreferred e Clock νH ∨ HasPreferred other Clock νH := by
  obtain ⟨clk,abc⟩ : NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ := by
    obtain ⟨_,_,_,_,_,gnd,_⟩ := orig
    exact ⟨gnd.1,gnd.2.1⟩
  obtain ⟨B',gt⟩ := other.gate gate.gap gate.bound
  obtain ⟨L,st⟩ := stock e E
  obtain ⟨L',st'⟩ := stock other B'
  rcases stock_split gate st wood clk low d.start with win|⟨a,q,c,ha,hp,hr⟩
  · exact .inl win
  rcases stock_split gt st' wood clk low' d'.start with win|⟨b,r,i,ka,kp,kr⟩
  · exact .inr win
  obtain ⟨_,av,test⟩ := same_extension gen a₀.inc a₀.stages orig q r
  rcases test with left|right
  · exact (exclude_stock gate st ha hp hr wood seven c abc dk d av left).elim
  exact (exclude_stock gt st' ka kp kr wood seven' i abc dk d' av right).elim

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
