import IU13BMountNearDuoSheetReaderMarkedTape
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
variable {r₂ r₃ : Loom.GStarRound M}

theorem recorded_entry (names : ExactNames e₁)
    (stage : StageLevel p₀ I₀ E₀ d u R Z X f)
    (entry : Tabled e₁ f T B j r₃) (stamp : MarkedReply e₁ r₃.k r₃.w τ) :
    Entered e₁ f τ (M.succ r₃.k) r₃.w := by
  have m := stage.cut
  have st := stage.kit.stock
  have wt := entry.cert.registered
  have dm := image_map m.arrow m.source m.target m.types st.dx m.dom e₁.dm
  have pm := image_map m.arrow m.source m.target m.types st.power m.pay e₁.pm
  have wd := (dm.2 _ wt).2
  have wp := (pm.2 _ wt).2
  have eq := stage.returns.name names st.power (M.laws.infinity.1.2 _ entry.arity)
    wt wd entry.cert.arity wp
  obtain ⟨dom,other⟩ := ordered_inj (M := M) (eq.symm.trans stamp.token)
  have pay := (ordered_inj (M := M) other).2
  rw [dom] at wd
  rw [pay] at wp
  exact ⟨wt,wd,entry.cert.arity,wp⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
