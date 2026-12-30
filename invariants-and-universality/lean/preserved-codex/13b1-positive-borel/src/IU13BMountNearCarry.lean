import IU13BMountNearBack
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

variable {Catalog f₀ : M.obj}
theorem Returned.carry
    (ans : Returned e₁ f₀ Catalog k s t X d x y ξ w)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (seven : RuleSeven e₁) (kw : M.mem k M.omega)
    (env : Envelope a₁ α ρ d T j f (M.ordered e₁.atoms.high (M.ordered e₁.atoms.cap Z)) μ V P' f')
    (ad : M.mem α δ) (xr : M.mem ξ ρ) (wr : M.mem w (M.app W ρ)) :
    Entered e₁ f' ξ (M.succ k) w ∧
    M.atPair (M.app f' e₁.atoms.high) w (M.succ k) ∧
    M.atPair (M.app f' e₁.atoms.cap) w (M.succ k) ∧
    M.mem ξ (M.app f' d) ∧ M.mem Z (M.app V μ) := by
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨hx,rest⟩ := ordered_parts tr env.keeps
  obtain ⟨cx,zx⟩ := ordered_parts tr rest
  have sw := M.laws.infinity.1.2 _ kw
  have entered := reg.enter cf xr sw ans.registered wr ans.token
  have edge := env.holds reg cf entered
  have pair : M.mem (M.ordered ξ (M.ordered (M.succ (M.succ k)) (M.app e₁.payload w))) (M.app W ρ) :=
    (congrArg (fun b => M.mem b (M.app W ρ)) ans.token).mp wr
  have cut := reg.lev.trans reg.inc.1.1 (below_top reg.small)
  have bp := (ordered_parts cut (ordered_parts cut pair).2).2
  obtain ⟨hi,cap⟩ := env.seven reg cf entered seven bp sw ans.registered hx cx ans.high ans.cap
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have dx := reg.src.trans _ reg.rank _ (reg.lev.ordinals reg.inc.1.1 (at_top _ _) _ dd)
  refine ⟨edge,hi,cap,?_,zx⟩
  rw [←env.eq _ dx]
  exact reg.moves _ xr

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
