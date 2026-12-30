import IU13BMountNearAllSign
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
theorem Returned.stage
    (ans : Returned e₁ f₀ Catalog r₁.k r₁.s r₁.t X d x y ξ w)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (seven : RuleSeven e₁) (kw : M.mem r₁.k M.omega)
    (raised : Raised a₁ α ρ d T j f) (ad : M.mem α δ)
    (xr : M.mem ξ ρ) (wr : M.mem w (M.app W ρ)) (Z : M.obj) :
    ∃ μ V P' f', Staged e₁ Z α ρ d T j f μ V P' f' ξ w r₁ := by
  obtain ⟨P,reg⟩ := raised.region cf dt ad
  obtain ⟨μ,V,P',f',env⟩ := raised.enclose cf dt ad
    (M.ordered e₁.atoms.high (M.ordered e₁.atoms.cap (packArena e₁ Z)))
  obtain ⟨entry,hi,cap,moved,packed⟩ := ans.carry cf dt seven kw env ad xr wr
  have held : Envelope a₁ α ρ d T j f (packArena e₁ Z) μ V P' f' := {env with keeps := packed}
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  unfold packArena at packed
  obtain ⟨zx,rest⟩ := ordered_parts tr packed
  obtain ⟨cx,mx⟩ := ordered_parts tr (ordered_parts tr rest).1
  have first := reg.enter cf xr (M.laws.infinity.1.2 _ kw) ans.registered wr ans.token
  exact ⟨μ,V,P',f',held,zx,entry,moved,hi,cap,env.node reg cf first mx cx ans.blank,
    env.node reg cf first mx cx ans.current⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
