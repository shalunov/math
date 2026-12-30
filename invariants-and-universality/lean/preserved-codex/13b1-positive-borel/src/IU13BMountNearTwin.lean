import IU13BMountNearDouble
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

def Twin (e₁ : Equipped a₁ Tree Subtype High Cap) (f Γ νH k s t A u : M.obj) :=
  ∃ X, M.Map X k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
    M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH)

theorem Envelope.power_code
    (env : Envelope a₁ α ρ τ T j f U μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f) :
    M.mem (M.power a₁.codes) (M.app V μ) := by
  have cx := reg.inside a₁ a₁.codes_low
  obtain ⟨i,it,sub⟩ := (a₁.lev.2 _ (at_top _ _) _).mp cx
  refine (env.lev.2 _ (at_top _ _) _).mpr ⟨θ,env.above,?_⟩
  rw [env.lev.agree a₁.lev env.cf.1.1 (below_top env.above) (at_top _ _)]
  intro x h
  exact (a₁.lev.2 _ (at_top _ _) _).mpr ⟨i,it,fun _ y => sub _ ((M.laws.power_spec _ _).mp h _ y)⟩

theorem ForwardStep.twin
    (step : ForwardStep e₁ Γ k s t A τ u d z Z α ρ T j f μ V P' f')
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (kw : M.mem k M.omega) (ht : M.mem (M.succ νH) (M.succ θ))
    (node : e₁.atoms.node u s t) : Twin e₁ f' Γ νH k s t A u := by
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  obtain ⟨_,_,sx,_,_,px,_⟩ := reg.tables e₁ cf
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  have pm := image_map env.arrow tr env.trans (env.includes _ sx) (Envelope.power_code env reg)
    (env.includes _ px) e₁.pm
  obtain ⟨X,xm,sub,hit,η,H,Sat,C,b,h,eq,rh,ss,lc,pb,hm,sl,truth⟩ := step.node
  obtain ⟨m,_,mb⟩ := (e₁.auth u s t).mp node
  have bb := (map_at pm step.enters.2.2.2).symm.trans (map_at pm pb)
  have lo : Live M M.empty M.omega (M.app f' Tower) (M.app f' a₁.sats) (M.app f' e₁.lang)
      (M.app f' e₁.payload) (M.app f' Tree) k X u (M.app f' νL) :=
    ⟨η,H,Sat,C,b,h,eq,rh,ss,lc,pb,hm,sl,truth,m,bb ▸ mb⟩
  exact ⟨X,xm,sub,hit,lo,image_mirrors (e₁ := e₁) env reg cf agree present kw ht _ _ hit xm u lo⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
