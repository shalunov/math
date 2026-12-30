import IU13BMountNearMarkBack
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

variable {Catalog : M.obj}
structure Returned (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f Catalog k s t X d x y ξ w : M.obj) : Prop where
  above : M.mem y ξ
  past : M.mem d ξ
  small : M.mem ξ δ
  registered : M.mem w e₁.atoms.types
  dom : M.atPair e₁.atoms.domain w ξ
  arity : M.atPair e₁.atoms.arity w (M.succ (M.succ k))
  token : w = Rule5.token M ξ (M.succ k) (M.app e₁.payload w)
  blank : e₁.atoms.node w M.empty M.empty
  current : e₁.atoms.node w s t
  high : M.atPair e₁.atoms.high w (M.succ k)
  cap : M.atPair e₁.atoms.cap w (M.succ k)
  entry : Entered e₁ f ξ (M.succ k) w
  exceeds : M.atPair (M.app f e₁.atoms.exceeds) w x
  elastic : ElasticRead M (M.app f e₁.payload) (M.app f e₁.atoms.arity)
    (M.app f a₁.largest) (M.app f a₁.inside) (M.app f a₁.inacc) (M.app f a₁.stretch) w
  lower : LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree)
    k X (M.app f νL) (triple M (M.app f νL)) w ξ (M.app e₁.payload w) (M.succ (M.succ k))

variable {root mark : M.obj}

def Back (e₁ : Equipped a₁ Tree Subtype High Cap) (f Catalog Γ νH k s t A u d x : M.obj) :=
  ∃ X, M.Map X k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
    M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH) ∧
    ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog k s t X d x y ξ w

theorem CofinalAnswers.back
    (ans : CofinalAnswers e₁ f' Catalog Γ νH k s t A u d x root mark)
    (step : ForwardStep e₁ Γ k s t A τ u d z (provisions e₁ Catalog Z) α ρ T j f μ V P' f')
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (seven : RuleSeven e₁) (kw : M.mem k M.omega) :
    Back e₁ f' Catalog Γ νH k s t A u d x := by
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  obtain ⟨fix,_⟩ := delta env reg step.small
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨_,a⟩ := ordered_parts tr step.param
  obtain ⟨_,b⟩ := ordered_parts tr a
  obtain ⟨hx,c⟩ := ordered_parts tr b
  obtain ⟨cx,_⟩ := ordered_parts tr c
  obtain ⟨X,xm,sub,hit,lo,hi,all⟩ := ans
  refine ⟨X,xm,sub,hit,lo,hi,?_⟩
  intro y yd
  obtain ⟨ξ,sd,ys,ds,w,wt,wd,wa,hh,ch,ex,el,b',_,pb,rb,mb,rfl,eq,rec₀⟩ :=
    all y (by rwa [fix])
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨dd,orig,dom,ar,pay⟩ := return_token env reg step.small cf sw sd wt pb eq
  have val := map_at e₁.pm pay
  subst b'
  have ent : Entered e₁ f' ξ (M.succ k) w := ⟨wt,wd,wa,pb⟩
  obtain ⟨high,cap⟩ := return_checks env reg cf seven sw orig ent hx cx hh ch
  exact ⟨ξ,w,ys,ds,dd,orig,dom,ar,eq,(e₁.auth _ _ _).mpr ⟨_,rt,rb⟩,
    (e₁.auth _ _ _).mpr ⟨_,mt,mb⟩,high,cap,ent,ex,el,rec₀⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
