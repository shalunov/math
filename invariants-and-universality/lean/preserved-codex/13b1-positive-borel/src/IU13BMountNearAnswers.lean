import IU13BMountNearImageLaw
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

variable {Catalog root mark : M.obj}

def Shorter (e : Equipped a₀ Tree Subtype High Cap) (k u d x : M.obj) :=
  M.mem x e.atoms.types ∧ M.atPair e.atoms.domain x d ∧ M.atPair e.atoms.arity x (M.succ k) ∧
    x = Rule5.token M d k (M.app e.payload x) ∧
    RawCut M M.omega a₀.F (M.succ k) (M.app e.payload u) (M.app e.payload x)

theorem make_short (wood : Woodin M δ)
    (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k))) (kw : M.mem k M.omega)
    (gt : Loom.typeTruth M (M.app e.lang u) S g (M.app e.payload u)) :
    ∃ x, Shorter e k u d x := by
  obtain ⟨x,xt,xd,xa,eq,cut,_⟩ := e.short_type wood ut ud ua kw gt
  exact ⟨x,xt,xd,xa,eq,(rawCut_iff a₀ ((M.laws.power_spec _ _).mp (e.pm.2 _ ut).1)).mpr cut⟩

def CofinalAnswers (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f Catalog Γ νH k s t A u d x root mark : M.obj) :=
  ∃ X, M.Map X k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
    M.mem (M.ordered (M.ordered s t) X) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) k X u (M.app f νH) ∧
    ∀ y, M.mem y (M.app f δ) →
      Grant M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree) k (M.app f νL)
        (triple M (M.app f νL)) (M.succ k) (M.succ (M.succ k)) (M.app f δ)
        (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity)
        (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap) (M.app f e₁.atoms.exceeds)
        (M.app f a₁.largest) (M.app f a₁.inside) (M.app f a₁.inacc) (M.app f a₁.stretch)
        root mark X d x y

theorem OnImage.answers
    (law : OnImage e₁ f Catalog Γ νH k s t root mark)
    (tw : Twin e₁ f Γ νH k s t A u)
    (ue : Entered e₁ f d (M.succ k) u) (xe : Entered e₁ f d k x)
    (dd : M.mem d (M.app f δ)) (cut : Shorter e₁ k u d x) :
    CofinalAnswers e₁ f Catalog Γ νH k s t A u d x root mark := by
  obtain ⟨X,xm,sub,hit,low,high⟩ := tw
  exact ⟨X,xm,sub,hit,low,high,law _ hit xm _ ue.1 _ dd _ xe.1
    ⟨ue.2.1,xe.2.1,ue.2.2.1,xe.2.2.1,high,_,_,ue.2.2.2,xe.2.2.2,cut.2.2.2.2⟩⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
