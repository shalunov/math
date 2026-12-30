import IU13BMountNearDuoMatch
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

variable {Catalog Table mark : M.obj}

def extra (M : ZFCModel.{0}) (νH Table Z : M.obj) :=
  M.ordered (M.succ νH) (M.ordered Table Z)

theorem pushed (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (step : ForwardStep e₁ Γ k s t A τ u d z (provisions e₁ Catalog (extra M νH Table Z))
      α ρ T j f μ V P' f')
    (pr : ProgramAt a₁ (M.succ k) c Require)
    (ht : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (tree : M.mem Tree (M.app Tower νL))
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (cat : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (ut : M.mem u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain u d)
    (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k))) (lt : M.mem τ d)
    (cut : Shorter e₁ k u d x)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (gt : Loom.typeTruth M (M.app e₁.lang u) (M.app a₁.sats (M.succ β)) g (M.app e₁.payload u))
    (moves : MovesAt a₁ β d (M.succ k) g)
    (xe : Entered e₁ f' d k x) (back : Back e₁ f' Catalog Γ νH k s t A u d x) :
    M.mem Z (M.app V μ) ∧ Matched e₁ f' Catalog Table Γ νH k s t A u d x := by
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  obtain ⟨zx,charged⟩ := image stable env reg cf pr ht dh gap kw tree mt cat
  have dd := (pair_domain e₁.dm ud).2
  have td := a₁.inc.1.1.1 _ dd _ lt
  have kd := small_operand stable td reg.strong (M.laws.infinity.1.2 _ kw)
  have tag := in_short pr bt db gm gt kw ut ud ua cut
    (a₁.stages.mono a₁.inc.1.1 (below_top dd) lt _ kd) moves
  have de := (delta env reg step.small).1
  exact ⟨zx,match_rows charged back step.enters xe (by rwa [de]) cut tag⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
