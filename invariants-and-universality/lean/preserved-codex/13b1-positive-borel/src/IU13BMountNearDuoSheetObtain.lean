import IU13BMountNearDuoSheetImage
import IU13BMountNearDuoSheetTrueRanks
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
theorem obtain_issue (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (step : ForwardStep e₁ Γ k s t A τ u d z (provisions e₁ Catalog (extra M νH Table Z))
      α ρ T j f μ V P' f')
    (cut : Inaccessible M z) (lev : levels M z F) (dz : M.mem d z) (zd : M.mem z δ)
    (xe : Entered e₁ f' d k x)
    (vm : M.Map X k (M.app f' Γ)) (hit : M.mem (M.ordered (M.ordered s t) X) (M.app f' Tree))
    (hi : LowerRecord M M.empty M.omega (M.app f' Tower) (M.app f' a₁.sats) (M.app f' e₁.lang)
      (M.app f' e₁.payload) (M.app f' Table) (M.app f' Tree) k X (M.app f' νH)
      (M.succ (M.app f' νH)) x d (M.app e₁.payload x) (M.succ k))
    (ans : Returned e₁ f' Catalog k s t X d x y ξ w) :
    Issue M P' M.omega δ (M.app F z) (M.app F d) z d w (M.app f' a₁.codes) (M.succ (M.succ k))
      p (M.app a₁.enc M.empty) (key a₁ (M.succ k)) (M.app e₁.payload x) := by
  have env := step.held
  have law := image_offers names wood stable cf dt bt db gap kw full tbl step
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  have tp := env.trans
  obtain ⟨_,t₀⟩ := ordered_parts tr env.keeps
  obtain ⟨_,t₁⟩ := ordered_parts tr t₀
  obtain ⟨_,t₂⟩ := ordered_parts tr t₁
  obtain ⟨tx,_⟩ := ordered_parts tr t₂
  have xu := (ordered_parts tp (tp _ (env.arrow.1.2 _ tx).1 _ hit)).2
  obtain ⟨_,_,st,_,_,pay,_⟩ := reg.tables e₁ cf
  have pp := (env.arrow.1.2 _ (env.includes _ pay)).1
  have px := (ordered_parts tp (tp _ pp _ xe.2.2.2)).2
  have wp := tp _ (env.arrow.1.2 _ (env.includes _ st)).1 _ ans.entry.1
  have ww : M.mem (M.ordered ξ (M.ordered (M.succ (M.succ k)) (M.app e₁.payload w))) P' :=
    (congrArg (fun v => M.mem v P') ans.token).mp wp
  have wu := (ordered_parts tp ww).2
  obtain ⟨ina,au,ra,bu,rb⟩ := true_ranks env step.high cut lev dz
  exact law X xu vm x xe.1 d (a₁.inc.1.1.1 _ zd _ dz) xe.2.1 xe.2.2.1 _ px hi
    w ans.entry.1 ξ ans.small ans.past ans.entry.2.1 ans.entry.2.2.1
    _ (ordered_parts tp wu).2 _ wu ans.token rfl ans.lower z zd dz ina _ au _ bu ra rb
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
