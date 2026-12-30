import IU13BMountNearDuoSheetReaderCompositeReturns
import IU13BMountNearDuoSheetReaderBookedReturn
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

structure StageContext (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R Z : M.obj) : Prop where
  stock : Supplies p₀ I₀ E₀ Z
  rows : PolicyRows p₀ Z
  labels : M.mem p₀.labels Z
  stages : M.mem W Z
  rank : M.mem (M.app W δ) Z
  names : M.mem a₁.names Z
  codes : M.mem a₁.codes Z
  under : Under a₁ d
  entry : M.mem u Z
  packet : M.mem R Z

structure StageLevel (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R Z P f : M.obj) : Prop where
  kit : StageContext p₀ I₀ E₀ d u R Z
  cut : AtCut e₁ d u R Z P f
  fix : M.app f δ = δ
  small : M.sub (M.app f (M.app W δ)) (M.app W δ)

theorem start_level (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (stage : Staged e₁ (full_box p₀ h₀ r₁ (pack p₀ I₀ E₀ (cache p₀ I₀ E₀ U))) α ρ d T j f μ V P' f' τ w r₁)
    (stock : Supplies p₀ I₀ E₀ (M.app V μ)) (m : AtCut e₁ d r₁.u R (M.app V μ) P' f') :
    StageLevel p₀ I₀ E₀ d r₁.u R (M.app V μ) P' f' := by
  have env := stage.held
  obtain ⟨_,reg⟩ := env.original.region cf dt ad
  obtain ⟨fix,sub⟩ := delta env reg ad
  have rows := policy_rows m.source stage.keeps
  have extra := (act_rows m.source (offered_parts m.source stage.keeps).1).2
  obtain ⟨area,lm,_,_⟩ := offered_parts m.source extra
  have wx := (ordered_parts m.source (packed m.source (packed m.source area).2).2).1
  exact ⟨⟨stock,rows,lm,wx,env.includes _ reg.rank,env.includes _ (reg.inside a₁ a₁.names_low),
    env.includes _ (reg.inside a₁ a₁.codes_low),fun _ _ h => reg.mark_rank (a₁ := a₁) h,m.ux,m.rx⟩,
    m,fix,sub⟩

variable {N : M.obj}

theorem next_level (now : StageLevel p₀ I₀ E₀ d u R Z X f)
    (m : AtCut e₁ d u R Z N h) (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (rest : M.sub K (M.app W δ))
    (oi : M.mem M.omega ρ) (id : M.mem i δ) (rd : M.mem ρ δ)
    (land : Landed M X P C Y j i ρ K l t L N g) :
    StageLevel p₀ I₀ E₀ d u R Z N h ∧ Returns e₁ d u R Z N h (M.app W d) := by
  have kit := now.kit
  have ok := composite_returns now.cut m comp kit.stock.dx kit.stages kit.rank kit.names kit.codes
    now.fix now.small rest oi id rd land
  exact ⟨⟨kit,m,ok.still,ok.sub⟩,ok⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
