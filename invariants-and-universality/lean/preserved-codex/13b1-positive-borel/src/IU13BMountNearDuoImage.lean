import IU13BMountNearDuoOriginal
import IU13BMountNearDuoPush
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

variable {Table Catalog mark : M.obj}

def Charged (e₁ : Equipped a₁ Tree Subtype High Cap) (f Table Γ νH k s t c : M.obj) :=
  Governs M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang) (M.app f e₁.payload)
    (M.app f Table) (M.app f Tree) k (M.app f νH) (M.succ (M.app f νH))
    (M.succ k) (M.succ (M.succ k)) (M.app f δ) (M.app f e₁.atoms.types)
    (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity) a₁.F (M.app f Γ) (M.ordered s t)
    (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (operand a₁ (M.succ k)) c

theorem image (stable : Stable a₁)
    (env : Envelope a₁ α ρ τ T j f (takeAlong a₁ Tree Γ A (provisions e₁ Catalog
      (M.ordered (M.succ νH) (M.ordered Table Z)))) μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f) (cf : M.Cofinality θ θ)
    (pr : ProgramAt a₁ (M.succ k) c Require)
    (ht : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (tree : M.mem Tree (M.app Tower νL))
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (cat : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g)) :
    M.mem Z (M.app V μ) ∧ Charged e₁ f' Table Γ νH k s t c := by
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨prov,t₀⟩ := ordered_parts tr env.keeps
  obtain ⟨hh,tail₀⟩ := ordered_parts tr (ordered_parts tr prov).1
  obtain ⟨tbl,zu⟩ := ordered_parts tr tail₀
  obtain ⟨tw,t₁⟩ := ordered_parts tr t₀
  obtain ⟨sa,t₂⟩ := ordered_parts tr t₁
  obtain ⟨tx,t₃⟩ := ordered_parts tr t₂
  obtain ⟨gx,_⟩ := ordered_parts tr t₃
  obtain ⟨dx,_,sx,dom,ar,px,lx⟩ := reg.tables e₁ cf
  have ou := env.includes _ reg.src.nat
  have hu := tr _ hh _ (at_top _ _)
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have om := reg.lev.ordinals reg.inc.1.1 (below_top td) _ reg.strong.2.1
  obtain ⟨pair,_⟩ := reg.mark_rank (a₁ := a₁) mt
  have raw := raw_small a₁ td reg.strong
  have low x (h : M.mem x (M.app W τ)) :=
    env.includes _ (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) td _ h))
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have kd := small_operand stable td reg.strong sw
  have cd : M.mem c (M.app W τ) := by
    obtain ⟨W',lev⟩ := a₁.stages.restrict a₁.inc.1.1 td
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top td) (at_top _ _)]
    exact lev.trans reg.strong.1.1 (at_top _ _) _ (parse_raw_rank reg.strong lev a₁.sy) _ pr.1.1
  have zw := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ zw
  have lw := (a₁.addr.enc.2 _ zw).1
  have rw₁ := (a₁.addr.enc.2 _ ow).1
  have up := lift_governs env.arrow tr env.trans (tr _ ou _ zw) ou
    tw sa (env.includes _ lx) (env.includes _ px) tbl tx (tr _ ou _ kw) hu hh
    (tr _ ou _ sw) (tr _ ou _ dw) (env.includes _ dx) (env.includes _ sx)
    (env.includes _ dom) (env.includes _ ar) (low _ raw) gx (low _ pair)
    (tr _ ou _ lw) (tr _ ou _ rw₁) (low _ kd) (low _ cd)
    (original pr ht dh gap kw tree (reg.lev.mono reg.inc.1.1 (at_top _ _) td _ kd) cat)
  rw [env.natural reg zw,env.fixed reg om,env.natural reg kw,next_image env.arrow tr env.trans hh,
    env.natural reg sw,env.natural reg dw,env.fixed reg raw,env.fixed reg pair,env.natural reg lw,
    env.natural reg rw₁,env.fixed reg kd,env.fixed reg cd] at up
  exact ⟨zu,up⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
