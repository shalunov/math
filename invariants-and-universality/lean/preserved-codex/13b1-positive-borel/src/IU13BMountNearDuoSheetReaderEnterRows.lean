import IU13BMountNearDuoSheetReaderImageReply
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
variable {r₂ : Loom.GStarRound M}

theorem enter_rows (m₀ : AtCut e₁ τ w R Z P f) (rank : M.mem (M.app W δ) Z)
    (codes : M.mem a₁.codes Z) (power : M.mem (M.power a₁.codes) Z)
    (book : Booked e₁ f r₂ d) (cut : Shorter e₁ r₂.k r₂.u d x)
    (link : Link M C d (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) (M.app e₁.payload x) A)
    (sub : M.sub C a₁.codes)
    (law : ReplyLaw M P (M.app f (M.app W δ)) (M.app f a₁.codes) δ (M.app f e₁.atoms.types)
      (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity) (M.app f e₁.payload)
      (M.app f e₁.atoms.subtype) (M.app f p₀.filter) (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) m) :
    RowsFor M A (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity)
      (M.app f e₁.payload) d (M.succ (M.succ r₂.k)) ∧
    ∀ v, M.mem v A → M.atPair (M.app f e₁.atoms.subtype) v r₂.u ∧
      (M.mem m (M.app (M.app f e₁.payload) v) → M.atPair (M.app f p₀.filter) v r₂.u) := by
  have el := m₀.arrow
  have tx := m₀.source
  have tp := m₀.target
  have mp := image_map el tx tp m₀.types power m₀.pay e₁.pm
  obtain ⟨ut,ud,ua,ub⟩ := book.image
  have bc := power_sub_image el tx tp codes power (pair_domain mp ub).2
  have bp := tp _ (el.1.2 _ power).1 _ (pair_domain mp ub).2
  have vl := (el.sub_iff tx tp codes rank).mpr a₁.codes_low
  have tr := el.map_trans tp rank (a₁.stages.trans a₁.inc.1.1 (at_top _ _))
  have lp := (el.1.2 _ rank).1
  have read v (va : M.mem v A) : (M.mem v (M.app f e₁.atoms.types) ∧ M.atPair (M.app f e₁.atoms.arity) v
        (M.succ (M.succ r₂.k)) ∧ ∃ i, M.mem i d ∧ M.atPair (M.app f e₁.atoms.domain) v i ∧
        ∃ y, M.atPair (M.app f e₁.payload) v y ∧ v = M.ordered i (M.ordered (M.succ (M.succ r₂.k)) y)) ∧ M.atPair (M.app f e₁.atoms.subtype) v r₂.u ∧
      (M.mem m (M.app (M.app f e₁.payload) v) → M.atPair (M.app f p₀.filter) v r₂.u) := by
    obtain ⟨i,id,y,yc,eq,h⟩ := link v va
    have h' := cut.2.2.2.2.1 _ h
    have vx := paid_under tr (vl _ (bc _ h'))
    have hx := (ordered_parts tr ((congrArg (fun t => M.mem t (M.app f (M.app W δ))) eq).mp vx)).2
    have yx := (ordered_parts tr hx).2
    have sub' : M.sub y (M.app f a₁.codes) :=
      fun _ a => refill m₀ rank codes (sub _ (yc _ a)) (tr _ yx _ a)
    obtain ⟨vt,vd,ar,py,s,filt⟩ := law _ ut _ book.below ud ua _ bp ub _ vx h' i id _
      (tp _ lp _ hx) _ (tp _ lp _ yx) sub' eq rfl
    exact ⟨⟨vt,ar,i,id,vd,y,py,eq⟩,s,fun a => filt (by rwa [map_at mp py] at a)⟩
  exact ⟨fun _ h => (read _ h).1,fun _ h => (read _ h).2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
