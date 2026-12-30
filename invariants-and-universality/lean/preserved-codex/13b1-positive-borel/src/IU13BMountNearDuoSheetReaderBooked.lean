import IU13BMountNearDuoSheetReaderReadBack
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

structure Booked (e₁ : Equipped a₁ Tree Subtype High Cap) (f : M.obj)
    (r₂ : Loom.GStarRound M) (i : M.obj) : Prop where
  below : M.mem i δ
  original : M.mem r₂.u e₁.atoms.types
  domain : M.atPair e₁.atoms.domain r₂.u i
  arity : M.atPair e₁.atoms.arity r₂.u (M.succ (M.succ r₂.k))
  key : r₂.u = Rule5.token M i (M.succ r₂.k) (M.app e₁.payload r₂.u)
  node : e₁.atoms.node r₂.u r₂.s r₂.t
  image : Entered e₁ f i (M.succ r₂.k) r₂.u

theorem booked (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (env : Envelope a₁ α ρ d T j f U μ V P' f')
    (m : AtCut e₁ d u R (M.app V μ) P' f') (o : Data p₀ I₀ E₀ (M.app V μ))
    (names : ExactNames e₁) (now : ImageTurn p₀ I₀ E₀ f' y r₂)
    (dom : M.atPair (M.app f' e₁.atoms.domain) r₂.u k₀)
    (bd : M.mem k₀ (M.app f' δ)) : Booked e₁ f' r₂ k₀ := by
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  obtain ⟨B,pb,eq⟩ := nominal_image m o names now dom
  obtain ⟨_,kw,tm,ut,ar,_,_,sm,_,node,_⟩ := now.legal
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨kd,orig,originalDom,a,pay⟩ := return_token (e₁ := e₁) env reg ad cf sw bd ut pb eq
  have val := map_at e₁.pm pay
  subst B
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have bit : (shiftedAtoms e₁ f').X = M.two := by
    change M.app f' e₁.atoms.X = _
    rw [e₁.bx]
    exact (m.nat tw).2
  rw [bit] at sm
  obtain ⟨p,mark,hit⟩ := node
  have old := original_mark m o.d11 (fun _ _ h => reg.mark_rank (a₁ := a₁) h) kw sm tm mark
  have pm := image_map m.arrow m.source m.target m.types (Envelope.power_code env reg) m.pay e₁.pm
  rw [map_at pm pb] at hit
  exact ⟨kd,orig,originalDom,a,eq,(e₁.auth _ _ _).mpr ⟨p,old,hit⟩,ut,dom,ar,pb⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
