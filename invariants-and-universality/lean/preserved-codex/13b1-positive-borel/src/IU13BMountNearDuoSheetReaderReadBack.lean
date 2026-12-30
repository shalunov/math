import IU13BMountNearDuoSheetReaderIssued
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
open IU16410.ZFCModel.Bank13B2 RankSets
variable {r₂ : Loom.GStarRound M}

theorem nominal_image (m : AtCut e₁ d u R Z P f) (o : Data p₀ I₀ E₀ Z)
    (names : ExactNames e₁) (now : ImageTurn p₀ I₀ E₀ f y r₂)
    (dom : M.atPair (M.app f e₁.atoms.domain) r₂.u k₀) :
    ∃ B, M.atPair (M.app f e₁.payload) r₂.u B ∧
      r₂.u = Rule5.token M k₀ (M.succ r₂.k) B := by
  have read := lift_issuedAs m.arrow m.source m.target o.d2 m.types m.dom m.arity m.pay
    (named_source m.source m.types names)
  have fix := (actual_selected_omega_fixed m.arrow m.source m.target o.d2).1
  rw [fix] at read
  obtain ⟨_,kw,_,ut,ar,_⟩ := now.legal
  have sw := M.laws.infinity.1.2 _ kw
  have kz := (cell m.target (m.arrow.1.2 _ m.dom).1 dom).2
  obtain ⟨B,_,_,_,atB,rfl,eq⟩ := read _ ut _ kz dom _ sw _ (M.laws.infinity.1.2 _ sw) rfl ar
  exact ⟨_,atB,eq⟩

theorem original_mark (m : AtCut e₁ d u R Z P f)
    (marks : M.mem a₁.marks Z) (under : Under a₁ d)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (hit : M.atPair (M.app f a₁.marks) (M.ordered s t) p) :
    M.atPair a₁.marks (M.ordered s t) p := by
  have req := (a₁.reg.1 _).mpr ⟨k,s,t,rfl,kw,sm,tm⟩
  have v := val_at a₁.reg.2.1 req
  obtain ⟨key,code⟩ := cell m.source marks v.1
  obtain ⟨low,small⟩ := under _ _ v.1
  have im : Val M (M.app f a₁.marks) (M.app f (M.ordered s t))
      (M.app f (M.app a₁.marks (M.ordered s t))) :=
    (transport_local (val_code 0 1 2) m.arrow m.source m.target 2
      (push a₁.marks (fun _ => M.ordered s t)) code (fun i _ => push_read marks (fun _ => key) i)).mp v
  rw [m.fixed _ low,m.fixed _ small] at im
  rw [im.unique hit]
  exact v.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
