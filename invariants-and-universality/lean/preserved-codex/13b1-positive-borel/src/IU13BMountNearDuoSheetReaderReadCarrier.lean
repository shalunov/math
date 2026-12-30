import IU13BMountNearDuoSheetReaderShortTerms
import IU13BMountCollapse
import IU13BMountWindow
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
variable {Q : M.obj}

theorem read_carrier (terms' : Terms M Q i ρ E U)
    (ev : M.Map g U B) (all : M.Onto g U B) (tr : M.isTrans B)
    (read : ∀ p q, M.mem p U → M.mem q U →
      (ShortExtenderRead M F p q false ↔ M.mem (M.app g p) (M.app g q))) :
    ∃ J, Carrier M Q i ρ E F U J B g := by
  obtain ⟨J,h⟩ := actual_short_test_graph (P := U) (E₂ := F) false
  have r : M.Rel U U J (fun p q => M.mem (M.app g p) (M.app g q)) :=
    ⟨h.1,fun _ _ a b => (h.2 _ _ a b).trans (read _ _ a b)⟩
  have b := collapse_pullback tr ev all r
  refine ⟨J,terms',h,b.wf,⟨fun _ d => d,LevyGraph.of_map ev,fun _ _ _ a _ => a,?_⟩,all⟩
  intro x a e y
  rw [←map_at ev e,b.law x (pair_domain ev e).1]
  constructor
  · rintro ⟨p,px,rfl⟩
    exact ⟨p,b.dom _ _ px,px,(ev.2 _ (b.dom _ _ px)).2⟩
  rintro ⟨p,_,px,py⟩
  exact ⟨p,px,map_at ev py⟩

theorem chart_map (m : M.Map G T P) (sub : M.sub U T)
    (sur : ∀ x, M.mem x B ↔ ∃ p, M.mem p U ∧ M.app G p = x) :
    ∃ g, M.Map g U B ∧ M.Onto g U B ∧ ∀ p, M.mem p U → M.app g p = M.app G p := by
  obtain ⟨J,r⟩ := M.relate U B (M.env G) (fun v => M.atPair (v 2) (v 0) (v 1)) (by sets16410)
  change M.Rel U B J (M.atPair G) at r
  obtain ⟨g,h,e⟩ := select r (fun p pu => ⟨_,(sur _).mpr ⟨_,pu,rfl⟩,(m.2 _ (sub _ pu)).2⟩)
  have agree p pu := (map_at m (e p pu)).symm
  refine ⟨g,h,?_,agree⟩
  intro x xb
  obtain ⟨p,pu,rfl⟩ := (sur x).mp xb
  exact ⟨p,pu,agree _ pu⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


