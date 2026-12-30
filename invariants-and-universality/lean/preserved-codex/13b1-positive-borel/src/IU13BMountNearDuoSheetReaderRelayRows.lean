import IU13BMountNearDuoSheetReaderEnterRows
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
theorem relay_rows (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (real : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g) (ax : M.mem A X) (ix : M.mem i X) (qw : M.mem q M.omega)
    (rows : RowsFor M A (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity)
      (M.app f e₁.payload) i (M.succ q))
    (eq : v = Rule5.token M ξ q (M.app e₁.payload v)) (hit : M.mem v (M.app g A)) :
    Entered e₁ h ξ q v ∧ M.mem ξ (M.app g i) := by
  have nw := M.laws.infinity.1.2 _ qw
  obtain ⟨nx,fix⟩ := m₀.nat nw
  have sx := (m₀.arrow.1.2 _ nx).1
  have stay := (real _ nx).symm.trans (m₁.nat nw).2
  rw [fix] at sx stay
  have el := m₀.arrow.1.2
  have law := lift_rowsFor step m₀.target m₁.target ax (el _ m₀.types).1 (el _ m₀.dom).1
    (el _ m₀.arity).1 (el _ m₀.pay).1 ix sx rows
  rw [←real _ m₀.types,←real _ m₀.dom,←real _ m₀.arity,←real _ m₀.pay,stay] at law
  obtain ⟨vt,va,t,ti,vd,b,vb,word⟩ := law _ hit
  obtain ⟨e,r⟩ := ordered_inj (M := M) (eq.symm.trans word)
  have eq' := (ordered_inj (M := M) r).2
  subst t b
  exact ⟨⟨vt,vd,va,vb⟩,ti⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
