import IU13BMountPolicyCodeIssuingGames
import IU13BMountLosRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

theorem TowerRead.agree (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r) (dt : M.mem δ θ)
    (small : M.mem A (M.app W δ)) :
    AgreeOn M (M.app W δ) (M.app R θ) d A := by
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [←h.source.height.agree a₀.stages a₀.ord (below_top dt) (at_top _ _)]
    exact h.source.height.mono a₀.ord (at_top _ _) dt
  obtain ⟨D,prod⟩ := M.cartesian d A
  have square := Rule5.limit_rank_product_object a₀.inc a₀.stages h.tables.crit small prod
  intro f sub
  refine ⟨inc _,fun _ => ?_⟩
  apply Rule5.rank_subset_mem a₀.stages square
  intro p pf
  exact (prod p).mpr (sub p pf)

theorem TowerRead.plane (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) :
    ∃ T U P G f, Plane M (M.app R θ) d α E F H T U P G ∧
      Elementary M (M.app R θ) P f ∧ Constants M (M.app R θ) d G M.omega P f := by
  have src := initial_stock a₀.inc.2.2.1 a₀.inc.2.1 a₀.stages
  have wt := a₀.ord.1 _ dt _ a₀.inc.2.1
  have dst := initial_stock cf wt h.source.height
  have fiber := lists_fiber src.toFiniteCore src.bounds src.lists h.tables.supp h.tables.book
    h.tables.cylinders h.tables.complete
  obtain ⟨T,U,P,G,carrier⟩ := actual_carrier (M.app R θ) E fiber
  have same := h.agree dt h.tables.crit
  have self : M.sub d d := fun _ a => a
  have bound := a₀.ord.1 _ dt _ (a₀.inc.1.1.1 _ h.below _ h.past)
  have kt := h.source.height.ordinals a₀.ord (at_top _ _) _ bound
  have plane := h.tables.plane carrier dst.toLocal dst.bounds kt src.toLocal same self
  obtain ⟨f,el,co⟩ := Los.initial_embedding cf wt h.source.height bound plane
    (h.tables.coordinates.agrees same self) h.regular.2.1
  exact ⟨T,U,P,G,f,plane,el,co⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
