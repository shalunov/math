import IU13BMountPolicyCodeQuotientRows
import IU13BMountExactChart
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

theorem TowerRead.within (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r) (dt : M.mem δ θ) :
    M.sub (M.app W δ) (M.app R θ) := by
  rw [←h.source.height.agree a₀.stages a₀.ord (below_top dt) (at_top _ _)]
  exact h.source.height.mono a₀.ord (at_top _ _) dt

theorem TowerRead.chart (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (m : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c) (dt : M.mem δ θ)
    (small : M.mem L (M.app W δ)) (tr : M.isTrans L) (kl : M.sub d L) :
    ∃ V I, IssuerChart M (M.app W δ) d L α E F G V I (M.app f L) := by
  have src := initial_stock a₀.inc.2.2.1 a₀.inc.2.1 a₀.stages
  have same := h.agree dt small
  have lx := h.within dt _ small
  have co := m.constants.values _ lx
  obtain ⟨V,vy,w⟩ := src.bounded_chart src.bounds h.tables.crit small h.tables.supp h.tables.unary kl
  have w' := agrees_chart w same
  have sub := low_sub m.plane.terms w' (m.plane.loc.trans _ lx)
  have win := m.plane.window lx h.regular.2.1 co
  obtain ⟨I,im,ig⟩ := IU13B.ModelBT.Wadge.restrict_map m.plane.map sub
  have val p (pv : M.mem p V) : M.app G p = M.app I p := map_at m.plane.map (ig _ (im.2 _ pv).2)
  have ir : M.Map I V (M.app f L) := by
    refine ⟨im.1,?_⟩
    intro p pv
    exact ⟨(win _).mpr ⟨p,(w' p).mp pv,val _ pv⟩,(im.2 _ pv).2⟩
  have onto : M.Onto I V (M.app f L) := by
    intro x xl
    obtain ⟨p,r,rfl⟩ := (win _).mp xl
    have pv := (w' p).mpr r
    exact ⟨p,pv,(val _ pv).symm⟩
  have tr' := m.arrow.map_trans m.plane.trans lx tr
  have bound := Rule5.transitive_image_rank a₀.inc a₀.stages vy ir onto tr'
  exact h.tables.exact_chart m.plane.toCarrier m.plane.loc m.plane.bounds m.plane.crit lx
    src.toLocal src.bounds small tr same kl h.regular.2.1 co bound (fun _ u => u)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
