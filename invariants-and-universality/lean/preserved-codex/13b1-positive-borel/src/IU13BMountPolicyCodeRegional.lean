import IU13BMountDeriveCoverRank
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

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

structure Regional (M : ZFCModel.{0}) (δ W Z P d ρ f : M.obj) : Prop where
  inc : Inaccessible M δ
  lev : levels M δ W
  strong : Inaccessible M d
  reg : Inaccessible M ρ
  past : M.mem d ρ
  small : M.mem ρ δ
  src : Stocked M Z
  rank : M.mem (M.app W δ) Z
  arrow : Elementary M Z P f
  trans : M.isTrans P
  fixed : ∀ x, M.mem x (M.app W d) → M.app f x = x
  covered : M.sub (M.app W ρ) P
  large : M.sub (M.app W ρ) (M.app f (M.app W d))
  moves : M.sub ρ (M.app f d)

theorem Raised.region (raised : Raised a₀ α ρ d T j f)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ) :
    ∃ P, Regional M δ W (M.app Tower θ) P d ρ f := by
  obtain ⟨V,j₀,E',F',H',K,l,r,T',U',P',G,lev,top,sup,_,_,s⟩ := raised
  have h := s.source
  have rd := a₀.inc.1.1.1 _ ad _ h.below
  have dd := a₀.inc.1.1.1 _ rd _ h.past
  have dt' := a₀.ord.1 _ dt _ dd
  have ka := h.cut.1.1.1 _ h.below _ h.past
  have wt := a₀.ord.1 _ dt _ a₀.inc.2.1
  refine ⟨P',a₀.inc,a₀.stages,h.strong,h.regular,h.past,rd,initial_stock cf wt a₀.lev,
    ?_,s.arrow,s.plane.trans,?_,?_,?_,s.jump⟩
  · rw [←a₀.lev.agree a₀.stages a₀.ord (below_top dt) (at_top _ _)]
    exact (a₀.lev.2 _ (at_top _ _) _).mpr ⟨δ,dt,fun _ m => m⟩
  · intro x xd
    rw [←a₀.lev.agree a₀.stages a₀.ord (below_top dt) (below_top dd)] at xd
    exact s.arrow.fix_level a₀.lev a₀.ord ⟨h.strong.1,.inr h.strong.2.1⟩
      (below_top dt') s.plane.trans s.fixes xd
  · rw [←sup]
    exact s.covered
  rw [←sup,a₀.stages.agree lev a₀.inc.1.1 (below_top ad) (below_top ka)]
  exact s.cover_critical

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
