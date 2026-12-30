import IU13BMountDeriveFixedFactor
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
open RankSets

structure ShortIssuer (M : ZFCModel.{0}) (X Y j W d α E F H T U P G f c : M.obj) : Prop where
  plane : Plane M X d α E F H T U P G
  arrow : Elementary M X P f
  constants : Constants M X d G M.omega P f
  factor : Derived.Factor M X Y j d α E G P c
  square : ∀ x, M.mem x X → M.app c (M.app f x) = M.app j x
  covered : M.sub (M.app W α) P
  fixed : ∀ x, M.mem x (M.app W α) → M.app c x = x

theorem TowerRead.quotient (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (ina : Inaccessible M d) :
    ∃ T U P G f c, ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c := by
  obtain ⟨T,U,P,G,f,m,el,co⟩ := h.plane cf dt
  obtain ⟨_,_,_,_,kit⟩ := h.source.finite.kit
  obtain ⟨c,fac⟩ := kit.factor m
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [←h.source.height.agree a₀.stages a₀.ord (below_top dt) (at_top _ _)]
    exact h.source.height.mono a₀.ord (at_top _ _) dt
  have ad := h.below
  have a := a₀.inc
  have cut := inaccessible_no_last_rank a _ (inaccessible_no_last_rank a _ (inaccessible_no_last_rank a _ ad))
  have b : M.mem α (supportCutoff α) := below_top (below_top (at_top _ _))
  have load : M.sub (M.app W α) Y := by
    rw [←h.source.height.agree a₀.stages a₀.ord (below_top dt) (below_top ad)]
    exact fun _ u => h.source.inside _ (h.source.height.mono a₀.ord
      (below_top (a₀.ord.1 _ dt _ cut)) b _ u)
  have jo := kit.elem.map_ordinal kit.trans kit.crit ina.1.1
  have all := kit.cover m fac a a₀.stages ina (a.1.1.1 _ ad _ h.past) ad h.regular
    inc load (jo.1 _ h.source.jump _ b)
  obtain ⟨inside,fix⟩ := fac.fixes m.trans (a₀.stages.trans a.1.1 (below_top ad)) all
  exact ⟨T,U,P,G,f,c,m,el,co,fac,fun _ x => kit.square m fac co h.regular.2.1 x,inside,fix⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
