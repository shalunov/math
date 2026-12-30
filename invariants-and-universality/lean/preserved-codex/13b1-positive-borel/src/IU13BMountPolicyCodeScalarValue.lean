import IU13BMountDeriveOrdered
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
variable {Y₁ Z₁ I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁ : M.obj}
variable {D₀ : ZFCModel.{0}}

theorem TowerRead.value (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (m : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c) (dt : M.mem δ θ)
    (ar : M.mem A (M.app W δ)) (dr : M.mem D (M.app W δ)) (gm : M.Map g D A)
    (sa : M.mem s (M.app W α)) (sj : M.mem s (M.app j D)) :
    M.mem (M.app (M.app f g) s) (M.app f A) ∧
    M.app c (M.app (M.app f g) s) = M.app (M.app j g) s := by
  have tr := h.source.height.trans a₀.ord (at_top _ _)
  have fx := h.within dt _ (Rule5.rank_map_mem a₀.inc a₀.stages dr ar gm)
  have dx := h.within dt _ dr
  have ax := h.within dt _ ar
  have fm := elementary_literal_map_image m.arrow tr m.plane.trans dx ax fx gm
  have jm := elementary_literal_map_image h.source.arrow tr h.source.trans dx ax fx gm
  obtain ⟨fa,hit⟩ := fm.2 _ ((m.reflect dx sa).mpr sj)
  refine ⟨fa,?_⟩
  have pt := m.plane.trans _ (m.arrow.1.2 _ fx).1 _ hit
  have big := (m.factor.member _ _ pt (m.arrow.1.2 _ fx).1).mpr hit
  rw [m.square _ fx] at big
  obtain ⟨u,du,pair⟩ := jm.1 _ big
  by_cases eq : s = M.app (M.app f g) s
  · obtain ⟨V,v⟩ := a₀.stages.restrict a₀.inc.1.1 h.below
    have low : M.mem (M.ordered s s) (M.app W α) := by
      have level := a₀.stages.agree v a₀.inc.1.1 (below_top h.below) (at_top _ _)
      rw [level] at sa ⊢
      have q := Rule5.rank_pair_mem h.regular v sa sa
      exact Rule5.rank_pair_mem h.regular v q q
    rw [←eq,m.fixed _ low] at pair
    obtain ⟨e₁,e₂⟩ := ordered_inj (M := M) pair
    rw [←eq,m.fixed _ sa]
    exact e₂.trans (congrArg (M.app (M.app j g)) e₁.symm)
  obtain ⟨v,w⟩ := m.factor.ordered_of_ne m.plane.trans pt eq pair
  rw [m.fixed _ sa] at v
  exact w.trans (congrArg (M.app (M.app j g)) v.symm)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
