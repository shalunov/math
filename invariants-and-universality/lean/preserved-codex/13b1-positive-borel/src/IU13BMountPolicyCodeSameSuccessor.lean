import IU13BMountPolicyCodeUnaryReached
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

variable {O₁ N₁ D₁ P₁ F₁ L₁ J₁ Q₁ S₁ C₁ B₁ : M.obj}
variable (o : SelectedOriginal M (M.app W δ) Signed d α θ A R Y j I₁ O₁ N₁ D₁ P₁ F₁
  L₁ J₁ Q₁ S₁ T₁ C₁ B₁ f₁)
variable (tower : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
variable (src : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c)

include o tower src in
theorem same_successor (dt : M.mem δ θ) (nom : NominalIssuer M δ W Signed d α θ A R Y j)
    (tr : M.isTrans A) : T₁ = M.app f A ∧ ∀ x, M.mem x A → M.app f₁ x = M.app f x := by
  obtain ⟨k,ke,sq,read⟩ := actual_aligned_principal nom o
  obtain ⟨z,za⟩ := nom.a0
  have ax := tower.within dt _ nom.ax
  have sub := src.plane.trans _ (src.arrow.1.2 _ ax).1
  obtain ⟨R',rel⟩ := M.relate T₁ (M.app f A) (push k (M.env c))
    (fun v => ∃ t, M.atPair (v 2) (v 0) t ∧ M.atPair (v 3) (v 1) t) (by sets16410)
  change M.Rel T₁ (M.app f A) R' (fun x y => ∃ t, M.atPair k x t ∧ M.atPair c y t) at rel
  obtain ⟨eq,agree⟩ := actual_selected_rigid o.target (src.arrow.map_trans src.plane.trans ax tr) rel (by
    intro x xt
    obtain ⟨y,yf,hy⟩ := finite_reached o tower src dt nom.ax read xt
    exact ⟨y,yf,_,(ke.1.2 _ xt).2,(congrArg (M.atPair c y) hy).mp (src.factor.map.2 _ (sub _ yf)).2⟩)
    (by
      intro y yf
      obtain ⟨x,xt,hx⟩ := unary_reached o tower src dt nom.ax za read yf
      exact ⟨x,xt,_,(congrArg (M.atPair k x) hx).mp (ke.1.2 _ xt).2,(src.factor.map.2 _ (sub _ yf)).2⟩)
    (by
      rintro x y u v xt yf ut vf ⟨_,kx,cy⟩ ⟨_,ku,cv⟩
      have first := ke.mem_iff xt ut
      have second := src.factor.member _ _ (sub _ yf) (sub _ vf)
      rw [map_at ke.1 kx,map_at ke.1 ku] at first
      rw [map_at src.factor.map cy,map_at src.factor.map cv] at second
      exact first.symm.trans second)
  refine ⟨eq,?_⟩
  intro x xa
  have xt := (o.arrow.1.2 _ xa).1
  have yf := (src.arrow.mem_iff (src.plane.loc.trans _ ax _ xa) ax).mpr xa
  apply agree _ _ xt yf
  exact ⟨_,(congrArg (M.atPair k (M.app f₁ x)) (sq _ xa)).mp (ke.1.2 _ xt).2,
    (congrArg (M.atPair c (M.app f x)) (src.square _ (src.plane.loc.trans _ ax _ xa))).mp
      (src.factor.map.2 _ (sub _ yf)).2⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
