import IU13BMountPolicyCodeSameSuccessor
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

include tower src in
theorem TowerRead.mount (dt : M.mem δ θ) (ar : M.mem A (M.app W δ)) (tr : M.isTrans A)
    (ne : ∃ z, M.mem z A) :
    ∃ f₁, Derived.Edge M δ W θ d α Signed K R Y j A (M.app f A) f₁ ∧
      M.sub f₁ f ∧ (∀ x, M.mem x A → M.app f₁ x = M.app f x) ∧
      ∀ {D₀ : ZFCModel.{0}} (ι : Inclusion M D₀),
        Elementary D₀ (ι.j A) (ι.j (M.app f A)) (ι.j f₁) ∧
        NominalOldStep ι A (M.app f A) f₁ (ι.j (M.app f A)) (ι.j f₁) := by
  obtain ⟨T₁,f₁,edge⟩ := tower.issue _ ar tr ne
  obtain ⟨nom,tt,el,⟨I₁,K₁,Z₂,V₁,E₁,E₂,G₁,W₁,q₁,short,_⟩,_⟩ := id edge
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,chosen,_⟩ := actual_aligned_chosen nom tr tt el.1 short
  obtain ⟨eq,same⟩ := same_successor chosen tower src dt nom tr
  subst T₁
  have ax := tower.within dt _ ar
  have sub : M.sub f₁ f := by
    intro v vf
    obtain ⟨x,xa,rfl⟩ := el.1.1 _ vf
    rw [same _ xa]
    exact (src.arrow.1.2 _ (src.plane.loc.trans _ ax _ xa)).2
  refine ⟨f₁,edge,sub,same,?_⟩
  intro D₀ ι
  obtain ⟨r,read,_⟩ := tower.old_reading src dt nom tr tt el.1 short ι
  exact ⟨actual_inclusion_elementary ι el,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nom,short,_,_,_,_,actual_inclusion_elementary ι src.arrow,
    trans_image ι src.plane.loc.trans,trans_image ι src.plane.trans,sub_image ι (tower.within dt),
    (ι.graph _ _ _).mpr (src.arrow.1.2 _ ax).2,sub_image ι sub,read⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
