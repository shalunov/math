import IU13BMountPolicyCodeIssuerWindow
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

theorem TowerRead.seed_names (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (m : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c) (dt : M.mem δ θ)
    (nom : NominalIssuer M δ W Signed d α θ A R Y j)
    (tr : M.isTrans A) (tt : M.isTrans T₁) (fm : M.Map f₁ A T₁)
    (edge : NominalShortEdge M d α A j I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁) :
    M.mem K₁ (M.app W δ) ∧
    ∀ s, M.mem s I₁ → M.mem s (M.app W α) ∧ (∃ n, M.mem n M.omega ∧ M.Map s n α) ∧
      ∀ D, M.sub D K₁ → (M.mem s (M.app E₁ D) ↔ M.mem s (M.app f D)) := by
  obtain ⟨_,N,_,_,_,_,_,_,_,_,_,o,t⟩ := actual_aligned_chosen nom tr tt fm edge
  obtain ⟨V,lev⟩ := a₀.stages.restrict a₀.inc.1.1 h.below
  have eq := a₀.stages.agree lev a₀.inc.1.1 (below_top h.below) (at_top _ _)
  refine ⟨t.domain,?_⟩
  intro s si
  have coords := o.seeds.coordinates
  have nw := (coords.lengths.2 _ si).1
  have sm := coords.labels _ si
  have low : M.mem s (M.app W α) := by
    rw [eq]
    exact Rule5.finite_seed_rank h.regular lev nw sm
  refine ⟨low,⟨_,nw,sm⟩,?_⟩
  intro D dk
  rw [edge.read₁ _ _ dk,and_iff_right si]
  exact (m.reflect (h.within dt _ (Rule5.rank_subset_mem a₀.stages t.domain dk)) low).symm

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
