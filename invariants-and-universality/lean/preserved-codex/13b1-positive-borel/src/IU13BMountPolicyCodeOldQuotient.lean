import IU13BMountPolicyCodeSeedNames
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

theorem TowerRead.old_reading (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
    (m : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c) (dt : M.mem δ θ)
    (nom : NominalIssuer M δ W Signed d α θ A R Y j)
    (tr : M.isTrans A) (tt : M.isTrans T₁) (fm : M.Map f₁ A T₁)
    (edge : NominalShortEdge M d α A j I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁)
    (ι : Inclusion M D₀) :
    ∃ r, NominalOldReading ι α I₁ K₁ E₁ (ι.j f) r (ι.j P) ∧
      ∀ x, D₀.mem x (ι.j α) → D₀.app r x = x := by
  obtain ⟨domain,rows⟩ := h.seed_names m dt nom tr tt fm edge
  have sub := sub_image ι (show M.sub α P from fun _ u =>
    m.covered _ (a₀.stages.ordinals a₀.inc.1.1 (below_top h.below) _ u))
  obtain ⟨X₁,rel⟩ := D₀.relate (ι.j α) (ι.j P) (D₀.env D₀.empty) (fun v => v 1 = v 0) (by sets16410)
  change D₀.Rel (ι.j α) (ι.j P) X₁ (fun x y => y = x) at rel
  obtain ⟨rm,fix⟩ := rel.map (fun _ x => ⟨_,sub _ x,rfl,fun _ _ e => e⟩)
  refine ⟨X₁,⟨rm,?_⟩,fix⟩
  intro s si
  obtain ⟨_,⟨n,_,sm⟩,read⟩ := rows _ si
  have lift := lift_map ι sm
  refine ⟨ι.j s,?_,?_⟩
  · intro i v
    constructor
    · intro iv
      have va := (pair_domain lift iv).2
      exact ⟨v,iv,(congrArg (D₀.atPair X₁ v) (fix _ va)).mp (rm.2 _ va).2⟩
    rintro ⟨u,iu,uv⟩
    have eq := (map_at rm uv).symm.trans (fix _ (pair_domain rm uv).1)
    exact eq.symm ▸ iu
  intro D dk
  have dx := h.within dt _ (Rule5.rank_subset_mem a₀.stages domain dk)
  rw [lift_app ι m.arrow.1 dx,ι.mem,read _ dk]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
