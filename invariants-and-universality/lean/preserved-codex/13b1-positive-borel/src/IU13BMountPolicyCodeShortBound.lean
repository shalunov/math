import IU13BMountPolicyCodeReadElementary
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

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

theorem representatives_small
    (inc : Inaccessible M δ) (lev : levels M δ W) (tr : M.isTrans U)
    (da : M.mem d α) (ad : M.mem α δ) (ar : M.mem A (M.app W δ)) (pu : M.mem P U)
    (read : ∀ p, M.mem p U → (M.mem p P ↔ Representative M U M.empty M.one d A α E p)) :
    M.mem P (M.app W δ) := by
  have ord := lev.ordinals inc.1.1 (at_top _ _)
  obtain ⟨I,i⟩ := M.cartesian d A
  have ir := Rule5.limit_rank_product_object inc lev (ord _ (inc.1.1.1 _ ad _ da)) ar i
  obtain ⟨B,b⟩ := M.cartesian (M.power I) α
  have br := Rule5.limit_rank_product_object inc lev (Rule5.rank_power_mem inc lev ir) (ord _ ad) b
  apply Rule5.rank_subset_mem lev br
  intro p pp
  obtain ⟨f,_,a,aa,D,_,sub,m,_,eq⟩ := (read _ (tr _ pu _ pp)).mp pp
  refine (b _).mpr ⟨f,a,(M.laws.power_spec _ _).mpr ?_,aa,eq⟩
  intro z zf
  obtain ⟨x,xd,ze⟩ := m.1 _ zf
  exact (i _).mpr ⟨_,_,sub _ xd,(m.2 _ xd).1,ze⟩

theorem collapse_small
    (inc : Inaccessible M δ) (lev : levels M δ W) (tr : M.isTrans U)
    (da : M.mem d α) (ad : M.mem α δ) (ar : M.mem A (M.app W δ)) (pu : M.mem P U)
    (c : Rule5.Scope.Collapse M U M.empty M.one M.two d A α E P T f) :
    M.mem P (M.app W δ) ∧ M.mem T (M.app W δ) ∧ M.isTrans T ∧ M.mem f (M.app W δ) := by
  obtain ⟨read,m,all,tt,_⟩ := c
  have pr := representatives_small inc lev tr da ad ar pu read
  have onto : M.Onto f P T := by
    intro x xt
    obtain ⟨p,pp,e⟩ := all _ xt
    exact ⟨p,pp,map_at m e⟩
  have bound := Rule5.transitive_image_rank inc lev pr m onto tt
  exact ⟨pr,bound,tt,Rule5.rank_map_mem inc lev pr bound m⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
