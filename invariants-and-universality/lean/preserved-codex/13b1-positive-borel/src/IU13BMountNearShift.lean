import IU13BMountNearCover
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

variable {h' g' d' u' : M.obj}

theorem shift
    (stable : Stable a₁) (names : ExactNames e₁) (cf : M.Cofinality θ θ)
    (wood : Woodin M δ) (dt : M.mem δ θ)
    (delay : Current.Delay M D S Γ Tree)
    (lw : M.mem l M.omega) (am : M.Map A l Γ)
    (prev : ReadyReply e₁ νH l A old y₀ u' d' x τ w g h)
    (ht : M.mem (triple M νL) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (ut : M.mem u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain u d)
    (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k))) (node : e₁.atoms.node u s t)
    (cr : Crossing e₁ w u (M.succ (M.succ l)) (M.succ (M.succ k)) (triple M β) (M.succ β) args σ g' h')
    (db : M.mem δ β) (ind : Indexed M k h') (last : M.app h' (M.succ k) = β) :
    CanShift e₁ Γ k s t A τ u d := by
  intro z zd Z
  have cmp := prev.1
  obtain ⟨ρ,rd,reg,zr,tr,dr,ur⟩ := cover_inputs wood cmp.small ud zd
  have pw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ lw)
  obtain ⟨i,α,E,b,r,P,T,c,j,a,y,C,B,J,ri,_,it,moved⟩ :=
    cr.lift_at cmp.ready cmp.dom cmp.arity prev.2.1 wood db pw rd
  obtain ⟨f,raised⟩ := moved.raise cf dt tr ri it.above it.inside reg it.inaccessible
  obtain ⟨Y,region⟩ := raised.region cf dt it.inside
  obtain ⟨μ,V,P',f',env⟩ := raised.enclose cf dt it.inside (takeAlong a₁ Tree Γ A Z)
  have dh := below_top (below_top db)
  have localRead := raised.read moved cr.oldLevel dh pw tr ri it.above it.inside reg
  have test := env.read moved cr.oldLevel dh it.inside it.inaccessible it.above pw dt localRead
  obtain ⟨zx,entry,ok⟩ :=
    place_on_image stable names cf delay lw am cmp.lowerMap cmp.lowerTuple cmp.lowerTruth ht
      kw sm tm ut ud ua node cr db ind last env region it.inside dr ur moved.lower.padded
      moved.lower.oldLanguage moved.lower.oldTruth moved.lower.oldBound test
  have tx := region.src.trans _ region.rank _
    (a₁.stages.ordinals a₁.inc.1.1 (at_top _ _) _ cmp.small)
  refine ⟨α,ρ,T,j,f,μ,V,P',f',it.inside,zr,env,zx,entry,?_,ok⟩
  rw [←env.eq _ tx]
  exact region.moves _ dr

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
