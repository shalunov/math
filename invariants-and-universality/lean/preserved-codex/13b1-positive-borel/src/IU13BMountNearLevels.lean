import IU13BMountNearParser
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
namespace Face

theorem level_subset (a₀ : Materials M δ W θ Tower νL Pool Par)
    (ht : M.mem η (M.succ θ)) (dh : M.mem δ η) :
    M.sub (M.app W δ) (M.app Tower η) := by
  rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord ht dh)) (at_top _ _)]
  exact a₀.lev.mono a₀.ord ht dh

theorem nat_subset (a₀ : Materials M δ W θ Tower νL Pool Par)
    (ht : M.mem η (M.succ θ)) (dh : M.mem δ η) :
    M.sub M.omega (M.app Tower η) := fun _ iw =>
  level_subset a₀ ht dh _ (a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ iw))

theorem down_iff {Q : LocalQuery} (a₀ : Materials M δ W θ Tower νL Pool Par)
    (ht : M.mem (M.succ η) (M.succ θ)) (dh : M.mem δ η)
    (kd : M.mem K (M.app W δ)) :
    CoversFront M (M.app Tower (M.succ η)) δ K p g (oneDown Q) ↔
      CoversFront M (M.app Tower η) δ K p g Q := by
  constructor
  · rintro ⟨A,_,keep,H,hu,x,xu,low,_,_,_,ah,queryA⟩
    obtain ⟨rfl,rfl⟩ := Materials.identify_low (a₀ := a₀) ht hu xu low
    exact ⟨A,ah,keep,queryA⟩
  rintro ⟨A,ah,keep,queryA⟩
  have e := below_top (below_le a₀.ord ht (at_top _ _))
  have sub := a₀.lev.mono a₀.ord ht (at_top _ _)
  exact ⟨A,sub _ ah,keep,_,(a₀.lev.2 _ ht _).mpr ⟨η,at_top _ _,fun _ h => h⟩,
    _,a₀.lev.ordinals a₀.ord ht _ (at_top _ _),actual_lower_universe a₀.ord a₀.lev ht,
    a₀.lev.trans a₀.ord e,a₀.lev.ordinals a₀.ord e _ dh,level_subset a₀ e dh _ kd,ah,queryA⟩

theorem pads (form : CoversFront M U δ K p a query)
    (ag : ∀ i, M.mem i p → M.app a i = M.app f i) :
    CoversFront M U δ K p f query := by
  obtain ⟨A,au,aq,m⟩ := form
  exact ⟨A,au,fun i ip => (ag i ip) ▸ aq _ ip,m⟩

end Face
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
