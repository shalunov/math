import IU13BMountNearScan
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

def Scans (a₀ : Materials M δ W θ Tower νL Pool Par) (φ : Formula) :=
  ∀ β, M.mem (M.succ β) (M.succ θ) → M.mem δ β → ∀ d q g, M.mem d δ →
    M.mem q M.omega → M.Map g M.omega (M.app Tower (M.succ β)) →
    (Scan M φ (M.app Tower (M.succ β)) M.omega M.empty M.one Par a₀.var (M.app W M.omega)
      q d (M.power a₀.PP) (Frame.child M) (Frame.masks M) a₀.enc a₀.main δ g ↔
      MovesAt a₀ β d q g)

theorem scans (a₀ : Materials M δ W θ Tower νL Pool Par) : ∃ φ, Scans a₀ φ := by
  obtain ⟨φ,read⟩ := BoundMove_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14
  refine ⟨φ,?_⟩
  intro β bt db d q g dd qw gm
  have tr := a₀.lev.trans a₀.ord bt
  have du := a₀.lev.ordinals a₀.ord bt δ (below_top db)
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have om := inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages)
  have st := inc _ ((a₀.stages.2 _ (at_top _ _) (M.app W M.omega)).mpr
    ⟨M.omega,a₀.inc.2.1,fun _ i => i⟩)
  obtain ⟨P,prod,pw,ch,ma⟩ := Rule5.derived_masks_rank a₀.inc a₀.stages
  have eq : P = a₀.PP := M.laws.ext _ _ (fun t => (prod t).trans (a₀.sy.1 t).symm)
  subst P
  have body (t : M.obj) (tu : M.mem t (M.app Tower (M.succ β))) :=
    read M _ tr (ScopeArgs M.omega M.empty M.one Par a₀.var (M.app W M.omega) t q d (M.power a₀.PP)
      (Frame.child M) (Frame.masks M) a₀.enc a₀.main δ) (by
        rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
        · exact om
        · exact tr _ om _ M.laws.infinity.1.1
        · exact tr _ om _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
        · exact inc _ a₀.parδ
        · exact inc _ a₀.varδ
        · exact st
        · exact tu
        · exact tr _ om _ qw
        · exact tr _ du _ dd
        · exact inc _ pw
        · exact inc _ ch
        · exact inc _ ma
        · exact inc _ a₀.encδ
        · exact tr _ om _ a₀.addr.globalNat
        · exact du)
  constructor
  · rintro ⟨t,tu,b,h⟩
    refine ⟨t,tu,?_,(body t tu).mp b⟩
    intro i iq
    obtain ⟨x,pair,v⟩ := h _ iq
    rw [map_at gm pair]
    exact v
  exact fun ⟨t,tu,h,b⟩ => ⟨t,tu,(body t tu).mpr b,
    fun i iq => ⟨_,(gm.2 _ (M.omega_ord.1 _ qw _ iq)).2,h i iq⟩⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
