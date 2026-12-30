import IU13BMountNearDuoSheetReaderIssuedLanding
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {N : M.obj}
theorem power_lower (old : RegularCut M P ρ J L) (p : Local M P)
    (wr : M.mem M.omega ρ) (ar : M.mem a ρ) (wp : M.mem W P)
    (s : RankPowerAt M P a W) : M.mem W L := by
  obtain ⟨D,d,t⟩ := (old.relative_local p wr).internal_power (old.ordinals _ ar)
  have eq := M.laws.ext W D fun x => by
    rw [t]
    constructor
    · intro h
      have sub := (s x (p.trans _ wp _ h)).mp h
      exact ⟨old.downward (p.trans _ wp _ h) (old.ordinals _ ar) sub,sub⟩
    exact fun h => (s x (p.trans _ old.inner _ h.1)).mpr h.2
  rwa [eq]

theorem carry_inaccessible
    (old : RegularCut M P ρ J L) (p : Local M P)
    (ina : RankInaccessibleAt M P ρ) (wr : M.mem M.omega ρ)
    (into : M.sub L N) (big : RegularCut M N b H C) (n' : Local M N)
    (rb : M.mem ρ b) (cp : M.mem C P) :
    RankInaccessibleAt M N ρ := by
  have wb := big.hist.ord.1 _ rb _ wr
  refine ⟨ina.1,ina.2.1,?_⟩
  intro a ar
  have ac := big.ordinals _ (big.hist.ord.1 _ rb _ ar)
  obtain ⟨co,W,wp,s,d,dr,f,fp,m,j⟩ := ina.2.2 _ ar
  constructor
  · rintro ⟨g,gn,t,u⟩
    apply co
    refine ⟨g,p.trans _ cp _ (within_window big n' wb ac (big.ordinals _ rb) gn ?_),t,u⟩
    intro z zg
    obtain ⟨i,ia,rfl⟩ := t.1 _ zg
    exact ⟨_,_,ia,(t.2 _ ia).1,rfl⟩
  have wl := power_lower old p wr ar wp s
  obtain ⟨i,ir,D,v,t⟩ := old.map_level p.toFragment wl (old.ordinals _ dr)
  have fl := (old.hist.below (at_top _ _) old.top ir v).2 _ (t _ fp m)
  refine ⟨W,into _ wl,?_,d,dr,f,into _ fl,m,j⟩
  intro x xn
  exact ⟨fun xw => (s _ (p.trans _ wp _ xw)).mp xw,
    fun sub => (s _ (p.trans _ cp _ (big.downward xn ac sub))).mpr sub⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


