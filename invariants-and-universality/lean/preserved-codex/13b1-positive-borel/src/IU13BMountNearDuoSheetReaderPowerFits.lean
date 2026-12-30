import IU13BMountNearDuoSheetReaderLocalSignals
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
open Calculus

theorem push_powers (p : Local M P) (ap : M.mem A P) (bp : M.mem b P)
    (wp : M.mem W P) (u : PowAt M P A W) (vp : M.mem V P) (v : PowAt M P b V)
    (fp : M.mem f P) (m : M.Map f A b) (inj : M.InjOn f A) :
    ∃ g, M.mem g P ∧ M.Map g W V ∧ M.InjOn g W := by
  obtain ⟨g,gp,n,h⟩ := p.choice _ (pushed_test M) _ wp _ vp _ fp (by
    intro x xw
    obtain ⟨z,zp,sub,test⟩ := pushed_exists p bp fp (p.trans _ wp _ xw) m
    exact ⟨z,(v z).mpr ⟨zp,sub⟩,test⟩)
  have read (x) (xw : M.mem x W) (i) (ia : M.mem i A) :
      M.mem (M.app f i) (M.app g x) ↔ M.mem i x := by
    have yp := p.trans _ bp _ (m.2 _ ia).1
    rw [h _ xw _ yp]
    constructor
    · rintro ⟨j,jp,jx,e⟩
      have t := (graphIn_iff p.trans fp jp yp).mp e
      rwa [inj _ _ (pair_domain m t).1 ia (map_at m t)] at jx
    exact fun ix => ⟨i,p.trans _ ap _ ia,ix,
      (graphIn_iff p.trans fp (p.trans _ ap _ ia) yp).mpr (m.2 _ ia).2⟩
  refine ⟨g,gp,n,?_⟩
  intro x y xw yw eq
  apply M.laws.ext
  intro i
  by_cases ia : M.mem i A
  · rw [←read _ xw _ ia,←read _ yw _ ia,eq]
  exact ⟨fun h => (ia (((u _).mp xw).2 _ h)).elim,fun h => (ia (((u _).mp yw).2 _ h)).elim⟩

theorem limit_of_inaccessible (p : Local M P) (rp : M.mem ρ P)
    (ina : RankInaccessibleAt M P ρ) : Capacity.Limit M P ρ := by
  constructor
  · intro b br f fp m co
    apply (ina.2.2 _ br).1
    refine ⟨f,fp,m,?_⟩
    intro x xr
    obtain ⟨i,ib,le⟩ := co _ xr
    exact ⟨i,_,ib,(m.2 _ ib).1,(m.2 _ ib).2,le⟩
  rintro A ap ⟨b,f,br,fp,m,inj⟩ W wp u
  obtain ⟨V,vp,s,c,cr,k,kp,n,j⟩ := (ina.2.2 _ br).2
  have v : PowAt M P b V := fun x => ⟨fun h => ⟨p.trans _ vp _ h,(s _ (p.trans _ vp _ h)).mp h⟩,
    fun h => (s _ h.1).mpr h.2⟩
  obtain ⟨g,gp,t,i⟩ := push_powers p ap (p.trans _ rp _ br) wp u vp v fp m inj
  exact Capacity.Fits.pull p rp wp vp gp t i ⟨c,k,cr,kp,n,j⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


