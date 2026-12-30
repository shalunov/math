import IU13BMountNearDuoSheetDiagram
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
variable {Y : M.obj}

theorem encode (inc : Inaccessible M δ) (st : levels M δ W) (tr : M.isTrans U)
    (small : M.sub (M.app W δ) U) (zd : M.mem z δ) (yd : M.mem Y (M.app W δ))
    (br : Derived.Bridge M z V Y j d ρ L l r) :
    M.mem l (M.app V z) ∧ M.mem r (M.app V z) ∧
    Diagram M U M.omega (M.app V z) (M.app V d) Y j d ρ L l r := by
  have cut := br.cut
  have lev := br.levels
  have dx := lev.ordinals cut.1.1 (at_top _ _) _ br.small
  have vd : M.mem (M.app V d) (M.app V z) :=
    (lev.2 _ (at_top _ _) _).mpr ⟨d,br.small,fun _ a => a⟩
  have vz : M.mem (M.app V z) (M.app W δ) :=
    (st.2 _ (at_top _ _) _).mpr ⟨z,zd,by
      rw [st.agree lev inc.1.1 (below_top zd) (at_top _ _)]
      exact fun _ a => a⟩
  obtain ⟨I,g,sub,gm,read⟩ := br.spans
  have ix := Rule5.rank_subset_mem lev dx sub
  have gx := Rule5.rank_map_mem cut lev ix vd gm
  have lx := Rule5.rank_map_mem cut lev dx dx br.digits.1
  have rx := Rule5.rank_map_mem cut lev dx dx br.digits.2.1
  have v := br.elem.1.2
  refine ⟨lx,rx,elementary_at_of_elementary inc st tr small vz yd br.elem,
    br.trans,br.closure,br.region,br.above,?_,⟨_,(v _ dx).1,(v _ dx).2,br.jump⟩,
    fun g _ mg => br.lists g mg,br.digits.1,br.digits.2.1,
    ⟨_,(v _ lx).1,_,(v _ rx).1,(v _ lx).2,(v _ rx).2,br.digits.2.2⟩,
    I,ix,g,gx,_,(v _ ix).1,_,(v _ gx).1,sub,gm,(v _ ix).2,(v _ gx).2,read⟩
  intro i id
  have pair := (v _ (lev.trans cut.1.1 (at_top _ _) _ dx _ id)).2
  rwa [br.fixed _ id] at pair

end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
