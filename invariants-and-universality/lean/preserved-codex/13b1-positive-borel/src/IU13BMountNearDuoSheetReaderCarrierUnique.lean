import IU13BMountNearDuoSheetReaderSliceUnique
import IU13BMountNearDuoSheetReaderCodeCarrier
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}

theorem same_collapse {T' R' G' : M.obj}
    (first : Carrier M X d ρ E F T R P G)
    (second : Carrier M X d ρ E F T' R' N G') :
    P = N ∧ G = G' := by
  have ts : T = T' := M.laws.ext _ _ fun _ => (first.terms _).trans (second.terms _).symm
  subst T'
  have rs := unique_read first.reads second.reads
  subst R'
  have eg (x) (xt : M.mem x T) : M.app G x = M.app G' x :=
    Loom.collapse_value_unique first.founded
      ⟨T,P,G,first.collapse,(first.map.2 _ xt).2⟩
      ⟨T,N,G',second.collapse,(second.map.2 _ xt).2⟩
  have en : P = N := by
    apply M.laws.ext
    intro y
    constructor
    · intro yp
      obtain ⟨x,xt,rfl⟩ := first.onto _ yp
      rw [eg x xt]
      exact (second.map.2 _ xt).1
    intro yn
    obtain ⟨x,xt,rfl⟩ := second.onto _ yn
    rw [←eg x xt]
    exact (first.map.2 _ xt).1
  subst N
  exact ⟨rfl,M.map_ext first.map second.map eg⟩

theorem same_constants (map : M.Map G T P)
    (cs : Constants M X d G a P g) (cs' : Constants M X d G a P h) : g = h := by
  apply M.map_ext cs.map cs'.map
  intro x hx
  obtain ⟨f,_,fm,c,_,rfl,gy⟩ := cs.values _ hx
  obtain ⟨f',_,fm',c',_,rfl,gz⟩ := cs'.values _ hx
  have eq := M.map_ext fm fm' fun i hi => (map_at fm (c _ hi)).trans (map_at fm' (c' _ hi)).symm
  subst f'
  exact (map_at map gy).symm.trans (map_at map gz)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

