import IU13BMountNearDuoSheetReaderIssuerTables
import IU13BMountWidthLocalComplete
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
theorem IssuerRow.odd_power (row : IssuerRow M X P C j D A E)
    (cp : M.sub C P) (shelter : Shelters M P β C) (dc : M.mem D C) :
    PowerMap M P D A E := by
  obtain ⟨I,J,_,_,s,t,e⟩ := row.power
  refine ⟨I,J,fun y => (s y).trans ?_,t,e⟩
  exact ⟨fun h => ⟨cp _ h.1,h.2⟩,fun h => ⟨shelter.2.2.2.1 _ dc _ h.1 h.2,h.2⟩⟩

theorem IssuerRow.even_agree (row : IssuerRow M X P C j I J F)
    (cp : M.sub C P) (shelter : Shelters M P β C) (ic : M.mem I C)
    (sq : M.Product d d I) : AgreeOn M P X d d := by
  obtain ⟨A,B,_,sx,sc,_⟩ := row.power
  intro g small
  have sub : M.sub g I := fun t h => (sq t).mpr (small _ h)
  exact ⟨fun h => ((sx g).mp ((sc g).mpr ⟨shelter.2.2.2.1 _ ic _ h sub,sub⟩)).1,
    fun h => cp _ ((sc g).mp ((sx g).mpr ⟨h,sub⟩)).1⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
