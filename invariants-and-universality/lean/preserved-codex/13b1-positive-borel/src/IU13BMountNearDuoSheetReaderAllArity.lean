import IU13BMountNearDuoSheetReaderEveryGrade
import IU13BMountNearDuoSheetReaderIssuedRound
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable (res : Reserve p₀ Q S₀ H ζ₀ ζ₁ g₀ N)
variable (j₀ : M.mem (provision M Q H ζ₁ N) (M.app V μ))

variable (scored : Scored M (M.app V μ) L T A C Ξ D₀ E ζ₁ r₀ B₁)
variable (tall : TallScores M δ D₀ r₀) (rmap : M.Map r₀ D₀ ζ₁)

include ex it cp tbl scored tall rmap in
theorem Scored.wider (iw : M.mem i M.omega) : Wider M (M.app L i) δ (M.app B₁ i) := by
  have z := ex.data.seed.room
  have st := cp.roots.stage _ iw
  have dm := z.lev.ordinals z.cm.1.1 (at_top _ _) _ z.dm
  have dx := Comparison.domain_mem ex cp tbl
  have test := TallScores.wider tall st.1 z.cut.stock.trans st.2.1
    a₁.inc.2.1 dm dx scored.inside rmap st.2.2.2.1
  have h := Scored.value_at ex it cp tbl scored iw
  exact test _ (Comparison.sites ex it cp tbl iw) _ (st.2.1 _ (st.1.1.2 _ scored.target).1 _ h.1) h.2

def UniformGrades (M : ZFCModel.{0}) (L δ B : M.obj) :=
  ∀ i, M.mem i M.omega → Wider M (M.app L i) δ (M.app B i)

include ex it cp res j₀ in
theorem Comparison.regular_all
    (rank : CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) :
    ∃ B₁, RegularFall M δ L T A C ζ₁ N B₁ ∧ UniformGrades M L δ B₁ := by
  obtain ⟨qz,sx,hist⟩ := res.record ex.data.seed.room.cut.stock.trans j₀
  obtain ⟨D₀,E,r₀,B₁,tbl,map,tall,s⟩ :=
    Comparison.scored_high ex it cp res.frame qz res.scale hist.height rank
  have all : UniformGrades M L δ B₁ := fun _ iw => Scored.wider ex it cp tbl s tall map iw
  refine ⟨B₁,⟨Scored.descending ex it cp tbl s,Scored.regular_origin ex it cp tbl s tall,
    fun _ iw => Scored.grade ex it cp tbl s tall map iw,
    fun _ iw => (Scored.value_at ex it cp tbl s iw).1,?_⟩,all⟩
  intro i iw
  have st := cp.roots.stage _ iw
  exact hist.shift st.1 st.2.1 sx

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


