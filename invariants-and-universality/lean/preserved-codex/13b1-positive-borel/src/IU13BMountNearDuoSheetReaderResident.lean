import IU13BMountNearDuoSheetReaderLowBound
import IU13BMountNearDuoSheetReaderCutJumps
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

variable {Q Λ Ψ Δ ι Ξ : M.obj}
variable (atlas : Atlas M δ W d (M.app V μ) L A C)
variable (full : FullOrder M L O J T A F)

variable (col : Columns M L C Q Λ)
variable (qz : M.mem Q (M.app V μ))

open IU13B2.Dyadic
variable (cp : Counted M X A₀ B f)
variable (sp : Spine M A₀ f Λ Ξ)

variable (bound : ∀ i, M.mem i M.omega → M.sub (M.app (M.app f Λ) i) B)
variable (pq : M.mem p Q)

include ex cp atlas col qz sp bound pq in
theorem Spine.resident (iw : M.mem i M.omega) : M.mem (M.app Ξ i) (M.app L i) := by
  obtain ⟨sub,p⟩ := Atlas.floor ex atlas iw
  have ne := Columns.contains atlas col iw pq qz ex.tape.2.1
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have base := Counted.low ex cp
  have cut := level.cut
  obtain ⟨V',lev⟩ := a₁.stages.restrict a₁.inc.1.1 cut.below
  have e := a₁.stages.agree lev a₁.inc.1.1 (below_top cut.below) (at_top _ _)
  rw [e] at base sub
  have low := Rule5.rank_subset_mem lev base (bound _ iw)
  have ct : Count M (M.app (M.app f Λ) i) := ZFCModel.trans (sub_bound (bound _ iw)) cp.cut.count
  obtain ⟨j,n,inj⟩ := ct
  have jk := Rule5.rank_map_mem cut.strong lev low (Rule5.rank_omega_mem cut.strong lev) n
  exact lists_map ex.ok p (sub _ low) (col.inside _ iw) (sub _ jk) (sp.raised _ iw).1 ne n inj

include ex cp in
theorem Counted.under (b : M.sub P B) : M.mem P (M.app W d) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have m := level.cut
  obtain ⟨V',lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)
  have t := Counted.low ex cp
  rw [eq] at t ⊢
  exact Rule5.rank_subset_mem lev t b

include ex cp bound in
theorem Counted.small_entry (iw : M.mem i M.omega)
    (x₀ : M.mem x (M.app (M.app f Λ) i)) : M.mem x (M.app W d) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  exact a₁.stages.trans a₁.inc.1.1 (below_top level.cut.below) _
    (Counted.low ex cp) _ (bound _ iw _ x₀)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
