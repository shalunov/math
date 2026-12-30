import IU13BMountNearDuoSheetReaderRecordedPlay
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

theorem recorded_start
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (start : r₁.n = M.empty) (zero : r₁.k = M.empty)
    (es : r₁.s = M.empty) (et : r₁.t = M.empty)
    (reg : Inaccessible M ρ) (tz : M.mem τ z) (zi : Inaccessible M z)
    (zr : M.mem z ρ) (zd : M.mem z δ)
    (live : InPlay p₀ I₀ E₀ Γ Catalog Table d r₁.u R μ V P' f' y r₂ k₀)
    (ans : Following p₀ I₀ E₀ (origin M) r₁ f' P' d τ w flag want b y r₂ k₀)
    (one : r₂.n = M.one)
    (mm : RecordGraph M models M.one) (lm : RecordGraph M labels M.one)
    (mv : M.app models M.empty = M.app V μ) (lv : M.app labels M.empty = M.empty) :
    Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ w P' f' y r₂ k₀ models labels := by
  obtain ⟨C,B,cut⟩ := initial_cut stage reg tz zi zr zd ans.growth.ordinal ans.growth.older
  refine live.recorded ?_ (one.symm ▸ mm) (one.symm ▸ lm)
  intro i hi
  have now := live.turn.valid
  obtain ⟨r,slot⟩ := now.history _ hi
  rw [ans.growth.step.date] at hi
  rcases (M.mem_succ _ _).mp hi with old|last
  · rw [start] at old
    exact (M.laws.empty_spec _ old).elim
  subst i
  have eq := unique_slot (r₃ := NativeGstar.withRaw (shiftAnswer M f' r₁ w) b)
    now.toSitting slot.saved ans.growth.step.prior.last
  subst r
  exact ⟨_,slot,_,_,τ,z,C,B,(start.symm ▸ mv).symm,(by rw [start,lv]),
    .inl ⟨start,zero,es,et,rfl,rfl,rfl,rfl⟩,now.stage.cut.source,now.stage.cut.target,
    now.stage.kit.stock.dx,now.stage.insideδ,cut⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
