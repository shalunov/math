import IU13BMountNearDuoSheetReaderRunDates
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

theorem BeginInput.same {a' : M.obj} (one : BeginInput M left right z a)
    (two : BeginInput M left right z₁ a') (bit : M.mem M.empty z ↔ M.mem M.empty z₁) :
    a = a' := by
  rcases one with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases two with ⟨j,rfl⟩|⟨j,rfl⟩
  · rfl
  · exact (j (bit.mp h)).elim
  · exact (h (bit.mpr j)).elim
  rfl

include sys in
theorem RunSystem.prefix (ok : DefaultEmpty M) (iw : M.mem i M.omega)
    (bit : ∀ j, M.mem j (M.succ i) → (M.mem j z ↔ M.mem j z₁))
    (r : LoggedRun M Clock K D left right z U) (t : LoggedRun M Clock K D left right z₁ V) :
    ∀ n, M.mem n M.omega → M.mem n (M.succ (M.succ (M.app Clock i))) →
      M.app U n = M.app V n := by
  have valid := sys.valid ok r
  obtain ⟨a,init,log⟩ := r
  obtain ⟨b,start,other⟩ := t
  have code : CodeWith M (fun s => M.mem (s 0) (M.succ (M.succ (M.app Clock i))) →
      M.app U (s 0) = M.app V (s 0)) := by
    playcode ok
  have lim := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (sys.clk.1.2 _ iw).1)
  refine code.induct (M.env M.empty) (fun _ =>
    log.2.1.trans ((init.same start (bit _ (origin_before iw))).trans other.2.1.symm)) ?_
  intro n nw prev le
  have old := prev (M.omega_ord.2.1 _ lim _ le _ (at_top _ _))
  have new := (log.2.2 _ nw).redate sys.clk iw bit (valid _ nw) le
  change M.app U n = M.app V n at old
  rw [old] at new
  exact new.unique (other.2.2 _ nw)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
