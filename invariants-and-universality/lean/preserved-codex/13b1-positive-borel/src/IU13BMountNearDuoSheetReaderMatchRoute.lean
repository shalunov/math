import IU13BMountNearDuoSheetReaderRoutes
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

variable {X' m' : M.obj}
theorem no_start (M : ZFCModel.{0}) (j : M.obj) : M.succ j ≠ M.empty := by
  intro eq
  exact M.laws.empty_spec _ (eq ▸ at_top M j)

theorem same_date (iw : M.mem i M.omega) (_jw : M.mem j M.omega) (eq : M.succ i = M.succ j) :
    i = j := by
  have s := at_top M i
  rw [eq] at s
  rcases (M.mem_succ _ _).mp s with ij|rfl
  · have t := at_top M j
    rw [←eq] at t
    rcases (M.mem_succ _ _).mp t with ji|e
    · exact (not_self M _ (M.omega_ord.2.1 _ iw _ ji _ ij)).elim
    exact e.symm
  rfl

theorem Straight.unique (a : Straight M Clock U G i X m f) (b : Straight M Clock U G i X' m' f') :
    X = X' ∧ m = m' ∧ f = f' := by
  obtain ⟨A,ha,rfl,rfl,aa⟩ := a
  obtain ⟨B,hb,rfl,rfl,bb⟩ := b
  obtain rfl := Snapshot.same ha hb
  refine ⟨rfl,rfl,?_⟩
  rcases aa with ⟨z,rfl⟩|⟨j,π,jw,e,ab⟩ <;>
    rcases bb with ⟨w,rfl⟩|⟨k,π',kw,h,ba⟩
  · rfl
  · exact (no_start M k (h.symm.trans z)).elim
  · exact (no_start M j (e.symm.trans w)).elim
  obtain rfl := same_date jw kw (e.symm.trans h)
  exact (ordered_inj (M := M) (ab.symm.trans ba)).1

theorem Fork.unique (a : Fork M Clock U G i X m f) (b : Fork M Clock U G i X' m' f') :
    X = X' ∧ m = m' ∧ f = f' := by
  obtain ⟨A,B,ha,hb,rfl,aa⟩ := a
  obtain ⟨C,D,hc,hd,rfl,bb⟩ := b
  obtain rfl := Snapshot.same ha hc
  obtain rfl := Snapshot.same hb hd
  rcases aa with ⟨z,rfl,id⟩|⟨nz,rfl,g,gg⟩ <;>
    rcases bb with ⟨w,rfl,id'⟩|⟨nw,rfl,h,hh⟩
  · exact ⟨rfl,rfl,id.unique id'⟩
  · exact (nw z).elim
  · exact (nz w).elim
  exact ⟨rfl,rfl,(ordered_inj (M := M) (gg.symm.trans hh)).2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

