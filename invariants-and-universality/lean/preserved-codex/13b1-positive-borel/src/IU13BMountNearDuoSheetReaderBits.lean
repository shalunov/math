import IU13BMountNearDuoSheetReaderLogged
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

def Bits (M : ZFCModel.{0}) (U p : M.obj) :=
  M.Map p M.omega M.two ∧ ∀ n, M.mem n M.omega → ∃ v, M.app U n = M.ordered (M.app p n) v

include sys in
theorem RunSystem.bits (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U) :
    ∃ p, Bits M U p := by
  have code : CodeWith M (fun s => ∃ v, M.app U (s 1) = M.ordered (s 0) v) := by
    playcode ok
  obtain ⟨r,h⟩ := CodeWith.rel (Q := fun n a => ∃ v, M.app U n = M.ordered a v)
    code M.omega M.two
  apply select h
  intro n nw
  obtain ⟨a,_,_,_,_,_,_,_,_,eq,bit,_⟩ := sys.valid ok run n nw
  exact ⟨a,bit,_,eq⟩

theorem Bits.entry (bits : Bits M U p) (nw : M.mem n M.omega)
    (eq : M.app U n = M.ordered b q) : M.app p n = b := by
  obtain ⟨_,r⟩ := bits.2 _ nw
  exact (ordered_inj (M := M) (r.symm.trans eq)).1

theorem Bits.common (bits : Bits M U p) (other : Bits M V t) (nw : M.mem n M.omega)
    (eq : M.app U n = M.app V n) : M.app p n = M.app t n := by
  obtain ⟨_,r⟩ := other.2 _ nw
  exact bits.entry nw (eq.trans r)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

