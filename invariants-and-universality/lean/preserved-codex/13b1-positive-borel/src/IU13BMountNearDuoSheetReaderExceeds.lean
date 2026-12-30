import IU13BMountNearDuoSheetReaderReference
import IU13BMountNearDuoSheetReaderAdvance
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
variable {r₂ r₃ : Loom.GStarRound M}

theorem exceeds_previous (m : AtCut e₁ d r₁.u R Z P f)
    (ud : M.atPair e₁.atoms.domain r₁.u d)
    (o : Data p₀ I₀ E₀ Z) (tape : M.mem p₀.book.Tape Z)
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂) :
    M.app (M.app f p₀.book.Prev) y = M.app f r₁.u ∧
    ∃ d', M.atPair (M.app f e₁.atoms.domain) r₂.u d' ∧ M.mem (M.app f d) d' := by
  let a := step.next
  have eq := a.date.symm.trans step.date
  have lt : M.mem r₁.n (M.app (M.app f p₀.book.Length) y) := by rw [eq]; exact at_top _ _
  obtain ⟨_,_,_,_,read⟩ := tape_at m.arrow m.source m.target o tape a.hist lt step.prior.last
  have prev : M.app (M.app f p₀.book.Prev) y = M.app f r₁.u := read eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨d',dom,alt⟩,_⟩ := a.legal
  have nz : r₂.n ≠ M.empty := fun zero =>
    M.laws.empty_spec _ ((step.date.symm.trans zero) ▸ (at_top M r₁.n))
  obtain ⟨_,u,pr,less⟩ := alt.resolve_left (fun h => nz h.1)
  have val : Val M (M.app f e₁.atoms.domain) (M.app f r₁.u) (M.app f d) := (transport_local (val_code 0 1 2) m.arrow m.source m.target 2
    (push e₁.atoms.domain (fun _ => r₁.u)) (cell m.source o.d6 ud).2
    (fun i _ => push_read o.d6 (fun _ => m.ux) i)).mp (val_pair e₁.dm ud)
  rw [prev] at pr
  have up : u = M.app f d := val.unique pr
  exact ⟨prev,d',dom,up ▸ less⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
