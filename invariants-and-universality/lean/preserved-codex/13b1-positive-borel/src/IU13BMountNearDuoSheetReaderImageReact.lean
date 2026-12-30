import IU13BMountNearDuoSheetReaderPolicyRows
import IU13BMountNearDuoSheetReaderPerformSelect
import IU13BMountNearDuoSheetReaderPerformSource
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
open IU16410.ZFCModel.Bank13B2 RankSets

theorem image_react (m : AtCut e₁ d u R Z P f)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z) (pref : Preferred p₀ I₀ E₀)
    (now : ImageTurn p₀ I₀ E₀ f h₀ r₁) (sel : Pick M Clock r₁.n flag want) :
    React M P M.empty M.two (M.app f e₁.atoms.types) (M.app f e₁.atoms.arity)
      (M.app f p₀.filter) (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap)
      (M.succ r₁.k) (M.succ (M.succ r₁.k)) r₁.n r₁.l r₁.k r₁.t r₁.u r₁.s h₀
      (M.app f p₀.book.Tape) (M.app f p₀.book.Inputs) (M.succ r₁.n)
      (M.app f p₀.raw) (M.app f p₀.edges) (M.app f p₀.reach) (M.app f p₀.score)
      (M.app f p₀.first) (M.app f p₀.book.H) (M.app f p₀.book.Length) flag want (M.app f I₀) := by
  have el := m.arrow
  have tx := m.source
  have tp := m.target
  have ew := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ ew
  have tw := M.laws.infinity.1.2 _ ow
  have nw := now.legal.1
  have sn := M.laws.infinity.1.2 _ nw
  have fl := M.omega_ord.1 _ tw _ sel.small.1
  have wa := M.omega_ord.1 _ tw _ sel.small.2
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx,(m.nat (q := M.two) tw).2]
  have len := image_map el tx tp o.d18 o.d2 o.d12 p₀.scheme.mount.len
  have date := (len.2 _ now.hist).2
  rw [←now.date] at date
  have go := lift_perform el tx tp o.d0 o.d1 o.d2 o.d3 o.d4 o.d5 rows.filter m.high m.cap
    (m.nat nw).1 rows.tape o.d17 (m.nat sn).1 rows.raw rows.edges rows.reach o.d22 o.d21 o.d18 o.d12
    (m.nat fl).1 (m.nat wa).1 o.d19
    (perform_source tx o pref rows.tape rows.ranked rows.posts rows.reach rows.raw sel)
  rw [(m.nat ew).2,(m.nat (q := M.one) ow).2,(actual_selected_omega_fixed el tx tp o.d2).1,
    (m.nat (q := M.two) tw).2,(m.nat nw).2,(m.nat sn).2,(m.nat fl).2,(m.nat wa).2] at go
  exact Perform.select now bit date go

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
