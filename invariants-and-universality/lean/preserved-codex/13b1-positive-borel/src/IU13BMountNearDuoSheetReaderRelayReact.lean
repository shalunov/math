import IU13BMountNearDuoSheetReaderImageReact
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

theorem relay_react (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z) (pref : Preferred p₀ I₀ E₀)
    (now : ImageTurn p₀ I₀ E₀ f h₀ r₁) (sel : Pick M Clock r₁.n flag want) :
    React M P M.empty M.two (M.app h e₁.atoms.types) (M.app h e₁.atoms.arity)
      (M.app h p₀.filter) (M.app h e₁.atoms.high) (M.app h e₁.atoms.cap)
      (M.succ r₁.k) (M.succ (M.succ r₁.k)) r₁.n r₁.l r₁.k r₁.t (M.app g r₁.u) r₁.s (M.app g h₀)
      (M.app h p₀.book.Tape) (M.app h p₀.book.Inputs) (M.succ r₁.n)
      (M.app h p₀.raw) (M.app h p₀.edges) (M.app h p₀.reach) (M.app h p₀.score)
      (M.app h p₀.first) (M.app h p₀.book.H) (M.app h p₀.book.Length) flag want (M.app h I₀) := by
  have first := image_react m₀ o rows pref now sel
  have into i (iz : M.mem i Z) := (m₀.arrow.1.2 _ iz).1
  have tx := m₀.target
  have simple i (iz : M.mem i (M.app W d)) : M.mem i X ∧ M.app g i = i := by
    have im := into _ (m₀.rank _ iz)
    have cg := comp _ (m₀.rank _ iz)
    rw [m₀.fixed _ iz] at im cg
    exact ⟨im,cg.symm.trans (m₁.fixed _ iz)⟩
  have nat i (iw : M.mem i M.omega) := simple i
    (a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _
      (m₀.strong.1.1.1 _ m₀.strong.2.1 _ iw))
  have ew := M.laws.infinity.1.1
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ ew)
  obtain ⟨nw,kw,tm,ut,_,_,_,sm,_⟩ := now.legal
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx,(m₀.nat (q := M.two) tw).2]
  rw [bit] at sm
  obtain ⟨td,sd⟩ := digits_low m₀ kw tm sm
  have sn := M.laws.infinity.1.2 _ nw
  have sw := M.laws.infinity.1.2 _ kw
  have ss := M.laws.infinity.1.2 _ sw
  have fl := M.omega_ord.1 _ tw _ sel.small.1
  have wa := M.omega_ord.1 _ tw _ sel.small.2
  have up := lift_react step tx m₁.target (nat _ ew).1 (nat M.two tw).1
    (into _ m₀.types) (into _ m₀.arity) (into _ rows.filter) (into _ m₀.high) (into _ m₀.cap)
    (nat _ sw).1 (nat _ ss).1 (nat _ nw).1 (nat _ now.pointer).1 (nat _ kw).1 (simple _ td).1
    (tx _ (into _ m₀.types) _ ut) (simple _ sd).1 (tx _ (into _ o.d18) _ now.hist)
    (into _ rows.tape) (into _ o.d17) (nat _ sn).1 (into _ rows.raw) (into _ rows.edges)
    (into _ rows.reach) (into _ o.d22) (into _ o.d21) (into _ o.d18) (into _ o.d12)
    (nat _ fl).1 (nat _ wa).1 (into _ o.d19) first
  rw [(nat _ ew).2,(nat M.two tw).2,←comp _ m₀.types,←comp _ m₀.arity,←comp _ rows.filter,
    ←comp _ m₀.high,←comp _ m₀.cap,(nat _ sw).2,(nat _ ss).2,(nat _ nw).2,(nat _ now.pointer).2,
    (nat _ kw).2,(simple _ td).2,(simple _ sd).2,←comp _ rows.tape,←comp _ o.d17,(nat _ sn).2,
    ←comp _ rows.raw,←comp _ rows.edges,←comp _ rows.reach,←comp _ o.d22,←comp _ o.d21,
    ←comp _ o.d18,←comp _ o.d12,(nat _ fl).2,(nat _ wa).2,←comp _ o.d19] at up
  exact up

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
