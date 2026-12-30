import IU13BMountNearDuoSheetMarks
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
variable {f₀ : M.obj}
theorem AtCut.answer (m₀ : AtCut e₁ d r₁.u R Z P f)
    (under : Under a₁ d) (mx : M.mem a₁.marks Z) (cx : M.mem (M.power a₁.codes) Z)
    (ax : M.mem p₀.filter Z)
    (turn : Turn p₀ h₀ r₁) (link : Attached e₁) (seven : RuleSeven e₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (cut : Shorter e₁ r₁.k r₁.u d x)
    (ans : Returned e₁ f₀ Catalog r₁.k r₁.s r₁.t X d x y ξ w)
    (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (decl : Link M C d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R)
    (codes : M.sub C a₁.codes) (small : M.sub R (M.app W δ)) (hit : M.mem w (M.app f R)) :
    Entered e₁ f ξ (M.succ r₁.k) w ∧ M.mem ξ (M.app f d) ∧
    (shiftedAtoms e₁ f).node w M.empty M.empty ∧ (shiftedAtoms e₁ f).node w r₁.s r₁.t ∧
    Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w) ∧
    Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w) := by
  obtain ⟨_,kw,_,ut,ua,_⟩ := turn.legal
  have qw := M.laws.infinity.1.2 _ kw
  obtain ⟨sx,fx⟩ := m₀.nat (M.laws.infinity.1.2 _ qw)
  have rows := decl.rows (e₁ := e₁) qw m₀.below codes small
  have dx := m₀.source _ m₀.dom _ (show M.mem (M.ordered r₁.u d) e₁.atoms.domain from ud)
  obtain ⟨ent,lt⟩ := rows.enter m₀.arrow m₀.source m₀.target m₀.rx m₀.types m₀.dom m₀.arity m₀.pay
    (ordered_parts m₀.source dx).2 sx fx ans.token hit
  obtain ⟨_,_,sched,_,switches⟩ := seven
  obtain ⟨a,b,key,_,_,_,ph,pc,_⟩ := sched _ qw
  have high := m₀.read qw ans.registered ent m₀.high ph
    (fun _ h => (switches _ _ h qw _ _ key).1) ans.high
  have cap := m₀.read qw ans.registered ent m₀.cap pc
    (fun _ h => (switches _ _ h qw _ _ key).2) ans.cap
  have read := restored link kw ut ud ua cut full decl codes small
  have sub := dispatch m₀.arrow m₀.source m₀.target m₀.rx m₀.subtype m₀.ux
    (fun _ h => (read _ h).1) hit
  have ok : Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w) := ⟨ent.1,ent.2.2.1,sub,high,cap⟩
  refine ⟨ent,lt,m₀.node under mx cx ent ans.blank,m₀.node under mx cx ent ans.current,
    ok,ent.1,ent.2.2.1,?_,high,cap⟩
  obtain ⟨l,hkey,hl⟩ := (e₁.auth _ _ _).mp ans.blank
  have ld := (under _ _ hkey).2
  have val := ent.2.2.2
  have xb := (ordered_parts m₀.target (m₀.target _ (m₀.arrow.1.2 _ m₀.pay).1 _ val)).2
  refine pass_filter m₀.arrow m₀.source m₀.target m₀.rx m₀.pay ax m₀.ux (m₀.rank _ ld) ?_
    e₁.pm hit xb val (by rwa [m₀.fixed _ ld])
  intro v vr vl
  exact (p₀.choices _ _ (rows _ vr).1 ut).mpr
    ⟨(read _ vr).1,(e₁.auth _ _ _).mpr ⟨l,hkey,vl⟩,(read _ vr).2⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
