import IU13BMountReplyStep
import IU13BMountReplyTaken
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem ground_step (tr : M.isTrans X) (rows : ActRows p₀ h₀ r₁ X) (turn : Turn p₀ h₀ r₁)
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) (sel : Pick M Clock r₁.n flag y') :
    StepLaw M X R p₀.filter e₁.atoms.high e₁.atoms.cap (M.succ r₁.k) r₁.n r₁.l r₁.k r₁.t r₁.u M.empty r₁.s M.two h₀ p₀.book.Tape p₀.book.Inputs (M.succ r₁.n) p₀.raw p₀.edges p₀.reach p₀.score p₀.first p₀.book.H p₀.book.Length flag y' := by
  intro v vr sub high cap
  have ut := ok v vr
  have leg : Loom.GStarI (e₁.selected p₀.filter).atoms (respond r₁ v) :=
    ⟨ut.1,ut.2.2.1,sub,high,cap⟩
  obtain ⟨b,s,raw,ev,od⟩ := pick turn leg sel
  have po := post turn leg
  have bx := rows.given
  have entered := tr _ bx.m16 _ po.active
  have pk := (cell tr bx.m13 po.record).2
  have pair := tr _ bx.m14 _ po.saved
  have code := (cell tr rows.m23 raw.step).1
  have step := tr _ bx.m16 _ raw.reached
  have len := (p₀.scheme.mount.len.2 _ raw.target).2
  rw [raw.length] at len
  have ranks := p₀.scheme.policies.ranked.2.2.1.map
  have na := (ranks.2 _ raw.reached).2
  have prev := (ranks.2 _ po.active).2
  exact ⟨b,tr _ bx.m12 _ raw.bit,s,tr _ rows.m25 _ raw.target,_,entered,
    written tr rows.m20 rows.m21 turn.hist raw,
    ⟨_,pk,_,pair,_,code,rfl,rfl,rfl,raw.step,rfl⟩,
    _,step,_,(cell tr bx.m17 na).2,_,(cell tr bx.m17 prev).2,raw.bit,raw.target,
    len,rfl,raw.edge,raw.reached,na,prev,raw.drop,ev,od⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
