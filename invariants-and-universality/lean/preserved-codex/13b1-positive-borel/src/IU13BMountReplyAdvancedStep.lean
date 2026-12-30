import IU13BMountReplyGround
import IU13BMountReplyApply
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

theorem advanced (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (fix : Still M f r₁) (rows : ActRows p₀ h₀ r₁ X) (rm : M.mem R X)
    (hit : M.mem w (M.app f R))
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w))
    (turn : Turn p₀ h₀ r₁) (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v)
    (sel : Pick M Clock r₁.n flag y')
    (next : M.app f (M.succ r₁.n) = M.succ r₁.n)
    (fl : M.app f flag = flag) (wa : M.app f y' = y') :
    ∃ b y, Advanced p₀ h₀ r₁ f P w flag y' b y := by
  have bx := rows.given
  have full := ground_step tx rows turn ok sel
  have up := step_up el tx tp rm bx.m1 bx.m2 bx.m3 bx.m4 bx.m5 bx.m6 bx.m7 bx.m8 bx.m9 bx.m10 bx.m11 bx.m12 bx.m19 rows.m20 rows.m21 rows.m22 rows.m23 bx.m15 bx.m16 bx.m17 rows.m24 rows.m25 rows.m26
    (tx _ bx.m12 _ sel.small.1) (tx _ bx.m12 _ sel.small.2) full
  rw [fix.after,fix.date,fix.pointer,fix.length,fix.word,fix.first,fix.stem,fix.two,
    next,fl,wa] at up
  have posted := new_post el tx tp fix bx rm hit leg (initial_law turn ok)
  obtain ⟨b,_,y,ym,Z,_,wr,co,pr⟩ := up w hit leg.2.2.1 leg.2.2.2.1 leg.2.2.2.2
  obtain ⟨B,_,D,_,A,_,pkt,rfl,rfl,raw,rfl⟩ := co
  obtain ⟨Y,_,i,_,j,_,bb,hy,len,rfl,edge,reached,ki,kj,lt,ev,od⟩ := pr
  have eq : B = packet₀ (shiftAnswer M f r₁ w) := pkt
  subst B
  exact ⟨b,y,bb,hy,ym,posted,raw,edge,reached,len,wr,⟨i,j,ki,kj,lt⟩,ev,od⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
