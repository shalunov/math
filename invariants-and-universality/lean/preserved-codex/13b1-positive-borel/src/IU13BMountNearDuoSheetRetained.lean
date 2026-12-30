import IU13BMountNearDuoSheetPrefer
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
variable {flag want I₀ E₀ : M.obj}

theorem retained (turn : Turn p₀ h₀ r₁) (pref : Preferred p₀ I₀ E₀)
    (active : M.mem (ready M h₀) I₀) (pick : Pick M Clock r₁.n flag want)
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v)
    (m : AtCut e₁ d r₁.u R Z P f) (rows : ActRows p₀ h₀ r₁ Z) (iz : M.mem I₀ Z)
    (hit : M.mem w (M.app f R))
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w))
    (taken : Taken p₀ h₀ r₁ f P w flag want b y) :
    M.mem (ready M y) (M.app f I₀) := by
  have fix := m.still turn
  have el := m.arrow
  have tx := m.source
  have tp := m.target
  have a := taken.choice
  have bx := rows.given
  have up := lift_keep el tx tp m.rx bx.m1 bx.m2 bx.m3 bx.m4 bx.m5 bx.m6 bx.m7 bx.m8 bx.m9
    bx.m10 bx.m11 bx.m12 bx.m19 rows.m23 rows.m25 (tx _ bx.m12 _ pick.small.1) rows.m24 iz
    (keep_source turn pref active pick ok)
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have fl := (m.nat (M.omega_ord.1 _ tw _ pick.small.1)).2
  rw [fix.after,fix.date,fix.pointer,fix.length,fix.word,fix.first,fix.stem,fix.two,fl] at up
  have into i (h : M.mem i Z) := (el.1.2 _ h).1
  have zz := tp _ (into _ bx.m16) _ a.posted.active
  have yy := tp _ (into _ bx.m16) _ a.reached
  have code := (cell tp (into _ rows.m23) a.step).1
  have pk := (cell tp (into _ bx.m13) a.posted.record).2
  have pp := tp _ (into _ bx.m14) _ a.posted.saved
  exact up w hit leg.2.2.1 leg.2.2.2.1 leg.2.2.2.2 b a.bit y a.hist _ zz _ yy rfl
    ⟨_,pk,_,pp,_,code,rfl,rfl,rfl,a.step,rfl⟩ (or_iff_not_imp_left.mpr a.internal)
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
