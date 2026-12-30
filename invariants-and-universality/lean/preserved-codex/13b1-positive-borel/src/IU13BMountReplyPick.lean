import IU13BMountReplyParity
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

def Pick (M : ZFCModel.{0}) (Clock n flag want : M.obj) :=
  ∃ k, M.mem k M.omega ∧
    ((n = M.app Clock k ∧ flag = M.empty ∧ M.mem want M.two) ∨
     (n = M.succ (M.app Clock k) ∧ flag = M.one ∧ want = M.empty))

theorem pick (turn : Turn p₀ h₀ r₁)
    (leg : Loom.GStarI (e₁.selected p₀.filter).atoms (respond r₁ w)) (sel : Pick M Clock r₁.n flag y') :
    ∃ x h', Trace p₀ h₀ (respond r₁ w) x h' ∧
      (flag = M.empty → x = y') ∧
      (flag ≠ M.empty → M.atPair p₀.first (answered M h₀ (respond r₁ w)) (ready M h')) := by
  have po := post turn leg
  obtain ⟨k,kw,ev|od⟩ := sel
  · obtain ⟨h',res⟩ := even_trace (r₂ := respond r₁ w) (p₀ := p₀) po.record po.saved po.active kw ev.1 ev.2.2
    exact ⟨y',h',res,fun _ => rfl,fun ne => (ne ev.2.1).elim⟩
  obtain ⟨x,h',read,res⟩ := odd_trace (r₂ := respond r₁ w) (p₀ := p₀) po.record po.saved po.active kw od.1
  exact ⟨x,h',res,fun eq => ((tags M).1 (eq.symm.trans od.2.1)).elim,fun _ => read⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
