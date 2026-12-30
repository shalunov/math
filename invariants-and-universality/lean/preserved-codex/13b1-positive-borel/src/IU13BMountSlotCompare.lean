import IU13BMountSlotAdjacent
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

open Rule5.Frame.Uniform
variable {g' : M.obj}

theorem compare_slots (a : Materials M δ W θ Tower νL Pool Par)
    (test : ∀ Z : ZFCModel.{0}, Z.obj → Z.obj → Z.obj → Prop)
    (card : Scope.codesIn (fun V H r => test V H (r 0) (r 1)))
    (qw : M.mem q M.omega) (iq : M.mem i (M.succ q)) (jq : M.mem j (M.succ q)) :
    ∃ p, M.mem p a.codes ∧ Plain M a.rawStock a.free M.empty q p ∧
      ∀ η, M.mem η (M.succ θ) → M.mem δ η → ∀ g, M.Map g M.omega (M.app Tower η) →
        (M.atPair (M.app a.sats η) p g ↔ test M (M.app Tower η) (M.app g i) (M.app g j)) := by
  obtain ⟨window,ok,ps⟩ := a.wide
  obtain ⟨nm,vars,_,idx,rows⟩ := ps.empty_rows
  obtain ⟨φ,ev⟩ := card
  let slots : Nat → Slot M := fun
    | 0 => .bound i
    | _ => .bound j
  have valid : ∀ n, (slots n).ok a.var M.empty a.glob (M.succ q) := by
    rintro (_|n)
    · exact iq
    exact jq
  have ar := M.laws.infinity.1.2 _ qw
  have uniform := many_formula rows vars φ ar slots valid
  obtain ⟨p,read⟩ := finish_many rows uniform (q:=M.succ q) (fun _ _ e => e)
  obtain ⟨U,Sat,us⟩ := ps.nonempty
  obtain ⟨c,cr,form,free⟩ := (read _ _ us).1
  refine ⟨p,(a.prod _).mpr ⟨_,_,cr,nm,form⟩,⟨⟨c,cr,form⟩,_,rfl,?_⟩,?_⟩
  · intro l lp
    rw [form] at lp
    exact ((a.lift _ _ cr nm l).mp lp).elim (free l)
  intro η ht dh g gm
  have hit := (ok _ _).mpr ⟨η,ht,dh,(a.satMap.2 _ ht).2,rfl⟩
  apply ((read _ _ hit).2 g gm).trans
  apply ev M _ (ps.stage _ _ hit).1 (fun n => (slots n).read g)
  rintro (_|n)
  · exact (gm.2 _ (M.omega_ord.1 _ ar _ iq)).1
  exact (gm.2 _ (M.omega_ord.1 _ ar _ jq)).1

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
