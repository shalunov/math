import IU13BMountNearJoin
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

theorem cover_inputs (wood : Woodin M δ)
    (td : M.mem τ δ) (ud : M.atPair e.atoms.domain u d) (zd : M.mem z δ) :
    ∃ ρ, M.mem ρ δ ∧ Inaccessible M ρ ∧ M.mem z ρ ∧ M.mem τ ρ ∧ M.mem d ρ ∧ M.mem u (M.app W ρ) := by
  obtain ⟨ut,dd⟩ := pair_domain e.dm ud
  obtain ⟨r,rd,rs⟩ := (a₀.stages.2 _ (at_top _ _) _).mp (e.sub _ ut)
  obtain ⟨b,bd,tb,rb⟩ := IU13B1.Dom.above_both a₀.inc td rd
  obtain ⟨c,cd,zc,dc⟩ := IU13B1.Dom.above_both a₀.inc zd dd
  obtain ⟨l,ld,bl,cl⟩ := IU13B1.Dom.above_both a₀.inc bd cd
  obtain ⟨ρ,lr,sd,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₀.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) ld
  have br := ina.1.1.1 _ lr _ bl
  have cr := ina.1.1.1 _ lr _ cl
  exact ⟨ρ,sd,ina,ina.1.1.1 _ cr _ zc,ina.1.1.1 _ br _ tb,ina.1.1.1 _ cr _ dc,
    (a₀.stages.2 _ (below_top sd) _).mpr ⟨r,ina.1.1.1 _ br _ rb,rs⟩⟩

structure ForwardStep (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ k s t A τ u d z Z α ρ T j f μ V P' f' : M.obj) : Prop where
  small : M.mem α δ
  high : M.mem z ρ
  held : Envelope a₁ α ρ τ T j f (takeAlong a₁ Tree Γ A Z) μ V P' f'
  param : M.mem Z (M.app V μ)
  enters : Entered e₁ f' d (M.succ k) u
  raised : M.mem d (M.app f' τ)
  node : ShiftNode e₁ f' Γ k s t A u

def CanShift (e₁ : Equipped a₁ Tree Subtype High Cap) (Γ k s t A τ u d : M.obj) :=
  ∀ z, M.mem z δ → ∀ Z, ∃ α ρ T j f μ V P' f',
    ForwardStep e₁ Γ k s t A τ u d z Z α ρ T j f μ V P' f'

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
