import IU13BMountSlotReconstruct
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


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


/-- J₀ and J share every reply turn. A policy can choose fewer moves
on its own turn while the full arena stays fixed. -/
structure Allows (M : ZFCModel.{0}) (P T J₀ J : M.obj) : Prop where
  sub : ∀ x y, M.atPair J₀ x y → M.atPair J x y
  other : ∀ x y, M.mem x P → ¬M.mem x T → M.atPair J x y → M.atPair J₀ x y

theorem Allows.closed (a : Allows M P T J₀ J)
    (full : Loom.BackwardClosedPositions M P T M.empty J U) :
    Loom.BackwardClosedPositions M P T M.empty J₀ U := by
  refine ⟨full.1,full.2.1,fun x xp ok => full.2.2 _ xp ?_⟩
  rcases ok with ⟨xt,y,yu,xy⟩|⟨xt,n⟩
  · exact .inl ⟨xt,y,yu,a.sub _ _ xy⟩
  exact .inr ⟨xt,fun y yp m => n _ yp (a.other x y xp xt m)⟩

structure Keeps (M : ZFCModel.{0}) (P T J₀ J₁ J I₀ : M.obj) : Prop where
  allow : Allows M P T J₁ J
  exact : ∀ x y, M.atPair J₁ x y ↔ M.atPair J x y ∧
    (M.mem x I₀ → M.mem x T → M.atPair J₀ x y ∧ M.mem y I₀)

theorem keep_choices (M : ZFCModel.{0}) (P T J₀ J I₀ : M.obj) :
    ∃ J₁, Keeps M P T J₀ J₁ J I₀ := by
  obtain ⟨J₁,h⟩ := M.cut J (push I₀ (push T (M.env J₀)))
    (fun s => ∀ x y, s 0 = M.ordered x y → M.mem x (s 1) → M.mem x (s 2) →
      M.atPair (s 3) x y ∧ M.mem y (s 1)) (by sets16410)
  have see x y : M.atPair J₁ x y ↔ M.atPair J x y ∧
      (M.mem x I₀ → M.mem x T → M.atPair J₀ x y ∧ M.mem y I₀) := by
    apply (h _).trans
    refine and_congr_right fun _ => ⟨fun p => p _ _ rfl,?_⟩
    intro p _ _ eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
    exact p
  exact ⟨J₁,⟨fun _ _ m => ((see _ _).mp m).1,
    fun _ _ _ n m => (see _ _).mpr ⟨m,fun _ t => (n t).elim⟩⟩,see⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
