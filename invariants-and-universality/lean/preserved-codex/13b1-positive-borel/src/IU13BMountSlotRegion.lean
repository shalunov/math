import IU13BMountSlotProtect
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


variable (le : Allows M P T J₀ J) (r₁₀₀ : Regions M P T J₀ I₀ Q₀ F₀ A₀ f₀ S₀ B₀ g₀)
  (keep : Keeps M P T J₀ J₁ J I₀) (r₁₀ : Regions M P T J₁ I₁ K F A₁ f₁ S₁ B₁ g₁)
include le r₁₀₀ keep r₁₀

theorem protected_inclusion : M.sub I₀ I₁ := by
  obtain ⟨L,c⟩ := M.cut I₀ (M.env I₁) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, M.mem x L ↔ M.mem x I₀ ∧ M.mem x I₁ at c
  have closed : Loom.BackwardClosedPositions M P T M.empty J₀ L := by
    refine ⟨fun _ m => r₁₀₀.exactG.1 _ ((c _).mp m).1,fun _ h => (M.laws.empty_spec _ h).elim,?_⟩
    intro x xp active
    apply (c _).mpr
    rcases active with ⟨xt,y,yl,xy⟩|⟨xt,next⟩
    · obtain ⟨yi,yj⟩ := (c _).mp yl
      have xi := r₁₀₀.exactG.2.2 _ xp (.inl ⟨xt,y,yi,xy⟩)
      have m := (keep.exact _ _).mpr ⟨le.sub _ _ xy,fun _ _ => ⟨xy,yi⟩⟩
      exact ⟨xi,r₁₀.exactG.2.2 _ xp (.inl ⟨xt,y,yj,m⟩)⟩
    refine ⟨r₁₀₀.exactG.2.2 _ xp (.inr ⟨xt,fun y yp xy => ((c _).mp (next y yp xy)).1⟩),
      r₁₀.exactG.2.2 _ xp (.inr ⟨xt,?_⟩)⟩
    intro y yp xy
    exact ((c _).mp (next y yp (le.other _ _ xp xt (keep.allow.sub _ _ xy)))).2
  exact fun x xi => ((c x).mp (r₁₀₀.least _ closed _ xi)).2

theorem protected_closed : Loom.BackwardClosedPositions M P T M.empty J I₁ := by
  have sub := protected_inclusion le r₁₀₀ keep r₁₀
  refine ⟨r₁₀.exactG.1,r₁₀.exactG.2.1,?_⟩
  intro x xp act
  rcases act with ⟨xt,y,yi,m⟩|⟨xt,h⟩
  · by_cases xi : M.mem x I₀
    · exact sub _ xi
    exact r₁₀.exactG.2.2 _ xp (.inl ⟨xt,y,yi,(keep.exact _ _).mpr ⟨m,fun p => (xi p).elim⟩⟩)
  exact r₁₀.exactG.2.2 _ xp (.inr ⟨xt,fun _ yp m => h _ yp (keep.allow.sub _ _ m)⟩)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
