import IU13BMountSlotRegion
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


theorem score_preserved (a : Allows M P T J₁ J)
    (rank : Loom.ReachRank M P T M.empty J₁ I₁ K F) : Loom.ReachRank M P T M.empty J I₁ K F := by
  refine ⟨rank.1,rank.2.1,rank.2.2.1,?_⟩
  intro x v xv
  have xp := rank.2.1 _ (pair_domain rank.2.2.1.map xv).1
  have includeEdge (y) (m : Loom.RankEdge M J₁ I₁ F x v y) : Loom.RankEdge M J I₁ F x v y :=
    ⟨m.1,a.sub _ _ m.2.1,m.2.2⟩
  rcases rank.2.2.2 _ _ xv with base|⟨xt,y,ym⟩|⟨xt,n⟩
  · exact .inl base
  · exact .inr (.inl ⟨xt,y,includeEdge _ ym⟩)
  exact .inr (.inr ⟨xt,fun y yp xy => includeEdge _ (n y yp (a.other x y xp xt xy))⟩)

theorem preserve_choices
    (le : Allows M P T J₀ J) (r₀ : Regions M P T J₀ I₀ Q₀ F₀ A₀ f₀ S₀ B₀ g₀) :
    ∃ I₁ K F A f S B g, Regions M P T J I₁ K F A f S B g ∧ M.sub I₀ I₁ ∧
      ∀ x, M.mem x I₀ → M.mem x T → M.atPair J₀ x (M.app f x) ∧ M.mem (M.app f x) I₀ := by
  obtain ⟨J₁,keep⟩ := keep_choices M P T J₀ J I₀
  obtain ⟨G,K,F,A,f,S,B,g,pr⟩ := regions M P T J₁
  have sub := protected_inclusion le r₀ keep pr
  have al := keep.allow
  refine ⟨G,K,F,A,f,S,B,g,⟨score_preserved al pr.ranked,protected_closed le r₀ keep pr,
    fun _ h => pr.least _ (al.closed h),pr.openDomain,pr.openMap,
    fun _ m => ⟨al.sub _ _ (pr.openMove _ m).1,(pr.openMove _ m).2⟩,pr.safe,pr.closedDomain,
    pr.closedMap,fun _ m => al.sub _ _ (pr.closedMove _ m)⟩,sub,?_⟩
  intro x xi xt
  exact ((keep.exact _ _).mp (pr.open_answer (sub _ xi) xt).2.1).2 xi xt

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
