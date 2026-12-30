import IU13BMountSlotWiden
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


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}

theorem allow_edges (p : Board M U I Z₀ Clock L A typed raw₀ P T J₀)
    (sub : M.sub A B) :
    ∃ J, Board M U I Z₀ Clock L B typed raw₀ P T J ∧ Allows M P T J₀ J := by
  obtain ⟨J,j⟩ := M.relate P P
    (push M.empty (push M.one (push M.two (push B (push typed (M.env raw₀))))))
    (fun q => Edge M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 0) (q 1))
    (by unfold Edge; sets16410)
  change M.Rel P P J (Edge M M.empty M.one M.two B typed raw₀) at j
  refine ⟨J,⟨p.pos,j,p.turn⟩,?_,?_⟩
  · intro x y xy
    have xp : M.mem x P := by
      obtain ⟨_,_,k,_,eq⟩ := p.edges.1 _ xy
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
      exact k
    have yp := Scope.frozen_target p.edges xy
    apply (j.2 _ _ xp yp).mpr
    rcases (p.edges.2 _ _ xp yp).mp xy with ⟨h,t,u,a,b,c,d⟩|other
    · exact .inl ⟨h,t,u,a,b,c,sub _ d⟩
    exact .inr other
  intro x y xp xt xy
  have yp := Scope.frozen_target j xy
  apply (p.edges.2 _ _ xp yp).mpr
  rcases (j.2 _ _ xp yp).mp xy with ⟨h,_,_,eq,_⟩|other
  · exact (xt ((p.turn _).mpr ⟨xp,.inl ⟨h,eq⟩⟩)).elim
  exact .inr other

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
