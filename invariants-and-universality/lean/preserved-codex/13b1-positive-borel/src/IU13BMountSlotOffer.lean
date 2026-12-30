import IU13BMountSlotPreferred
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
variable {E' : M.obj}

def Offers (M : ZFCModel.{0}) (Ω Θ δ Ar Tower Sats Lang Pay u : M.obj) :=
  ∃ k q n β η U g S C B, M.mem k Ω ∧ q = M.succ k ∧ n = M.succ q ∧ M.atPair Ar u n ∧
    η = M.succ β ∧ M.mem η Θ ∧ M.mem δ β ∧ M.atPair Tower η U ∧ M.atPair Sats η S ∧
    M.atPair Lang u C ∧ M.atPair Pay u B ∧ M.Map g Ω U ∧ M.atPair g q β ∧
    (∀ i, M.mem i k → ∃ j z y, j = M.succ i ∧ z = M.ordered i y ∧ M.atPair g j z) ∧
    (∀ p, M.mem p B ↔ M.mem p C ∧ M.atPair S p g)

theorem offer_iff : Offers M M.omega (M.succ θ) δ e.atoms.arity Tower a₀.sats e.lang e.payload u ↔
    M.mem u e.atoms.types ∧ Placed e u := by
  obtain ⟨_,lev⟩ := a₀.lev.1
  constructor
  · rintro ⟨k,_,_,β,_,U,g,S,C,B,kw,rfl,rfl,ar,rfl,bt,db,rank,sat,lang,pay,gm,endAt,labels,truth⟩
    refine ⟨(pair_domain e.ar ar).1,k,β,g,kw,ar,bt,db,?_,?_,map_at gm endAt,?_⟩
    · rw [map_at lev rank]; exact gm
    · intro i ik
      obtain ⟨_,_,y,rfl,rfl,gy⟩ := labels i ik
      exact ⟨y,map_at gm gy⟩
    rw [map_at e.lm lang,map_at a₀.satMap sat,map_at e.pm pay]
    exact truth
  rintro ⟨ut,k,β,g,kw,ar,bt,db,gm,ind,last,truth⟩
  refine ⟨k,_,_,β,_,_,g,_,_,_,kw,rfl,rfl,ar,rfl,bt,db,(lev.2 _ bt).2,(a₀.satMap.2 _ bt).2,
    (e.lm.2 _ ut).2,(e.pm.2 _ ut).2,gm,last ▸ (gm.2 _ (M.laws.infinity.1.2 _ kw)).2,?_,truth⟩
  intro i ik
  obtain ⟨y,eq⟩ := ind _ ik
  exact ⟨_,_,y,rfl,rfl,eq ▸ (gm.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ ik))).2⟩

def Stock (e : Equipped a₀ Tree Subtype High Cap) (E E' : M.obj) :=
  ∀ u, M.mem u E' ↔ M.mem u E ∧ M.mem u e.atoms.types ∧ Placed e u

theorem stock (e : Equipped a₀ Tree Subtype High Cap) (E : M.obj) : ∃ E', Stock e E E' := by
  obtain ⟨E',h⟩ := M.cut E (push M.omega (push (M.succ θ) (push δ (push e.atoms.arity
    (push Tower (push a₀.sats (push e.lang (M.env e.payload))))))))
    (fun v => Offers M (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0))
    (by unfold Offers; sets16410)
  exact ⟨E',fun _ => (h _).trans (and_congr Iff.rfl offer_iff)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
