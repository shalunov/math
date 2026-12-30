import IU13BMountSlotCompare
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

theorem indexed_of_chain (kw : M.mem k M.omega) (hm : M.Map h M.omega U)
    (base : M.mem M.empty k → Starts M (M.app h M.one))
    (step : ∀ i, M.mem (M.succ i) k →
      Adjacent M (M.app h (M.succ i)) (M.app h (M.succ (M.succ i)))) :
    Indexed M k h := by
  have key : ∀ i, M.mem i M.omega → M.mem i k → ∃ j x v, j = M.succ i ∧ x = M.ordered i v ∧ M.atPair h j x := by
    refine M.induct (push k (M.env h))
      (fun t => M.mem (t 0) (t 1) → ∃ j x v, j = M.succ (t 0) ∧ x = M.ordered (t 0) v ∧ M.atPair (t 2) j x)
      (by sets16410) ?_ ?_
    · intro lt
      obtain ⟨v,eq⟩ := base lt
      exact ⟨_,_,v,rfl,rfl,eq ▸ (hm.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).2⟩
    intro i iw prev ik
    have lo := M.omega_ord.2.1 _ kw _ ik _ (at_top M i)
    obtain ⟨_,_,v,rfl,rfl,atv⟩ := prev lo
    obtain ⟨j,x,y,eq,f⟩ := step i ik
    have e := (ordered_inj (M:=M) ((map_at hm atv).symm.trans eq)).1
    subst j
    exact ⟨_,_,y,rfl,rfl,f ▸ (hm.2 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw))).2⟩
  intro i ik
  obtain ⟨_,_,v,rfl,rfl,atv⟩ := key _ (M.omega_ord.1 _ kw _ ik) ik
  exact ⟨_,map_at hm atv⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
