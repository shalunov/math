import OrdinalRecursion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X R : ZFSet.{u}}

include B in
theorem Ground.cumulative (ha : a ∈ M) (o : OrdinalSet a) (hx : X ∈ M) (hr : R ∈ M) :
    ∃ Z ∈ M, ∀ i ∈ a, ∀ x ∈ X, pair i x ∈ Z ↔ pair (PastRows M X Z i) x ∈ R := by
  let Z := History M a X R
  have hm : Z ∈ M := B.history ha hx hr
  refine ⟨Z,hm,byOrdinal (C := fun i =>
    ∀ x ∈ X, pair i x ∈ Z ↔ pair (PastRows M X Z i) x ∈ R) o ?_⟩
  intro i hi ih
  have im := B.transitive ha hi
  have pm := B.past hx hm im
  let D := PastRows M X Z i
  let F := relation a X (fun j x => (j ∈ i ∧ pair j x ∈ Z) ∨ (j = i ∧ pair D x ∈ R))
  have fm : F ∈ M := B.rel ha hx (by internal_def)
  have before (j) (hj : j ∈ i) (x) (w : x ∈ X) : pair j x ∈ F ↔ pair j x ∈ Z := by
    have ne : j ≠ i := fun e => mem_irrefl _ (e ▸ hj)
    unfold F
    rw [rel_mem]
    exact ⟨fun t => (t.2.2.resolve_right (fun a => ne a.1)).2,
      fun t => ⟨o.1 _ hi _ hj,w,.inl ⟨hj,t⟩⟩⟩
  have atI (x) (w : x ∈ X) : pair i x ∈ F ↔ pair D x ∈ R := by
    unfold F
    rw [rel_mem]
    exact ⟨fun t => (t.2.2.resolve_left (fun a => mem_irrefl _ a.1)).2,
      fun t => ⟨hi,w,.inr ⟨rfl,t⟩⟩⟩
  have good : ValidThrough M X R F i := by
    intro j jm hj x _ w
    rw [B.byRule hx fm jm,past_eq (M := M) (Z := Z) (by
      intro k hk
      exact before k (hj.elim (fun l => o.2.1 _ hi _ l _ hk) (fun l => l ▸ hk)))]
    rcases hj with hj|rfl
    · exact (before j hj x w).trans (ih j hj x w)
    exact atI x w
  intro x w
  refine Iff.trans ?_ (atI x w)
  constructor
  · intro t
    obtain ⟨_,_,A,am,k,v⟩ := rel_mem.mp t
    exact (history_agree B ha o hx R i hi A am k F fm good x w).mp v
  exact fun t => rel_mem.mpr ⟨hi,w,_,fm,good,t⟩

end IU1634.Internal
