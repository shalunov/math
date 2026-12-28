import SingleColumn1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B in
theorem Tier.grow {k h} (m : Tier M c b k d r) (t : StepBound M h k) (inf : omega ∈ k)
    (cm : c ∈ M) (bm : b ∈ M) (ic : i ∈ c) (xb : x ∈ b) :
    Tier M c b k (insert i d) (insert (pair i x) r) := by
  have im := B.transitive cm ic
  have xm := B.transitive bm xb
  have o := cardinal_closed B.space t.mem inf t.next.2.1
  have row {j y} : pair j y ∈ insert (pair i x) r ↔ (j = i ∧ y = x) ∨ pair j y ∈ r :=
    mem_insert_iff.trans (or_congr_left pair_inj)
  refine ⟨fun _ k => (mem_insert_iff.mp k).elim (fun e => e.symm ▸ ic) (fun g => m.1 g),
    small_insert B.space t.mem o im m.2.1,?_,?_⟩
  · intro z h
    rcases mem_insert_iff.mp h with rfl|u
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,xb⟩
    obtain ⟨_,l,_,k,rfl⟩ := mem_prod.mp (m.2.2.1 u)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ l,k⟩
  intro j h
  by_cases a : j = i
  · subst j
    by_cases u : i ∈ d
    · obtain ⟨R,rm,l,q,f⟩ := m.2.2.2 i u
      refine ⟨_,insert_in B.space xm rm,fun _ k => (mem_insert_iff.mp k).elim
        (fun e => e.symm ▸ xb) (fun k => l k),small_insert B.space t.mem o xm q,?_⟩
      intro y n
      rw [mem_insert_iff,row,f y n,and_iff_right rfl]
    refine ⟨_,singleton_in B.space xm,fun _ k => (mem_singleton.mp k).symm ▸ xb,
      ⟨_,t.next.1,B.singleton_bound t.base xm⟩,?_⟩
    intro y _
    have n : pair i y ∉ r := fun k => u (pair_mem_prod.mp (m.2.2.1 k)).1
    rw [mem_singleton,row,and_iff_right rfl,or_iff_left n]
  obtain ⟨R,rm,l,q,f⟩ := m.2.2.2 j ((mem_insert_iff.mp h).resolve_left a)
  exact ⟨_,rm,l,q,fun y n => by rw [row,f y n,or_iff_right (fun t => a t.1)]⟩

theorem Locks.grow (b d r i : ZFSet.{u}) (w : ∀ j, pair j x ∉ r) :
    Locks b (insert i d) (insert (pair i x) r) d r := by
  refine ⟨fun _ t => mem_insert_of_mem _ t,fun _ t => mem_insert_of_mem _ t,?_⟩
  intro j _ k _ n y _
  refine ⟨?_,fun t => ⟨mem_insert_of_mem _ t.1,mem_insert_of_mem _ t.2⟩⟩
  rintro ⟨u,t⟩
  rcases mem_insert_iff.mp u with u|u <;> rcases mem_insert_iff.mp t with t|t
  · exact (n ((pair_inj.mp u).1.trans (pair_inj.mp t).1.symm)).elim
  · exact (w k ((pair_inj.mp u).2 ▸ t)).elim
  · exact (w j ((pair_inj.mp t).2 ▸ u)).elim
  exact ⟨u,t⟩

end IU1634.Internal
