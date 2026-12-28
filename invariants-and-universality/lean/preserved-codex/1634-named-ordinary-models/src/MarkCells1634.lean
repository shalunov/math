import GraphPreserve1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def Vacant (M b r i z : ZFSet.{u}) := ¬ ∃ x ∈ b, HasImage M r i x z

def Blanks (M b D d r : ZFSet.{u}) := relation D (atoms b) (fun i A =>
  ∃ z ∈ d, A = pair one z ∧ Vacant M b r i z)

def Marked (D d r : ZFSet.{u}) := ∀ i ∈ D, ∀ z ∈ d, BlockedAt r i z ∨ ∃ x, Paint r i x z

include B v in
theorem blanks_code (dm : d ∈ M) (rm : r ∈ M) (m : D ∈ M) : Blanks M b D d r ∈ M := by
  have h := B.space
  have z := B.transitive B.bits zero_digit
  have n := B.transitive B.bits one_digit
  have w := (((two dm rm).cons v.second.1).cons z).cons n
  have k := atoms_in B.space v.second.1 z
  have l := (w.cons k).cons m
  exact relation_mem h m k w (by unfold Vacant HasImage Img; space_def h l)

include B v in
theorem blanks_small (sm : AtMost M omega D) (tm : AtMost M omega d)
    (l : D ⊆ c) (rm : r ∈ M) : Support M c b a (Blanks M b D d r) := by
  have u := blanks_code B v tm.1 rm sm.1
  have w := sm.times B tm B.omega_square
  have n := B.transitive B.bits one_digit
  let R := relation (prod D d) (Blanks M b D d r)
    (fun p y => ∃ i ∈ M, ∃ z ∈ M, ∃ A ∈ M, p = pair i z ∧ A = pair one z ∧ y = pair i A)
  have e : R ∈ M := B.rel w.1 u (by internal_def)
  refine ⟨u,?_,_,v.first.2.1.1,B.image_bound B.omega_square w.1 u e w.2 ?_ ?_⟩
  · intro y t
    unfold Blanks relation at t
    obtain ⟨i,k,A,h,rfl,_⟩ := (mem_sep.mp t).2
    exact pair_mem_prod.mpr ⟨l k,h⟩
  · intro p x y a b
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩ := rel_mem.mp a
    obtain ⟨_,_,_,_,_,_,_,_,h,rfl,rfl⟩ := rel_mem.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    rfl
  intro y t
  unfold Blanks relation at t
  obtain ⟨i,k,A,_,rfl,_⟩ := (mem_sep.mp t).2
  obtain ⟨_,_,z,h,rfl,_⟩ := rel_mem.mp t
  have zm := B.transitive tm.1 h
  have j := pair_mem_prod.mpr ⟨k,h⟩
  exact ⟨_,j,rel_mem.mpr ⟨j,t,_,B.transitive sm.1 k,_,zm,_,B.space.pairing n zm,rfl,rfl,rfl⟩⟩

include B v in
theorem mark_all (m : d ⊆ b) : Marked D d (r ∪ Blanks M b D d r) := by
  intro i k z h
  by_cases a : ∃ x ∈ b, HasImage M r i x z
  · obtain ⟨x,l,e⟩ := a
    exact .inr ⟨x,mem_union.mpr (.inl ((has_image_iff B v.second.1 l (m h)).mp e))⟩
  exact .inl (mem_union.mpr (.inr (rel_mem.mpr ⟨k,ban_mem (m h),_,h,rfl,a⟩)))

theorem mark_paint :
    Paint (r ∪ Blanks M b D d r) i x z ↔ Paint r i x z := by
  refine ⟨fun a => ?_,fun t => mem_union.mpr (.inl t)⟩
  rcases mem_union.mp a with l|t
  · exact l
  obtain ⟨_,_,_,_,e,_⟩ := rel_mem.mp t
  exact (image_ne_ban e).elim
end IU1634.Internal
