import ResolvedCut1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A O H K Y : ZFSet.{u}}

def Star (K Y e : ZFSet.{u}) :=
  e ∪ (prod {K} (insert K Y) ∪ prod Y {K})

theorem star_iff :
    pair x y ∈ Star K Y e ↔ pair x y ∈ e ∨ (x = K ∧ (y = K ∨ y ∈ Y)) ∨ (x ∈ Y ∧ y = K) := by
  simp only [Star,mem_union,pair_mem_prod,mem_singleton,mem_insert_iff]

include B in
theorem star_in (km : K ∈ M) (ym : Y ∈ M) (em : e ∈ M) : Star K Y e ∈ M :=
  B.space.union em (B.space.union (B.space.prod (singleton_in B.space km)
    (insert_in B.space km ym)) (B.space.prod ym (singleton_in B.space km)))

theorem star_old (n : K ∉ d) : Induces (insert K d) (Star K Y e) d e := by
  refine ⟨fun _ t => mem_insert_of_mem _ t,?_⟩
  intro x l y t
  have a : x ≠ K := fun k => n (k ▸ l)
  have b : y ≠ K := fun k => n (k ▸ t)
  simp only [star_iff,a,b,false_and,and_false,or_false]

theorem star_row (h : Graph M b a d e) (n : K ∉ d) (l : z ∈ d) :
    (pair K z ∈ Star K Y e ↔ z ∈ Y) ∧ (pair z K ∈ Star K Y e ↔ z ∈ Y) := by
  have t : z ≠ K := fun k => n (k ▸ l)
  have f : pair K z ∉ e := fun m => n (pair_mem_prod.mp (h.2.2.1 m)).1
  have g : pair z K ∉ e := fun m => n (pair_mem_prod.mp (h.2.2.1 m)).2
  simp only [star_iff,t,f,g,true_and,false_and,and_true,and_false,false_or,or_false,iff_self,and_self]

include B in
theorem Graph.star (v : Levels M l a b c t) (h : Graph M b a d e)
    (kb : K ∈ b) (s : Y ⊆ d) :
    Graph M b a (insert K d) (Star K Y e) := by
  have k := B.transitive v.second.1 kb
  have o := cardinal_closed B.space v.first.1 v.first.2.1.1 v.first.2.1.2.1
  have l : d ⊆ insert K d := fun _ a => mem_insert_of_mem _ a
  have t : K ∈ insert K d := mem_insert _ _
  refine ⟨fun _ u => (mem_insert_iff.mp u).elim (fun e => e.symm ▸ kb) (fun g => h.1 g),
    small_insert B.space v.first.1 o k h.2.1,?_,?_⟩
  · intro z u
    rcases mem_union.mp u with w|w
    · obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (h.2.2.1 w)
      exact pair_mem_prod.mpr ⟨l a,l b⟩
    rcases mem_union.mp w with w|w <;> obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp w
    · rw [mem_singleton.mp a]
      exact pair_mem_prod.mpr ⟨t,(mem_insert_iff.mp b).elim (fun e => e.symm ▸ t) (fun u => l (s u))⟩
    rw [mem_singleton.mp b]
    exact pair_mem_prod.mpr ⟨l (s a),t⟩
  intro x i
  constructor
  · rcases mem_insert_iff.mp i with rfl|i
    · exact star_iff.mpr (.inr (.inl ⟨rfl,.inl rfl⟩))
    exact star_iff.mpr (.inl (h.2.2.2 _ i).1)
  intro y _ j
  apply star_iff.mpr
  rcases star_iff.mp j with j|⟨rfl,rfl|u⟩|⟨u,rfl⟩
  · obtain ⟨a,b⟩ := pair_mem_prod.mp (h.2.2.1 j)
    exact .inl ((h.2.2.2 _ a).2 _ b j)
  · exact .inr (.inl ⟨rfl,.inl rfl⟩)
  · exact .inr (.inr ⟨u,rfl⟩)
  exact .inr (.inl ⟨rfl,.inr u⟩)

end IU1634.Internal
