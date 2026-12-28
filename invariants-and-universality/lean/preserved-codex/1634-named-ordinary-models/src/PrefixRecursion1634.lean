import RowClock1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {i j x y z c W D R Z : ZFSet.{u}}

theorem pair_ne_null (x y : ZFSet.{u}) : pair x y ≠ ∅ := by
  intro h
  have m : ({x,y} : ZFSet.{u}) ∈ pair x y := mem_pair.mpr (.inr rfl)
  rw [h] at m
  exact notMem_empty _ m

include B in
theorem tick_read (cm : c ∈ M) (o : OrdinalSet c) (wm : W ∈ M)
    (h : ∀ i ∈ c, signalAt i ∈ W) (k : Ticks M c W R Z) (jc : j ∈ c)
    (u : i ⊆ c) (a : y ≠ ∅) :
    pair (pair j x) y ∈ PastRows M W Z i ↔ j ∈ i ∧ pair (pair j x) y ∈ W ∧
      pair (PastRows M W Z j) (pair (pair j x) y) ∈ R := by
  have clock := tick_clock B cm o wm h k
  constructor
  · intro t
    obtain ⟨w,r,_,l,m⟩ := mem_sep.mp t
    obtain ⟨_,_,v,q,n,g⟩ := (k _ (u l) _ w).mp m
    obtain rfl := (clock _ (u l)).2 _ v q
    obtain rfl := row_tag n
    exact ⟨l,w,g.resolve_left (fun ⟨_,_,_,e⟩ => a (pair_inj.mp e).2)⟩
  rintro ⟨l,w,t⟩
  have jm := B.transitive cm jc
  exact mem_sep.mpr ⟨w,_,jm,l,(k _ jc _ w).mpr
    ⟨_,jm,jc,(clock _ jc).1,tagged_in B (B.transitive wm w),.inr t⟩⟩

def PrefixEq (i D T : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ A p, p ≠ ∅ → (pair (pair j A) p ∈ D ↔ pair (pair j A) p ∈ T)

include B in
theorem Ground.prefix_recursion {V} (cm : c ∈ M) (o : OrdinalSet c) (wm : W ∈ M)
    (h : ∀ i ∈ c, signalAt i ∈ W) (v : Pow M W V) (rm : R ∈ M) :
    ∃ T ∈ M, T ⊆ W ∧ ∀ i ∈ c, ∃ D ∈ V, PrefixEq i D T ∧
      ∀ A p, p ≠ ∅ → (pair (pair i A) p ∈ T ↔ pair (pair i A) p ∈ W ∧
        pair D (pair (pair i A) p) ∈ R) := by
  obtain ⟨Z,m,t⟩ := B.cumulative cm o wm (tick_in B cm wm v.1 rm)
  have mem {i} (ic : i ∈ c) : PastRows M W Z i ∈ V :=
    (v.2 _).mpr ⟨B.past wm m (B.transitive cm ic),fun _ k => (mem_sep.mp k).1⟩
  have k : Ticks M c W R Z := by
    intro i l z s
    exact (t _ l _ s).trans (rel_mem.trans (by simp [mem l,s]))
  refine ⟨_,B.past wm m cm,fun _ t => (mem_sep.mp t).1,?_⟩
  intro i l
  refine ⟨_,mem l,?_,?_⟩
  · intro j n x y a
    have u := o.1 _ l _ n
    rw [tick_read B cm o wm h k u (o.1 _ l) a,tick_read B cm o wm h k u (fun _ e => e) a]
    simp only [n,u,true_and]
  intro A p a
  exact (tick_read B cm o wm h k l (fun _ e => e) a).trans (and_iff_right l)

end IU1634.Internal
