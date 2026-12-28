import LMSWInternal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

/-- Upper bounds of internal countable arrays of countable ordinals. -/
def GridBound (M a : ZFSet.{u}) :=
  ∀ F ∈ M, IsFunc grid a F → ∃ z ∈ a, ∀ i y, pair i y ∈ F → y ∈ z

include U in
theorem grid_bound (p : Next M omega a) (h : Charts M omega a H)
    (code : Below M (prod grid omega) omega) (o : OrdinalSet omega.{u}) : GridBound M a := by
  intro F fm f
  by_contra n
  have all (y) (j : y ∈ a) : ∃ i ∈ grid, ∃ z ∈ a, pair i z ∈ F ∧ Within z y := by
    by_contra l
    apply n
    refine ⟨_,j,?_⟩
    intro i z k
    obtain ⟨m,a⟩ := pair_mem_prod.mp (f.1 k)
    exact (h.ord.2.2 _ a _ j).resolve_right (fun r =>
      l ⟨_,m,_,a,k,r.elim (fun s => .inr s.symm) (fun s => .inl s)⟩)
  have wm := h.low
  have gm := U.prod wm wm
  have tm := U.prod gm wm
  let L := relation a (prod grid omega) (fun y t =>
    ∃ i ∈ grid, ∃ k ∈ omega, ∃ z ∈ a, t = pair i k ∧ pair i z ∈ F ∧ Loc M H z y k)
  have w := (((two fm h.mem).cons gm).cons wm).cons h.high
  have v := (w.cons tm).cons h.high
  have lm : L ∈ M := relation_mem U h.high tm w (by unfold Loc; space_def U v)
  apply p.2.1.2 _ p.1
  refine least_index U h.high tm wm o code lm ?_ ?_
  · intro y j
    obtain ⟨i,m,z,a,t,l⟩ := all y j
    obtain ⟨k,e,b⟩ := h.covers _ a _ j l
    have q := pair_mem_prod.mpr ⟨m,e⟩
    exact ⟨_,q,rel_mem.mpr ⟨j,q,_,m,_,e,_,a,rfl,t,b⟩⟩
  intro y z t i j
  obtain ⟨_,_,_,_,_,_,_,_,rfl,x,y⟩ := rel_mem.mp i
  obtain ⟨_,_,_,_,_,_,_,_,u,x',z⟩ := rel_mem.mp j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp u
  obtain rfl := func_single f x x'
  exact h.reflect y z

include U in
theorem Charts.lift {N} (i : M ⊆ N) (h : Charts M omega a H) :
    Charts N omega a H := by
  have e {x y z} : Loc N H x y z ↔ Loc M H x y z := by
    refine ⟨?_,fun ⟨_,a,u,k⟩ => ⟨_,i a,u,k⟩⟩
    rintro ⟨w,_,t,l⟩
    have a := U.down h.mem t
    have n : ({x,w} : ZFSet) ∈ pair x w := mem_pair.mpr (.inr rfl)
    exact ⟨_,U.down (U.down a n) (mem_pair.mpr (.inr rfl)),t,l⟩
  refine ⟨i h.mem,i h.low,i h.high,h.ord,?_,fun n => h.range (e.mp n),
    fun s t => h.unique (e.mp s) (e.mp t),fun s t => h.reflect (e.mp s) (e.mp t)⟩
  intro x u y v k
  obtain ⟨z,l,m⟩ := h.covers _ u _ v k
  exact ⟨_,l,e.mpr m⟩

end IU1634.Internal
