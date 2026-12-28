import EndingUniversals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {a b F H N x : ZFSet.{u}}

theorem charts_extend (s : M ⊆ N) (f : Charts M a b F) (B : Space M) :
    Charts N a b F := by
  have k {x y i} (h : Loc N F x y i) : Loc M F x y i := by
    obtain ⟨v,_,e,t⟩ := h
    exact ⟨v,B.down (B.down (B.down f.mem e) (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl)),e,t⟩
  refine ⟨s f.mem,s f.low,s f.high,f.ord,?_,fun h => f.range (k h),
    fun i j => f.unique (k i) (k j),fun i j => f.reflect (k i) (k j)⟩
  intro x c y d e
  obtain ⟨i,l,v,m,r,t⟩ := f.covers _ c _ d e
  exact ⟨_,l,v,s m,r,t⟩

def BoundedBox (b H x t : ZFSet.{u}) :=
  ∀ i ∈ b, ∀ j ∈ b, Within x i → Within x j →
    ∀ y ∈ b, pair (pair i j) y ∈ H → Within t y

def AddressAt (M b F H x z t : ZFSet.{u}) :=
  ∃ i ∈ b, ∃ j ∈ b, ∃ y ∈ b, pair (pair i j) y ∈ H ∧
    ∃ k ∈ M, ∃ l ∈ M, ∃ m ∈ M, (∃ d ∈ M, d = pair l m ∧ t = pair k d) ∧
      Loc M F x i k ∧ Loc M F x j l ∧ Loc M F y z m

include U in
theorem bounded_box (c : Charts M a b F) (o : OrdinalSet a) (k : Below M (prod a (prod a a)) a)
    (n : ¬ Below M b a) (hm : H ∈ M) (h : IsFunc (prod b b) b H) (i : x ∈ b) :
    ∃ t ∈ b, BoundedBox b H x t := by
  by_contra bad
  apply n
  have p := U.prod c.low (U.prod c.low c.low)
  let T := relation b (prod a (prod a a)) (AddressAt M b F H x)
  have r := (two c.mem hm).cons (U.down c.high i)
  have s := (r.cons p).cons c.high
  have tm : T ∈ M := relation_mem U c.high p r (by unfold AddressAt Loc; space_def U s)
  refine least_index U c.high p c.low o k tm ?_ ?_
  · intro z u
    have v : ¬ BoundedBox b H x z := fun w => bad ⟨z,u,w⟩
    unfold BoundedBox at v
    push Not at v
    obtain ⟨i',j,j',l,t,m,y,a',b',d⟩ := v
    have q : Within y z := by
      rcases c.ord.2.2 _ u _ a' with e|e|e
      · exact .inl e
      · exact .inr e
      exact (d (.inl e)).elim
    obtain ⟨k,f,g⟩ := c.covers x i _ j t
    obtain ⟨p,w,o⟩ := c.covers x i _ l m
    obtain ⟨r,s,a⟩ := c.covers _ a' _ u q
    have h : tuple k p r ∈ prod _ (prod _ _) := pair_mem_prod.mpr ⟨f,pair_mem_prod.mpr ⟨w,s⟩⟩
    exact ⟨_,h,rel_mem.mpr ⟨u,h,_,j,_,l,_,a',b',_,U.down c.low f,_,U.down c.low w,
      _,U.down c.low s,⟨_,U.pairing (U.down c.low w) (U.down c.low s),rfl,rfl⟩,g,o,a⟩⟩
  intro z z' t e e'
  obtain ⟨_,_,_,_,_,_,_,_,w,_,_,_,_,_,_,⟨_,_,rfl,rfl⟩,l,r,g⟩ := rel_mem.mp e
  obtain ⟨_,_,_,_,_,_,_,_,w',_,_,_,_,_,_,⟨_,_,rfl,eq⟩,l',r',g'⟩ := rel_mem.mp e'
  obtain ⟨rfl,rfl,rfl⟩ := tuple_eq eq
  obtain rfl := c.reflect l l'
  obtain rfl := c.reflect r r'
  obtain rfl := func_single h w w'
  exact c.reflect g g'

end IU1634.Internal
