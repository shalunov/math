import WideSeparation1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {c b a K X Y D R E S : ZFSet.{u}}

def SamePayload (b D R E S : ZFSet.{u}) :=
  ∀ i ∈ D, i ∈ E → ∀ x ∈ b, pair i x ∈ R ↔ pair i x ∈ S

theorem SamePayload.symm (h : SamePayload b D R E S) : SamePayload b E S D R :=
  fun i l t x u => (h i t l x u).symm

theorem SamePayload.left (h : SamePayload b D R E S) (k : S ⊆ prod E b)
    {i x} (j : i ∈ D) (t : x ∈ b) : pair i x ∈ R ∪ S ↔ pair i x ∈ R :=
  ⟨fun m => (mem_union.mp m).elim id (fun u => (h i j (pair_mem_prod.mp (k u)).1 x t).mpr u),
    fun u => mem_union.mpr (.inl u)⟩

theorem SamePayload.locks (h : SamePayload b D R E S) (r : R ⊆ prod D b) (s : S ⊆ prod E b) :
    Locks b (D ∪ E) (R ∪ S) D R ∧ Locks b (D ∪ E) (R ∪ S) E S := by
  refine ⟨⟨fun _ e => mem_union.mpr (.inl e),fun _ e => mem_union.mpr (.inl e),
    fun _ i _ j _ _ t => and_congr (h.left s i t) (h.left s j t)⟩,?_⟩
  rw [show D ∪ E = E ∪ D by ext; simp [or_comm],show R ∪ S = S ∪ R by ext; simp [or_comm]]
  exact ⟨fun _ e => mem_union.mpr (.inl e),fun _ e => mem_union.mpr (.inl e),
    fun _ i _ j _ _ t => and_congr (h.symm.left r i t) (h.symm.left r j t)⟩

include B in
theorem merge_tiers (v : StepBound M K a) (d : D ∈ M) (e : E ∈ M)
    (r : Tier M c b a D R) (s : Tier M c b a E S) (h : SamePayload b D R E S) :
    Tier M c b a (D ∪ E) (R ∪ S) := by
  refine ⟨fun _ t => (mem_union.mp t).elim (fun u => r.1 u) (fun u => s.1 u),
    ⟨K,v.next.1,v.base.sum B d e (v.reduce B d r.2.1) (v.reduce B e s.2.1)⟩,?_,?_⟩
  · intro z t
    rcases mem_union.mp t with t|t
    · obtain ⟨i,u,x,w,rfl⟩ := mem_prod.mp (r.2.2.1 t)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl u),w⟩
    obtain ⟨i,u,x,w,rfl⟩ := mem_prod.mp (s.2.2.1 t)
    exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr u),w⟩
  intro i u
  rcases mem_union.mp u with j|j
  · obtain ⟨A,m,t,k,f⟩ := r.2.2.2 _ j
    exact ⟨A,m,t,k,fun x w => (f _ w).trans (h.left s.2.2.1 j w).symm⟩
  obtain ⟨A,m,t,k,f⟩ := s.2.2.2 _ j
  refine ⟨A,m,t,k,fun x w => ?_⟩
  rw [show R ∪ S = S ∪ R by ext; simp [or_comm]]
  exact (f _ w).trans (h.symm.left r.2.2.1 j w).symm

def Matched (M b X Y : ZFSet.{u}) := OnPairs M (SamePayload b) X Y

include B in
theorem merge_rows (v : StepBound M K a) (r : Row M c b a X) (s : Row M c b a Y)
    (m : Matched M b X Y) :
    ∃ W, Row M c b a W ∧ RowLe M b W X ∧ RowLe M b W Y ∧
      ∀ d u e w, X = pair d u → Y = pair e w → W = pair (d ∪ e) (u ∪ w) := by
  obtain ⟨D,d,R,t,rfl,h⟩ := r
  obtain ⟨E,e,S,u,rfl,k⟩ := s
  obtain ⟨_,_,_,_,_,_,_,_,l,j,x⟩ := m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  have a := B.space.union d e
  have b := B.space.union t u
  obtain ⟨p,q⟩ := x.locks h.2.2.1 k.2.2.1
  refine ⟨_,⟨_,a,_,b,rfl,merge_tiers B v d e h k x⟩,⟨_,a,_,b,D,d,R,t,rfl,rfl,p⟩,
    ⟨_,a,_,b,E,e,S,u,rfl,rfl,q⟩,?_⟩
  intro d r e s i j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  rfl

end IU1634.Internal
