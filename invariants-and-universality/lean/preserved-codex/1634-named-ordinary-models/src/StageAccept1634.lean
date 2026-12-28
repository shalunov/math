import BundleTopology1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y W D V F T A L : ZFSet.{u}}

def ReadsTable (Y V F L A : ZFSet.{u}) (test : ZFSet.{u} → Prop) :=
  IsFunc V Y L ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ u v, pair x u ∈ L → pair y v ∈ L →
    (pair u v ∈ A ↔ ∃ a ∈ V, pair (pair x y) a ∈ F ∧ test a)

def StageAccept (Y D : ZFSet.{u}) :=
  relation Y Y (fun x y => ∃ t ∈ Y, pair (pair x y) t ∈ D ∧ ∃ n ∈ omega, n ∈ t)

include U in
theorem stage_accept (wm : omega ∈ M) (y : Pow M omega Y) (dm : D ∈ M) :
    StageAccept Y D ∈ M := by
  have a := two dm wm
  have t := (a.cons y.1).cons y.1
  exact relation_mem U y.1 y.1 a (by space_def U t)

theorem stage_sigma (f : IsFunc (prod Y Y) Y D) (h : AllFSigma D Y) : SigmaTest Y (StageAccept Y D) := by
  let _ : TopologicalSpace ↥Y := realTop Y
  have c (k : ℕ) := h _ (number_mem k)
  choose F closed e using c
  refine ⟨fun n => F n.unpair.1 n.unpair.2,fun n => closed _ _,?_⟩
  intro x z
  constructor
  · intro s
    obtain ⟨_,_,t,_,u,_,a,b⟩ := rel_mem.mp s
    obtain ⟨k,rfl⟩ := numbered a
    have r : (x,z) ∈ OneSet D Y (number k) := ⟨t,u,b⟩
    rw [e,Set.mem_iUnion] at r
    obtain ⟨j,m⟩ := r
    exact ⟨Nat.pair k j,by simpa only [Nat.unpair_pair] using m⟩
  rintro ⟨i,m⟩
  have s : (x,z) ∈ OneSet D Y (number i.unpair.1) := by
    rw [e,Set.mem_iUnion]
    exact ⟨_,m⟩
  obtain ⟨_,u,b⟩ := s
  exact rel_mem.mpr ⟨x.property,z.property,_,(pair_mem_prod.mp (f.1 u)).2,u,_,number_mem _,b⟩

theorem stage_eq (s : StageFunction M W Y D) {x y} (a : x ∈ Y) (b : y ∈ Y) :
    pair x y ∈ StageAccept Y D ↔ ∃ n ∈ omega, TruthBit M W n x y := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,q,_,i,j⟩ := rel_mem.mp h
    exact ⟨_,i,(s.2.2.2 _ a _ b _ q _ i).mp j⟩
  rintro ⟨n,i,j⟩
  obtain ⟨z,q,_⟩ := s.2.2.1.2 _ (pair_mem_prod.mpr ⟨a,b⟩)
  exact rel_mem.mpr ⟨a,b,z,(pair_mem_prod.mp (s.2.2.1.1 q)).2,q,n,i,(s.2.2.2 _ a _ b _ q _ i).mpr j⟩

theorem pow_unique {X Y Z} (x : Pow M X Y) (y : Pow M X Z) : Y = Z :=
  ZFSet.ext fun _ => (x.2 _).trans (y.2 _).symm

variable {a b c t O H τ r : ZFSet.{u}} {P : Plain M a b c}
    (B : Ground M l) (k : Levels M l a b c t) {C : Comparison P O H}
    (R : Continuation C τ r) {G : Set R.full.Conditions}

include B k in
theorem continuation_test (g : Generic R.full G) (sm : τ ∈ M) (sn : HereditaryName C.graph τ)
    (s : Roster M b (records M b) r) :
    let N := extension R.full G
    let F := val C.graph (restrictFilter C.graph G) τ
    ∃ Y, Pow N omega Y ∧ ∃ L ∈ N, ∃ A ∈ N,
      ReadsTable Y b F L A (Accepted (records M b) r (RealizedRecord C.graph G)) ∧ SigmaTest Y A := by
  obtain ⟨Y,D,d,f⟩ := weights_fsigma B.axioms B.nat B.bits R.tests g
  obtain ⟨Y',y,L,m,e,w⟩ := R.reals.2.2.1 g
  obtain rfl := pow_unique d.1 y
  have inc := stock_in_extension R.full g B.axioms.basic
  have a := stage_accept (generic_space B.axioms g) (inc B.nat) d.1 d.2.1
  refine ⟨Y,d.1,L,m,_,a,⟨e.1,?_⟩,stage_sigma d.2.2.1 f⟩
  intro x i y j u v l o
  have h := (pair_mem_prod.mp (e.1.1 l)).2
  have t := (pair_mem_prod.mp (e.1.1 o)).2
  exact (stage_eq d h t).trans (continuation_trace B k R g sm sn s (pair_mem_prod.mpr ⟨i,j⟩)
    ((w _ i _ h).mp l) ((w _ j _ t).mp o))

end IU1634.Internal
