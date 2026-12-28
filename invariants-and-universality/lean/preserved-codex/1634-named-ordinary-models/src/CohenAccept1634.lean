import StageAccept1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y V F X D L r : ZFSet.{u}}

include U in
theorem explicit_test (vm : V ∈ M) (ym : Y ∈ M) (lm : L ∈ M) (l : Injects V Y L)
    (xm : X ∈ M) (dm : D ∈ M) (rm : r ∈ M) (fm : F ∈ M)
    {holds : ZFSet.{u} → Prop} (h : ∀ x, x ∈ D ↔ holds x) :
    ∃ A ∈ M, ReadsTable Y V F L A (Accepted X r holds) := by
  let A := relation Y Y (fun u v => ∃ x ∈ V, ∃ y ∈ V, pair x u ∈ L ∧ pair y v ∈ L ∧
    ∃ a ∈ V, pair (pair x y) a ∈ F ∧ ∃ d ∈ X, pair a d ∈ r ∧ d ∈ D)
  have a := ((((two xm rm).cons dm).cons fm).cons lm).cons vm
  have t := (a.cons ym).cons ym
  have am : A ∈ M := relation_mem U ym ym a (by space_def U t)
  refine ⟨_,am,l.1,?_⟩
  intro x i y j u v k o
  constructor
  · intro b
    obtain ⟨_,_,_,_,_,_,s,q,_,p,d,_,z,m,n⟩ := rel_mem.mp b
    obtain rfl := l.2 _ _ _ s k
    obtain rfl := l.2 _ _ _ q o
    exact ⟨_,p,d,_,z,m,(h _).mp n⟩
  rintro ⟨a,b,c,d,j',f,g⟩
  exact rel_mem.mpr ⟨(pair_mem_prod.mp (l.1.1 k)).2,(pair_mem_prod.mp (l.1.1 o)).2,
    x,i,y,j,k,o,a,b,c,d,j',f,(h _).mpr g⟩

variable {a b c t O H : ZFSet.{u}} {P : Plain M a b c}
    (B : Ground M l) (v : Levels M l a b c t) (C : Comparison P O H)
    {G : Set C.full.Conditions}

include B v in
theorem cohen_test (g : Generic C.full G) (s : Roster M b P.add.carrier r)
    (fm : F ∈ extension C.full G) :
    let N := extension C.full G
    ∃ Y, Pow N omega Y ∧ ∃ L ∈ N, ∃ A ∈ N,
      ReadsTable Y b F L A (Accepted P.add.carrier r (fun d => ∃ q ∈ C.ending.right G, q.val = d)) := by
  obtain ⟨Y,y,L,lm,l,_⟩ := C.bank g
  obtain ⟨D,m,e⟩ := right_filter B C.ending g
  have inc := stock_in_extension C.full g B.axioms.basic
  exact ⟨Y,y,L,lm,explicit_test (generic_space B.axioms g) (inc v.second.1) y.1 lm l
    (inc P.add.carrier_mem) m (inc s.mem) fm e⟩

end IU1634.Internal
