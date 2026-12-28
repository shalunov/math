import WitnessCollection1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G)
  {x y z : ZFSet.{u}}

def nameDouble (C x y : ZFSet.{u}) := prod {x,y} C
def namePair (C x y : ZFSet.{u}) := nameDouble C (nameDouble C x x) (nameDouble C x y)

theorem double_hered (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (nameDouble P.carrier x y) := by
  apply value_family_name
  intro t h
  rcases mem_pair.mp h with rfl|rfl
  · exact hx
  · exact hy

theorem pair_hered (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (namePair P.carrier x y) :=
  double_hered (double_hered hx hx) (double_hered hx hy)

include g in
theorem val_double (x y : ZFSet.{u}) :
    val P G (nameDouble P.carrier x y) = {val P G x, val P G y} := by
  apply ZFSet.ext
  intro t
  rw [nameDouble,value_family g,mem_pair]
  constructor
  · rintro ⟨z,m,rfl⟩
    exact (mem_pair.mp m).imp (congrArg (val P G)) (congrArg (val P G))
  rintro (rfl|rfl)
  · exact ⟨_,mem_pair.mpr (.inl rfl),rfl⟩
  · exact ⟨_,mem_pair.mpr (.inr rfl),rfl⟩

include g in
theorem val_pair (x y : ZFSet.{u}) :
    val P G (namePair P.carrier x y) = pair (val P G x) (val P G y) := by
  rw [namePair,val_double g,val_double g,val_double g,pair_eq_singleton,pair]

def IsDouble (M C x y z : ZFSet.{u}) :=
  ∀ e ∈ M, e ∈ z ↔ ∃ p ∈ M, p ∈ C ∧ (e = pair x p ∨ e = pair y p)

def IsNamedPair (M C x y z : ZFSet.{u}) :=
  ∃ a ∈ M, ∃ b ∈ M, IsDouble M C x x a ∧ IsDouble M C x y b ∧ IsDouble M C a b z

variable {C : ZFSet.{u}}

include B in
theorem double_in (m : C ∈ M) (h : x ∈ M) (k : y ∈ M) : nameDouble C x y ∈ M :=
  B.space.prod (B.space.double h k) m

include B in
theorem pair_name_in (m : C ∈ M) (h : x ∈ M) (k : y ∈ M) : namePair C x y ∈ M :=
  double_in B m (double_in B m h h) (double_in B m h k)

include B in
theorem double_correct (m : C ∈ M) (h : x ∈ M) (k : y ∈ M) (r : z ∈ M) :
    IsDouble M C x y z ↔ z = nameDouble C x y := by
  have e (t) : t ∈ nameDouble C x y ↔ ∃ p ∈ M, p ∈ C ∧ (t = pair x p ∨ t = pair y p) := by
    constructor
    · intro j
      obtain ⟨q,u,p,v,rfl⟩ := mem_prod.mp j
      exact ⟨p,B.transitive m v,v,(mem_pair.mp u).imp
        (congrArg (fun q => pair q p)) (congrArg (fun q => pair q p))⟩
    rintro ⟨p,_,a,rfl|rfl⟩
    · exact pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),a⟩
    · exact pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),a⟩
  constructor
  · intro q
    exact ZFSet.ext fun t => ⟨fun a => (e t).mpr ((q t (B.transitive r a)).mp a),
      fun a => (q t (B.transitive (double_in B m h k) a)).mpr ((e t).mp a)⟩
  rintro rfl t _
  exact e t

include B in
theorem pair_name_correct (m : C ∈ M) (h : x ∈ M) (k : y ∈ M) (r : z ∈ M) :
    IsNamedPair M C x y z ↔ z = namePair C x y := by
  constructor
  · rintro ⟨a,u,b,v,i,j,s⟩
    obtain rfl := (double_correct B m h h u).mp i
    obtain rfl := (double_correct B m h k v).mp j
    exact (double_correct B m u v r).mp s
  rintro rfl
  have u := double_in B m h h
  have v := double_in B m h k
  exact ⟨_,u,_,v,(double_correct B m h h u).mpr rfl,(double_correct B m h k v).mpr rfl,
    (double_correct B m u v r).mpr rfl⟩

end IU1634.Internal
