import EarlySigns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i x y z w q d e r p f g s J X A D : ZFSet.{u}}
    {P : Plain M a b c}

def InRow (M T i x y w p : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ t ∈ M, u = pair x y ∧ t = pair i u ∧ pair (pair t w) p ∈ T

include B in
theorem row_iff {v : Bool} (bm : b ∈ M) (cm : c ∈ M) (ic : i ∈ c) (l : x ∈ b)
    (j : y ∈ b) (h : w ∈ b) (k : p ∈ X) :
    InRow M (EarlyRow P J X v) i x y w p ↔ EarlySign P J i x y w p v := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,o⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,eq,t⟩ := rel_mem.mp o
    obtain ⟨a,rfl⟩ := pair_inj.mp eq
    obtain ⟨rfl,e⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t
  intro t
  have m := B.transitive bm l
  have n := B.transitive bm j
  have z := B.transitive cm ic
  have u := B.space.pairing m n
  have g := B.space.pairing z u
  exact ⟨_,u,_,g,rfl,rfl,rel_mem.mpr ⟨pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨ic,pair_mem_prod.mpr ⟨l,j⟩⟩,h⟩,k,_,z,_,m,_,n,_,B.transitive bm h,
    _,u,_,g,rfl,rfl,rfl,t⟩⟩

def Img (M A x z : ZFSet.{u}) := ∃ t ∈ M, t = pair x z ∧ A = pair ∅ t

def Couple (M b U V i A D p : ZFSet.{u}) :=
  ∀ x ∈ b, ∀ z ∈ b, Img M A x z → ¬D = pair one z ∧
    ∀ y ∈ b, ∀ w ∈ b, Img M D y w → x ∈ y →
      GHas M .vertices p z ∧ GHas M .vertices p w ∧
      ∀ t ∈ M, t = pair z w →
        (GHas M .edges p t → InRow M U i x y w p) ∧
        (¬GHas M .edges p t → InRow M V i x y w p)

def signedTests (M c b U V X : ZFSet.{u}) :=
  relation (prod (prod c (atoms b)) (atoms b)) X (fun k p =>
    ∃ i ∈ c, ∃ A ∈ atoms b, ∃ D ∈ atoms b, ∃ z ∈ M,
      z = pair i A ∧ k = pair z D ∧ Couple M b U V i A D p)

set_option maxHeartbeats 4800000 in
include B in
theorem signed_tests_in {U V} (hm : atoms b ∈ M) (bm : b ∈ M) (cm : c ∈ M)
    (um : U ∈ M) (vm : V ∈ M) (xm : X ∈ M) :
    signedTests M c b U V X ∈ M := by
  have u := B.space
  have L := u.prod (u.prod cm hm) hm
  have a := (((((two um vm).cons hm).cons cm).cons bm).cons
    (B.transitive B.bits zero_digit)).cons (B.transitive B.bits one_digit)
  have w := (a.cons xm).cons L
  apply relation_mem u L xm a
  simp only [Couple,Img,GHas,FieldG.read,InRow,PartsG]
  space_def u w
  all_goals first | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up.up.up | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up

end IU1634.Internal
