import NamedSquareSyntax1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {Y D A N : ZFSet.{u}}

/-- A first-order description of closedness with the original ground
cylinders. Every finite prescription for this topology lies in the ground. -/
def PatchClosed (Y C w d z o A : ZFSet.{u}) :=
  ∀ x ∈ Y, ∀ y ∈ Y, pair x y ∉ A →
    ∃ c ∈ C, Hit w d z o c x y ∧ ∀ u ∈ Y, ∀ v ∈ Y, Hit w d z o c u v → pair u v ∉ A

include B in
theorem patch_closed_iff :
    PatchClosed Y (cyls M) omega digits ∅ one A ↔ ClosedSquare Y A := by
  let _ : TopologicalSpace ↥Y := realTop Y
  constructor
  · intro h
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro p e
    obtain ⟨c,k,t,u⟩ := h _ p.1.property _ p.2.property e
    exact ⟨_,fun q v => u _ q.1.property _ q.2.property v,cylinder_open Y k,t⟩
  intro h x i y j e
  exact avoid_closed B h ⟨x,i⟩ ⟨y,j⟩ e

theorem InternalFSigma.external (h : InternalFSigma N Y D) (f : IsFunc (prod Y Y) Y D) :
    AllFSigma D Y := by
  let _ : TopologicalSpace ↥Y := realTop Y
  intro n i
  obtain ⟨_,_,s⟩ := h
  obtain ⟨S,_,a,c,r⟩ := s n i
  choose C e _ using fun j : ℕ => a.2 _ (number_mem j)
  refine ⟨fun j => {p : ↥Y × ↥Y | pair p.1.val p.2.val ∈ C j},fun j => c _ _ (e j),?_⟩
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨t,u,v⟩
    obtain ⟨m,k,A,_,b,l⟩ := (r _ p.1.property _ p.2.property _ u).mp v
    obtain ⟨j,rfl⟩ := numbered k
    exact ⟨j,show pair p.1.val p.2.val ∈ C j from func_single a b (e j) ▸ l⟩
  rintro ⟨j,d⟩
  obtain ⟨t,q,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨p.1.property,p.2.property⟩)
  exact ⟨t,q,(r _ p.1.property _ p.2.property _ q).mpr
    ⟨_,number_mem j,_,(pair_mem_prod.mp (a.1 (e j))).2,e j,d⟩⟩

def ClosedFormula (N Y C w d z o D : ZFSet.{u}) :=
  ∃ Z ∈ N, (∀ A ∈ Z, ∀ p ∈ A, ∃ x ∈ Y, ∃ y ∈ Y, p = pair x y) ∧
    ∀ n ∈ w, ∃ S ∈ N, IsFunc w Z S ∧
      (∀ m ∈ w, ∀ A ∈ Z, pair m A ∈ S → PatchClosed Y C w d z o A) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ t ∈ Y, pair (pair x y) t ∈ D →
        (n ∈ t ↔ ∃ m ∈ w, ∃ A ∈ Z, pair m A ∈ S ∧ pair x y ∈ A)

include B in
theorem closed_formula_iff (U : Space N) (ym : Y ∈ N) (f : IsFunc (prod Y Y) Y D) :
    ClosedFormula N Y (cyls M) omega digits ∅ one D ↔ InternalFSigma N Y D := by
  constructor
  · rintro ⟨Z,m,s,h⟩
    obtain ⟨T,t⟩ := U.power (U.prod ym ym)
    have inc : Z ⊆ T := fun A a => (t.2 _).mpr
      ⟨U.down m a,fun _ p => mem_prod.mpr (s A a _ p)⟩
    refine ⟨_,t,?_⟩
    intro n i
    obtain ⟨S,b,a,c,r⟩ := h n i
    refine ⟨S,b,⟨?_,a.2⟩,?_,?_⟩
    · intro p q
      obtain ⟨j,l,w,k,rfl⟩ := mem_prod.mp (a.1 q)
      exact pair_mem_prod.mpr ⟨l,inc k⟩
    · intro j e p
      obtain ⟨k,l⟩ := pair_mem_prod.mp (a.1 p)
      exact (patch_closed_iff B).mp (c j k e l p)
    intro x l y k v p
    rw [r x l y k v (pair_mem_prod.mp (f.1 p)).2 p]
    exact ⟨fun ⟨m,o,A,d,e,q⟩ => ⟨m,o,A,inc d,e,q⟩,
      fun ⟨m,o,A,_,e,q⟩ => ⟨m,o,A,(pair_mem_prod.mp (a.1 e)).2,e,q⟩⟩
  rintro ⟨Z,t,h⟩
  refine ⟨_,t.1,fun _ b _ l => mem_prod.mp (((t.2 _).mp b).2 l),?_⟩
  intro n i
  obtain ⟨S,m,a,c,r⟩ := h n i
  exact ⟨S,m,a,fun _ _ _ _ q => (patch_closed_iff B).mpr (c _ _ q),
    fun x l y k v _ => r x l y k v⟩

end IU1634.Internal
