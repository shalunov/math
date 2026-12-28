import NoBinary1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y F D E X : ZFSet.{u}}

/-- All square guests and both independent label functions are internal. -/
def UniversalSquare (M Y D : ZFSet.{u}) :=
  D ∈ M ∧ IsFunc (prod Y Y) Y D ∧
  ∀ H ∈ M, IsFunc (prod Y Y) Y H → ∃ f ∈ M, ∃ g ∈ M, IsFunc Y Y f ∧ IsFunc Y Y g ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ u v, pair x u ∈ f → pair y v ∈ g →
      ∀ z, pair (pair x y) z ∈ H ↔ pair (pair u v) z ∈ D

def RealSquare (M D : ZFSet.{u}) := ∃ Y, Pow M omega Y ∧ UniversalSquare M Y D

def BitTable (Y D : ZFSet.{u}) := ZFSet.sep (fun z => pair z one ∈ D) (prod Y Y)

include U in
theorem bit_table_in (ym : Y ∈ M) (dm : D ∈ M) (o : one.{u} ∈ M) :
    BitTable Y D ∈ M :=
  coded U (U.prod ym ym) (two o dm)
    (Test.edge U input (parameter (two o dm) 0) (parameter (two o dm) 1))

include U in
theorem indicator (ym : Y ∈ M) (y : ∅ ∈ Y) (o : one ∈ Y) (xm : X ∈ M) :
    ∃ H ∈ M, IsFunc (prod Y Y) Y H ∧
      ∀ z ∈ prod Y Y, (pair z one ∈ H ↔ z ∈ X) := by
  let H := relation (prod Y Y) Y (fun z w => (z ∈ X ∧ w = one) ∨ (z ∉ X ∧ w = ∅))
  have p := U.prod ym ym
  have w := (two (U.down ym o) (U.down ym y)).cons xm
  have t := (w.cons ym).cons p
  have hm : H ∈ M := relation_mem U p ym w
    (((Test.mem Slot.new.up (parameter t 2).up.up).and
      (Test.eq Slot.new (parameter t 3).up.up)).or
     ((Test.mem Slot.new.up (parameter t 2).up.up).not.and
      (Test.eq Slot.new (parameter t 4).up.up)))
  refine ⟨H,hm,⟨fun _ g => (mem_sep.mp g).1,?_⟩,?_⟩
  · intro z u
    by_cases a : z ∈ X
    · exact ⟨_,rel_mem.mpr ⟨u,o,.inl ⟨a,rfl⟩⟩,
        fun _ t => ((rel_mem.mp t).2.2.resolve_right (fun w => w.1 a)).2⟩
    exact ⟨_,rel_mem.mpr ⟨u,y,.inr ⟨a,rfl⟩⟩,
      fun _ t => ((rel_mem.mp t).2.2.resolve_left (fun w => a w.1)).2⟩
  exact fun _ u => ⟨fun t => ((rel_mem.mp t).2.2.resolve_right
    (fun w => zero_ne_one w.2.symm)).1,fun a => rel_mem.mpr ⟨u,o,.inl ⟨a,rfl⟩⟩⟩

include U in
theorem UniversalSquare.binary (h : UniversalSquare M Y D)
    (ym : Y ∈ M) (y : ∅ ∈ Y) (o : one ∈ Y) (xm : X ∈ M) :
    BinaryRep M Y Y (BitTable Y D) X := by
  obtain ⟨H,m,a,k⟩ := indicator U ym y o xm
  obtain ⟨f,t,g,w,l,r,z⟩ := h.2.2 H m a
  refine ⟨f,t,g,w,l,r,?_⟩
  intro x i y j u v s t
  have q := pair_mem_prod.mpr ⟨(pair_mem_prod.mp (l.1 s)).2,(pair_mem_prod.mp (r.1 t)).2⟩
  rw [BitTable,mem_sep,and_iff_right q,← z x i y j u v s t one,k _ (pair_mem_prod.mpr ⟨i,j⟩)]

end IU1634.Internal
