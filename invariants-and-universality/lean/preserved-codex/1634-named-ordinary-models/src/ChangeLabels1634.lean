import SquareTargets1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y b a I F C E X : ZFSet.{u}}

def Transported (A B C X : ZFSet.{u}) :=
  relation A A (fun x y => ∃ i ∈ B, ∃ j ∈ B, pair x i ∈ C ∧ pair y j ∈ C ∧ pair i j ∈ X)

include U in
theorem transported_in (am : a ∈ M) (bm : b ∈ M) (cm : C ∈ M) (xm : X ∈ M) :
    Transported a b C X ∈ M := by
  have w := (two cm xm).cons bm
  have t := (w.cons am).cons am
  exact relation_mem U am am w (Test.someIn U (parameter t 2).up.up
    (Test.someIn U (parameter t 2).up.up.up
      ((Test.edge U Slot.new.up.up.up Slot.new.up (parameter t 3).up.up.up.up).and
        ((Test.edge U Slot.new.up.up Slot.new (parameter t 3).up.up.up.up).and
          (Test.edge U Slot.new.up Slot.new (parameter t 4).up.up.up.up)))))

theorem transported_eq (f : IsFunc a b C) {x y i j}
    (u : pair x i ∈ C) (w : pair y j ∈ C) :
    pair x y ∈ Transported a b C X ↔ pair i j ∈ X := by
  obtain ⟨xa,ib⟩ := pair_mem_prod.mp (f.1 u)
  obtain ⟨ya,jb⟩ := pair_mem_prod.mp (f.1 w)
  refine ⟨?_,fun e => rel_mem.mpr ⟨xa,ya,_,ib,_,jb,u,w,e⟩⟩
  intro z
  obtain ⟨_,_,_,_,_,_,u',w',a⟩ := rel_mem.mp z
  exact func_single f u' u ▸ func_single f w' w ▸ a

def Recode (I b Y C F : ZFSet.{u}) :=
  relation I b (fun i j => ∃ x ∈ Y, ∃ y ∈ Y, pair x i ∈ C ∧ pair x y ∈ F ∧ pair y j ∈ C)

include U in
theorem recode_in (im : I ∈ M) (bm : b ∈ M) (ym : Y ∈ M) (cm : C ∈ M) (fm : F ∈ M) :
    Recode I b Y C F ∈ M := by
  have w := (two cm fm).cons ym
  have t := (w.cons bm).cons im
  exact relation_mem U im bm w (Test.someIn U (parameter t 2).up.up
    (Test.someIn U (parameter t 2).up.up.up
      ((Test.edge U Slot.new.up Slot.new.up.up.up (parameter t 3).up.up.up.up).and
        ((Test.edge U Slot.new.up Slot.new (parameter t 4).up.up.up.up).and
          (Test.edge U Slot.new Slot.new.up.up (parameter t 3).up.up.up.up)))))

theorem recode_func (c : Injects Y b C) (onto : ∀ i ∈ b, ∃ x ∈ Y, pair x i ∈ C)
    (f : IsFunc Y Y F) (s : I ⊆ b) : IsFunc I b (Recode I b Y C F) := by
  refine ⟨?_,?_⟩
  · intro z u
    unfold Recode relation at u
    exact (mem_sep.mp u).1
  intro i a
  obtain ⟨x,j,xu⟩ := onto i (s a)
  obtain ⟨y,e,_⟩ := f.2 x j
  have m := (pair_mem_prod.mp (f.1 e)).2
  obtain ⟨k,t,_⟩ := c.1.2 _ m
  refine ⟨k,rel_mem.mpr ⟨a,(pair_mem_prod.mp (c.1.1 t)).2,x,j,y,m,xu,e,t⟩,?_⟩
  intro k' u
  obtain ⟨_,_,_,_,_,_,h,g,r⟩ := rel_mem.mp u
  obtain rfl := c.2 _ _ _ h xu
  obtain rfl := func_single f g e
  exact func_single c.1 r t

include U in
theorem inverse_code (ym : Y ∈ M) (bm : b ∈ M) (cm : C ∈ M) (f : Injects Y b C)
    (onto : ∀ i ∈ b, ∃ x ∈ Y, pair x i ∈ C) :
    ∃ D ∈ M, IsFunc b Y D ∧ ∀ x i, pair x i ∈ C → pair i x ∈ D := by
  have u := two cm cm
  have t := (u.cons ym).cons bm
  let D := relation b Y (fun i x => pair x i ∈ C)
  have dm : D ∈ M := relation_mem U bm ym u
    (Test.edge U Slot.new Slot.new.up (parameter t 2).up.up)
  have mem (x i) (m : pair x i ∈ C) : pair i x ∈ D :=
    rel_mem.mpr ⟨(pair_mem_prod.mp (f.1.1 m)).2,(pair_mem_prod.mp (f.1.1 m)).1,m⟩
  refine ⟨D,dm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,mem⟩
  intro i z
  obtain ⟨x,_,e⟩ := onto i z
  exact ⟨_,mem _ _ e,fun _ p => f.2 _ _ _ (rel_mem.mp p).2.2 e⟩

end IU1634.Internal
