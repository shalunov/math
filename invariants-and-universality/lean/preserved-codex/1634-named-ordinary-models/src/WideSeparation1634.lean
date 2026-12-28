import RegularStages1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b X Y L N F D : ZFSet.{u}}

/- For a higher successor the two support bounds can differ.
A row stores at most a assignments. Its list of forbidden assignments
may have all b possible alternatives at each occupied coordinate. -/
structure Wide (M a b X Y L N : ZFSet.{u}) : Prop where
  cells : Ranked M X
  family : Ranked M Y
  ban : L ∈ M
  assignments : N ∈ M
  large : BoundedRows M b Y X L
  small : BoundedRows M a Y X N
  safe : ∀ y ∈ Y, ∀ x ∈ X, pair y x ∈ L → pair y x ∈ N → False
  diff : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ∃ x ∈ X, pair y x ∈ N ∧ pair z x ∈ L

def Frontier (M a Y F D : ZFSet.{u}) := ZFSet.sep (fun y =>
  ∃ S ∈ M, pair S y ∈ F ∧ Width M S a ∧ ∀ x ∈ M, x ∈ S → x ∈ D) Y

variable (v : StepBound M a b) (h : Wide M a b X Y L N)
include B h
theorem Wide.select : ∃ F, Avoider M X Y L F := by
  obtain ⟨V,p⟩ := B.space.power h.cells.1
  have y := h.family.1
  have lm := h.ban
  let I := ZFSet.sep (fun S => ∃ z ∈ M, z ∈ Y ∧ Avoids M L S z) V
  have m : I ∈ M := B.sep p.1 (by unfold Avoids; internal_def)
  have t : relation I Y (Avoids M L) ∈ M := B.rel m y (by unfold Avoids; internal_def)
  obtain ⟨F,fm,f,d⟩ := Ranked.pick B h.family m t (by
    intro S w
    obtain ⟨_,z,_,u,e⟩ := mem_sep.mp w
    exact ⟨z,u,rel_mem.mpr ⟨w,u,e⟩⟩)
  refine ⟨F,fm,fun _ _ _ => func_single f,fun _ _ t => (rel_mem.mp (d t)).2,?_⟩
  intro S sm s z u e
  obtain ⟨w,q,_⟩ := f.2 _ (mem_sep.mpr ⟨(p.2 S).mpr ⟨sm,s⟩,_,B.transitive y u,u,e⟩)
  exact ⟨w,q⟩

include v
theorem Wide.frontier (f : Avoider M X Y L F) (dm : D ∈ M) (k : Below M D b) :
    AtMost M b (Frontier M a Y F D) := by
  have fm := f.mem
  have am := v.base.mem
  have m : Frontier M a Y F D ∈ M := B.sep h.family.1 (by unfold Width Coding; internal_def)
  obtain ⟨W,wm,i,t⟩ := v.small_sets B dm k am (B.idBound am)
  refine ⟨m,B.image_bound (v.square B) wm m fm i f.single ?_⟩
  intro y u
  obtain ⟨_,S,sm,e,w,l⟩ := mem_sep.mp u
  exact ⟨S,t S sm (fun _ z => l _ (B.transitive sm z) z)
    (B.decode_width sm am v.base.inf.1.1 w),e⟩

theorem Wide.closure (f : Avoider M X Y L F) :
    ∃ Z ∈ M, Below M (PastRows M X Z b) b ∧
      ∀ i ∈ b, ∀ x ∈ X, ∀ y ∈ Frontier M a Y F (PastRows M X Z i), pair y x ∈ L → pair i x ∈ Z := by
  have fm := f.mem
  have lm := h.ban
  have ym := h.family.1
  have am := v.base.mem
  obtain ⟨V,p⟩ := B.space.power h.cells.1
  let d := fun D x : ZFSet.{u} => ∃ y ∈ M, y ∈ Y ∧
    (∃ S ∈ M, pair S y ∈ F ∧ Width M S a ∧ ∀ t ∈ M, t ∈ S → t ∈ D) ∧ pair y x ∈ L
  have r : relation V X d ∈ M := B.rel p.1 h.cells.1 (by unfold d Width Coding; internal_def)
  have o := v.next.2.1.1
  obtain ⟨Z,zm,g⟩ := B.cumulative v.mem o h.cells.1 r
  have k := v.square B
  let C := fun i : ZFSet.{u} => ∃ D ∈ M, D ⊆ X ∧ Below M D b ∧ ∀ x ∈ X, pair i x ∈ Z → x ∈ D
  refine ⟨Z,zm,k.past_rows B h.cells zm v.mem (fun _ u => u) (byOrdinal (C := C) o ?_),?_⟩
  · intro i u ih
    have im := B.transitive v.mem u
    have past := B.past h.cells.1 zm im
    have bound := k.past_rows B h.cells zm im (fun _ t => o.1 _ u _ t) ih
    obtain ⟨j,s⟩ := h.frontier B v f past bound
    let A := Frontier M a Y F (PastRows M X Z i)
    let D := ZFSet.sep (fun x => ∃ y ∈ M, y ∈ A ∧ pair y x ∈ L) X
    have dm : D ∈ M := B.sep h.cells.1 (by internal_def)
    have sub : D ⊆ X := fun _ z => (mem_sep.mp z).1
    refine ⟨D,dm,sub,k.union B h.cells.1 j lm
      (Ranked.mul B h.cells (k.rank k.mem (B.idBound k.mem))) s
      (fun y t => h.large _ (mem_sep.mp t).1) dm sub ?_,?_⟩
    · intro x t
      obtain ⟨_,_,_,i,l⟩ := mem_sep.mp t
      exact ⟨_,i,l⟩
    intro x t e
    obtain ⟨_,_,y,m,v,w,l⟩ := rel_mem.mp ((g i u x t).mp e)
    exact mem_sep.mpr ⟨t,y,m,mem_sep.mpr ⟨v,w⟩,l⟩
  intro i u x t y j l
  have m := B.past h.cells.1 zm (B.transitive v.mem u)
  obtain ⟨r,s⟩ := mem_sep.mp j
  exact (g i u x t).mpr (rel_mem.mpr ⟨(p.2 _).mpr ⟨m,fun _ h => (mem_sep.mp h).1⟩,t,
    y,B.transitive ym r,r,s,l⟩)


theorem Wide.bound (inf : omega ∈ b) : Below M Y b := by
  obtain ⟨F,f⟩ := h.select B
  obtain ⟨Z,zm,z,e⟩ := h.closure B v f
  have pm := B.past h.cells.1 zm v.mem
  have t := h.frontier B v f pm z
  refine B.compose h.family.1 v.mem (B.below_sub h.family.1 t.1 ?_) t.2
  intro y u
  have nm := h.assignments
  have ym := B.transitive h.family.1 u
  let S := ZFSet.sep (fun x => pair y x ∈ N) (PastRows M X Z b)
  have sm : S ∈ M := B.sep pm (by internal_def)
  have s : S ⊆ PastRows M X Z b := fun _ j => (mem_sep.mp j).1
  have sx : S ⊆ X := fun _ j => (mem_sep.mp (s j)).1
  obtain ⟨A,m,_,i,k⟩ := h.small y u
  have r := B.compose sm v.base.mem (B.below_sub sm m
    (fun x j => k x (sx j) (mem_sep.mp j).2)) i
  obtain ⟨j,l,c⟩ := v.bounded_past B inf zm sm r s
  obtain ⟨q,t⟩ := f.full S sm sx y u
    (fun x _ j a => h.safe y u x (sx j) a (mem_sep.mp j).2)
  obtain ⟨D,dm,b⟩ := r
  have width : Width M S a := ⟨D,dm,B.coding v.base.mem b⟩
  obtain ⟨p,d⟩ := f.good _ _ t
  have eq : y = q := by
    by_contra n
    obtain ⟨x,g,r,m⟩ := h.diff y u q p n
    have w := e j l x g q (mem_sep.mpr ⟨p,S,sm,t,width,fun _ _ h => c h⟩) m
    exact d x (B.transitive h.cells.1 g)
      (mem_sep.mpr ⟨mem_sep.mpr ⟨g,j,B.transitive v.mem l,l,w⟩,r⟩) m
  subst q
  exact mem_sep.mpr ⟨u,S,sm,t,width,fun _ _ h => s h⟩

end IU1634.Internal
