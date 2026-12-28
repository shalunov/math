import GroundReals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {X Y K T F : ZFSet.{u}} (U : Space M)

include U in
theorem least_index (hx : X ∈ M) (hy : Y ∈ M) (hk : K ∈ M) (ord : OrdinalSet K)
    (k : Below M Y K) (ht : T ∈ M)
    (a : ∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ T)
    (b : ∀ x x' y, pair x y ∈ T → pair x' y ∈ T → x = x') :
    Below M X K := by
  obtain ⟨F,hF,f⟩ := k
  let d := fun x i => ∃ y ∈ Y, pair x y ∈ T ∧ pair y i ∈ F
  let L := relation X K d
  have w := (two ht hF).cons hy
  have v := (w.cons hk).cons hx
  have lm : L ∈ M := relation_mem U hx hk w (Test.someIn U (parameter v 2).up.up
    ((Test.edge U Slot.new.up.up Slot.new (parameter v 3).up.up.up).and
     (Test.edge U Slot.new Slot.new.up (parameter v 4).up.up.up)))
  let B := relation X K (fun x i => pair x i ∈ L ∧ ¬ ∃ j ∈ i, pair x j ∈ L)
  have r := two lm lm
  have u := (r.cons hk).cons hx
  have bm : B ∈ M := relation_mem U hx hk r
    ((Test.edge U Slot.new.up Slot.new (parameter u 2).up.up).and
      (Test.someIn U Slot.new (Test.edge U Slot.new.up.up Slot.new (parameter u 2).up.up.up)).not)
  refine ⟨B,bm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x e
    obtain ⟨y,hy,t⟩ := a x e
    obtain ⟨i,s,_⟩ := f.1.2 _ hy
    have ix := (pair_mem_prod.mp (f.1.1 s)).2
    obtain ⟨j,⟨jc,jx,z⟩,un⟩ := ord.least (d := fun j => pair x j ∈ L)
      ⟨i,ix,rel_mem.mpr ⟨e,ix,y,hy,t,s⟩⟩
    refine ⟨j,rel_mem.mpr ⟨e,jc,jx,fun ⟨w,h,k⟩ => z w h k⟩,fun w m => ?_⟩
    obtain ⟨_,wc,wx,n⟩ := rel_mem.mp m
    exact un w ⟨wc,wx,fun i h k => n ⟨i,h,k⟩⟩
  intro x x' i z z'
  obtain ⟨_,_,y,_,s,t⟩ := rel_mem.mp (rel_mem.mp z).2.2.1
  obtain ⟨_,_,y',_,s',t'⟩ := rel_mem.mp (rel_mem.mp z').2.2.1
  exact b x x' y s (f.2 _ _ _ t' t ▸ s')

def SetRead (H x S : ZFSet.{u}) := ∀ n ∈ omega, n ∈ x ↔ ∃ q ∈ H, pair n q ∈ S

include U in
theorem index_subsets (hx : Pow M omega X) (hy : Y ∈ M) (hk : K ∈ M)
    (hw : omega ∈ M) (ord : OrdinalSet K) (k : Below M Y K) (ht : T ∈ M)
    (all : ∀ x ∈ X, ∃ y ∈ Y, SetRead T x y) : Below M X K := by
  have w := two ht hw
  have v := (w.cons hy).cons hx.1
  have lm : relation X Y (SetRead T) ∈ M := relation_mem U hx.1 hy w
    (Test.every U (parameter v 3).up.up ((Test.mem Slot.new Slot.new.up.up).iff
      (Test.someIn U (parameter v 2).up.up.up (Test.edge U Slot.new.up Slot.new Slot.new.up.up))))
  refine least_index U hx.1 hy hk ord k lm ?_ ?_
  · intro x a
    obtain ⟨y,b,h⟩ := all _ a
    exact ⟨_,b,rel_mem.mpr ⟨a,b,h⟩⟩
  intro x x' y u v
  obtain ⟨a,_,e⟩ := rel_mem.mp u
  obtain ⟨a',_,e'⟩ := rel_mem.mp v
  have same (n) (l : n ∈ omega) := (e n l).trans (e' n l).symm
  exact ZFSet.ext fun n => ⟨fun m => (same n (((hx.2 _).mp a).2 m)).mp m,
    fun m => (same n (((hx.2 _).mp a').2 m)).mpr m⟩

end IU1634.Internal
