import LockOrder1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- Stage zero consists of the small induced reflexive symmetric graphs.
The signed atoms image(x,y) and outside(y) have different tags. -/
variable {A : Type (u+1)} {e : Env M A} (U : Space M)
    {v k d r p q x y t : A → ZFSet.{u}}

def Graph (M V K D R : ZFSet.{u}) :=
  D ⊆ V ∧ Small M K D ∧ R ⊆ prod D D ∧
    ∀ i ∈ D, pair i i ∈ R ∧ ∀ j ∈ D, pair i j ∈ R → pair j i ∈ R

def GraphCode (M V K z : ZFSet.{u}) :=
  ∃ d ∈ M, ∃ r ∈ M, z = pair d r ∧ Graph M V K d r

def graphTest (hv : Slot e v) (hk : Slot e k) (hd : Slot e d) (hr : Slot e r) :
    Test e (fun w => Graph M (v w) (k w) (d w) (r w)) :=
  (subtest U hd hv).and ((smallTest U hk hd).and
    (((Test.every U hr (Test.prod U hd.up hd.up Slot.new)).iff_of
      (g := fun w => r w ⊆ prod (d w) (d w)) (fun _ _ => Iff.rfl)).and
      (Test.every U hd ((Test.edge U Slot.new Slot.new hr.up).and
        (Test.every U hd.up ((Test.edge U Slot.new.up Slot.new hr.up.up).imp
          (Test.edge U Slot.new Slot.new.up hr.up.up)))))))

def graphCodeTest (hv : Slot e v) (hk : Slot e k) (hp : Slot e p) :
    Test e (fun w => GraphCode M (v w) (k w) (p w)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hp.up.up).and
    (graphTest U hv.up.up hk.up.up Slot.new.up Slot.new)))

def Induces (D R B S : ZFSet.{u}) :=
  B ⊆ D ∧ ∀ i ∈ B, ∀ j ∈ B, pair i j ∈ R ↔ pair i j ∈ S

def GraphLe (M : ZFSet.{u}) := OnPairs M Induces
def DataLe (M : ZFSet.{u}) := OnPairs M (fun g r g' s => GraphLe M g g' ∧ s ⊆ r)
def FullLe (M O : ZFSet.{u}) := OnPairs M (fun p d q e => pair p q ∈ O ∧ DataLe M d e)

def inducesTest (hd : Slot e d) (hr : Slot e r) (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => Induces (d w) (r w) (p w) (q w)) :=
  (subtest U hp hd).and (Test.every U hp (Test.every U hp.up
    ((Test.edge U Slot.new.up Slot.new hr.up.up).iff (Test.edge U Slot.new.up Slot.new hq.up.up))))

def graphLeTest (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => GraphLe M (p w) (q w)) :=
  onPairsTest U (F := fun _ => Induces) hp hq
    (inducesTest U Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new)

def dataLeTest (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => DataLe M (p w) (q w)) :=
  onPairsTest U (F := fun _ g r g' s => GraphLe M g g' ∧ s ⊆ r) hp hq
    ((graphLeTest U Slot.new.up.up.up Slot.new.up).and (subtest U Slot.new Slot.new.up.up))

def fullLeTest (hr : Slot e r) (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => FullLe M (r w) (p w) (q w)) :=
  onPairsTest U (F := fun w p d q e => pair p q ∈ r w ∧ DataLe M d e) hp hq
    ((Test.edge U Slot.new.up.up.up Slot.new.up hr.up.up.up.up).and
      (dataLeTest U Slot.new.up.up Slot.new))

def atoms (V : ZFSet.{u}) := prod {∅} (prod V V) ∪ prod {one} V

variable {V K T : ZFSet.{u}}

include U in
theorem graphs (hv : V ∈ M) (hk : K ∈ M) :
    ∃ C ∈ M, ∀ z, z ∈ C ↔ GraphCode M V K z := by
  obtain ⟨D,hD,hd⟩ := U.power hv
  obtain ⟨R,hR,hr⟩ := U.power (U.prod hv hv)
  have s := two hv hk
  obtain ⟨C,hC,h⟩ := select U (U.prod hD hR) s
    (graphCodeTest U (parameter s 0) (parameter s 1) input)
  refine ⟨C,hC,fun z => (h z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨d,hm,r,hn,rfl,hsub,_,hr',_⟩
  refine pair_mem_prod.mpr ⟨(hd _).mpr ⟨hm,hsub⟩,(hr _).mpr ⟨hn,?_⟩⟩
  intro x hx
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_prod.mp (hr' hx)
  exact pair_mem_prod.mpr ⟨hsub hu,hsub ht⟩

include U in
theorem atoms_in (hv : V ∈ M) (hz : (∅ : ZFSet.{u}) ∈ M) : atoms V ∈ M :=
  U.union (U.prod (singleton_in U hz) (U.prod hv hv))
    (U.prod (singleton_in U (singleton_in U hz)) hv)

theorem graph_trans {g r s : ZFSet.{u}} (h : GraphLe M g r) (k : GraphLe M r s) :
    GraphLe M g s :=
  compose_pairs (fun _ _ _ _ _ _ a b =>
    ⟨fun _ z => a.1 (b.1 z),fun x hx y hy =>
      (a.2 x (b.1 hx) y (b.1 hy)).trans (b.2 x hx y hy)⟩) h k

theorem data_trans {g r s : ZFSet.{u}} (h : DataLe M g r) (k : DataLe M r s) :
    DataLe M g s :=
  compose_pairs (fun _ _ _ _ _ _ a b =>
    ⟨graph_trans a.1 b.1,fun _ z => a.2 (b.2 z)⟩) h k

end IU1634.Internal
