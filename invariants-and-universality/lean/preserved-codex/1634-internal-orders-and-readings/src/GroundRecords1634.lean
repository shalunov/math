import SameHost1634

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

/- Finite positive and negative instructions of the decoded pair
order. The two input coordinates are 0 and 1 in the ground. -/
variable (U : Space M) {X V : ZFSet.{u}}

def fin (M X : ZFSet.{u}) :=
  ZFSet.sep (fun d => d ∈ M ∧ Small M omega d) (powerset X)

theorem fin_mem {d} : d ∈ fin M X ↔ d ⊆ X ∧ d ∈ M ∧ Small M omega d := by
  rw [fin,mem_sep,mem_powerset]

include U in
theorem fin_in (hw : omega ∈ M) (hx : X ∈ M) : fin M X ∈ M := by
  obtain ⟨D,hD,h⟩ := U.power hx
  have v := two hw hx
  obtain ⟨F,hF,k⟩ := select U hD v (smallTest U (parameter v 0) input)
  have e : F = fin M X := by
    apply ZFSet.ext
    intro d
    rw [k,h,fin_mem]
    exact ⟨fun a => ⟨a.1.2,a.1.1,a.2⟩,fun a => ⟨⟨a.2.1,a.1⟩,a.2.2⟩⟩
  exact e ▸ hF

def cyls (M : ZFSet.{u}) := fin M (prod digits (prod omega digits))
def bitSets (M V : ZFSet.{u}) := fin M (prod (prod V omega) digits)
def opens (M : ZFSet.{u}) := fin M (prod omega (prod omega (cyls M)))
def negs (M V : ZFSet.{u}) := fin M (prod omega (prod omega (prod V V)))
def records (M V : ZFSet.{u}) := prod (bitSets M V) (prod (opens M) (negs M V))

include U in
theorem records_in (hw : omega ∈ M) (hv : V ∈ M) (hz : digits.{u} ∈ M) : records M V ∈ M :=
  U.prod (fin_in U hw (U.prod (U.prod hv hw) hz))
    (U.prod (fin_in U hw (U.prod hw (U.prod hw (fin_in U hw (U.prod hz (U.prod hw hz))))))
      (fin_in U hw (U.prod hw (U.prod hw (U.prod hv hv)))))

def ExtraLe (M : ZFSet.{u}) := OnPairs M (fun r s t u => t ⊆ r ∧ u ⊆ s)
def RecordLe (M : ZFSet.{u}) := OnPairs M (fun b i c j => c ⊆ b ∧ ExtraLe M i j)

variable {A : Type (u+1)} {e : Env M A} {p q : A → ZFSet.{u}}

def extraTest (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => ExtraLe M (p w) (q w)) :=
  onPairsTest U (F := fun _ r s t u => t ⊆ r ∧ u ⊆ s) hp hq
    ((subtest U Slot.new.up Slot.new.up.up.up).and (subtest U Slot.new Slot.new.up.up))

def recordTest (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => RecordLe M (p w) (q w)) :=
  onPairsTest U (F := fun _ b i c j => c ⊆ b ∧ ExtraLe M i j) hp hq
    ((subtest U Slot.new.up Slot.new.up.up.up).and (extraTest U Slot.new.up.up Slot.new))

variable {d r s : ZFSet.{u}}
theorem record_trans (h : RecordLe M d r) (k : RecordLe M r s) : RecordLe M d s :=
  compose_pairs (fun _ _ _ _ _ _ i j =>
    ⟨fun _ l => i.1 (j.1 l),compose_pairs (fun _ _ _ _ _ _ m n =>
      ⟨fun _ l => m.1 (n.1 l),fun _ l => m.2 (n.2 l)⟩) i.2 j.2⟩) h k

include U in
theorem record_self (hd : d ∈ records M V) : RecordLe M d d := by
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_prod.mp hd
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp hz
  have x := (fin_mem.mp hb).2.1
  have y := (fin_mem.mp hi).2.1
  have t := (fin_mem.mp hj).2.1
  have a := U.pairing y t
  exact ⟨_,x,_,a,_,x,_,a,rfl,rfl,fun _ h => h,
    _,y,_,t,_,y,_,t,rfl,rfl,fun _ h => h,fun _ h => h⟩


end IU1634.Internal
