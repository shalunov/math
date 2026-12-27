import InternalM31634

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
/- Each tier is a pair of a domain and an incidence relation. A
domain point with empty fibre is distinguished from an inactive row. -/
variable {A : Type (u+1)} {e : Env M A} {v k d x y r q p a t : A → ZFSet.{u}}
    (U : Space M)

def Fibres (M V k D R : ZFSet.{u}) :=
  ∀ i ∈ D, ∃ z ∈ M, z ⊆ V ∧ Small M k z ∧
    ∀ j ∈ V, j ∈ z ↔ pair i j ∈ R

def Tier (M T V k D R : ZFSet.{u}) :=
  D ⊆ T ∧ Small M k D ∧ R ⊆ prod D V ∧ Fibres M V k D R

def Row (M T V k p : ZFSet.{u}) := ∃ d ∈ M, ∃ r ∈ M, p = pair d r ∧ Tier M T V k d r

def fibresTest (hv : Slot e v) (hk : Slot e k) (hd : Slot e d) (hr : Slot e r) :
    Test e (fun w => Fibres M (v w) (k w) (d w) (r w)) :=
  Test.every U hd (Test.ex ((subtest U Slot.new hv.up.up).and
    ((smallTest U hk.up.up Slot.new).and (Test.every U hv.up.up
      ((Test.mem Slot.new Slot.new.up).iff (Test.edge U Slot.new.up.up Slot.new hr.up.up.up))))))

def tierTest (ht : Slot e t) (hv : Slot e v) (hk : Slot e k)
    (hd : Slot e d) (hr : Slot e r) :
    Test e (fun w => Tier M (t w) (v w) (k w) (d w) (r w)) :=
  (subtest U hd ht).and ((smallTest U hk hd).and
    (((Test.every U hr (Test.prod U hd.up hv.up Slot.new)).iff_of
      (g := fun w => r w ⊆ prod (d w) (v w)) (fun _ _ => Iff.rfl)).and
        (fibresTest U hv hk hd hr)))

def rowTestIn (ht : Slot e t) (hv : Slot e v) (hk : Slot e k) (hp : Slot e p) :
    Test e (fun w => Row M (t w) (v w) (k w) (p w)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hp.up.up).and
    (tierTest U ht.up.up hv.up.up hk.up.up Slot.new.up Slot.new)))

variable {T V K p' : ZFSet.{u}}
include U in
theorem rows (ht : T ∈ M) (hv : V ∈ M) (hk : K ∈ M) :
    ∃ C ∈ M, ∀ z, z ∈ C ↔ Row M T V K z := by
  obtain ⟨D,hD,hd⟩ := U.power ht
  obtain ⟨R,hR,hr⟩ := U.power (U.prod ht hv)
  have s := (two hv hk).cons ht
  obtain ⟨C,hC,h⟩ := select U (U.prod hD hR) s
    (rowTestIn U (parameter s 0) (parameter s 1) (parameter s 2) input)
  refine ⟨C,hC,fun z => (h z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨d,hm,r,hn,rfl,hsub,_,hr',_⟩
  refine pair_mem_prod.mpr ⟨(hd _).mpr ⟨hm,hsub⟩,(hr _).mpr ⟨hn,?_⟩⟩
  intro x hx
  obtain ⟨u,hu,t,hv,rfl⟩ := mem_prod.mp (hr' hx)
  exact pair_mem_prod.mpr ⟨hsub hu,hv⟩

def Through (M z r : ZFSet.{u}) := ∃ d ∈ M, z = pair d r

def AgreeTiers (M p q : ZFSet.{u}) := ∃ r ∈ M, ∃ s ∈ M,
  Through M p r ∧ Through M q s ∧ s ⊆ r

def agreesTest (hp : Slot e p) (hq : Slot e q) : Test e (fun w => AgreeTiers M (p w) (q w)) :=
  Test.ex (Test.ex ((Test.ex (Test.pairIs U Slot.new Slot.new.up.up hp.up.up.up)).and
    ((Test.ex (Test.pairIs U Slot.new Slot.new.up hq.up.up.up)).and (subtest U Slot.new Slot.new.up))))

def Block (M T V l p : ZFSet.{u}) :=
  ∃ a b, p = pair a b ∧ Row M T V V a ∧ Row M T V l b ∧ AgreeTiers M a b

include U in
theorem blocks (ht : T ∈ M) (hv : V ∈ M) (hk : K ∈ M) :
    ∃ C ∈ M, ∀ z, z ∈ C ↔ Block M T V K z := by
  obtain ⟨P,hP,p⟩ := rows U ht hv hv
  obtain ⟨Q,hQ,q⟩ := rows U ht hv hk
  let C := relation P Q (AgreeTiers M)
  have h : C ∈ M := relation_mem U hP hQ (two hP hQ) (agreesTest U Slot.new.up Slot.new)
  refine ⟨C,h,fun z => ?_⟩
  constructor
  · intro he
    obtain ⟨_,a,ha,b,hb,rfl,k⟩ := mem_sep.mp he
    exact ⟨a,b,rfl,(p _).mp ha,(q _).mp hb,k⟩
  rintro ⟨a,b,rfl,ha,hb,k⟩
  exact rel_mem.mpr ⟨(p _).mpr ha,(q _).mpr hb,k⟩

end IU1634.Internal
