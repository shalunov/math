import PairReals1634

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

variable {P R : InternalForcing M} {V f r : ZFSet.{u}} (U : Space M)
    (h : IsPair P V f r R)

def Weight (M z x : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ d ∈ M, x = pair p d ∧ RecordParts M d (fun _ i _ => z ∈ i)

def weightTest {A : Type (u+1)} {e : Env M A} {x z : A → ZFSet.{u}}
    (hz : Slot e z) (hx : Slot e x) :
    Test e (fun w => Weight M (z w) (x w)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hx.up.up).and
    (partsTest U (e := e.more.more) (F := fun w _ i _ => z w.2.2 ∈ i) Slot.new
      (Test.mem hz.up.up.up.up.up Slot.new.up))))

def Events (M : ZFSet.{u}) := prod omega (prod omega (cyls M))
def Weights (R : InternalForcing M) (σ : ZFSet.{u}) :=
  Reads R (Events M) (relation (Events M) R.carrier (Weight M)) σ

theorem weights_exist (B : GroundZF M) (hw : omega ∈ M) (hb : digits.{u} ∈ M)
    (R : InternalForcing M) : ∃ σ, Weights R σ := by
  let W := ground_space R B
  have ht : Events M ∈ M :=
    W.prod hw (W.prod hw (fin_in W hw (W.prod hb (W.prod hw hb))))
  exact read_set R B ht (T := relation (Events M) R.carrier (Weight M))
    (relation_mem W ht R.carrier_mem (two hw hb) (weightTest W Slot.new.up Slot.new))

variable {σ p b i j z : ZFSet.{u}} {x : R.Conditions} {G : Set R.Conditions}

include U in
theorem Entry.weight (k : Entry P V f r x.val p b i j) : Weight M z x.val ↔ z ∈ i := by
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,_,_,d,m⟩
    have eq := ((pair_inj.mp (k.code.symm.trans e)).2).trans d
    exact (pair_inj.mp (pair_inj.mp eq).2).1.symm ▸ m
  have v := (fin_mem.mp k.bits).2.1
  have y := (fin_mem.mp k.pos).2.1
  have w := (fin_mem.mp k.neg).2.1
  exact fun hz => ⟨_,U.down P.carrier_mem k.base,_,U.pairing v (U.pairing y w),k.code,
    _,v,_,y,_,w,rfl,hz⟩

include h U in
theorem weight_read (w : Weights R σ) (g : Generic R G) :
    z ∈ val R G σ ↔ ∃ x ∈ G, ∃ p b i j, Entry P V f r x.val p b i j ∧ z ∈ i := by
  rw [w.2.2 g]
  constructor
  · rintro ⟨_,x,hx,k⟩
    obtain ⟨p,b,i,j,t⟩ := h.entry x
    exact ⟨x,hx,p,b,i,j,t,(t.weight U).mp (rel_mem.mp k).2.2⟩
  rintro ⟨x,hx,p,b,i,j,t,m⟩
  have a := (fin_mem.mp t.pos).1 m
  exact ⟨a,x,hx,rel_mem.mpr ⟨a,x.property,(t.weight U).mpr m⟩⟩

include h in
theorem instructions_mono {y : R.Conditions} {p' b' i' j' : ZFSet.{u}}
    (l : R.le y x) (s : Entry P V f r x.val p b i j) (t : Entry P V f r y.val p' b' i' j') :
    i ⊆ i' ∧ j ⊆ j' := by
  obtain ⟨_,_,_,_,_,_,_,_,fy,fx,_,_,_,_,_,_,_,_,_,sy,sx,_,
    _,_,_,_,_,_,_,_,dy,dx,k⟩ := (h.order _ _).mp l
  have hy := pair_inj.mp (dy.symm.trans (pair_inj.mp (sy.symm.trans
    ((pair_inj.mp (fy.symm.trans t.code)).2))).2)
  have hx := pair_inj.mp (dx.symm.trans (pair_inj.mp (sx.symm.trans
    ((pair_inj.mp (fx.symm.trans s.code)).2))).2)
  rw [← hy.1,← hy.2,← hx.1,← hx.2]
  exact k


end IU1634.Internal
