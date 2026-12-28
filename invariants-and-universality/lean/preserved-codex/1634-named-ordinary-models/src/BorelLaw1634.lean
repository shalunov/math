import Signal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- A Borel code is a countable well-founded circuit. Each gate is the
complement of a countable union of preceding gates and coordinate cylinders.
The real giving the gate values for an input belongs to the model. -/
def CircuitOrder (W : ZFSet.{u}) :=
  WellFounded (fun m n : ↥(omega.{u}) => pair n.val m.val ∈ W)

def GateLaw (N W L R S : ZFSet.{u}) (x y : ZFSet.{u} → Prop) :=
  ∀ n ∈ N, n ∈ S ↔ ¬ ∃ k ∈ N,
    (pair n k ∈ W ∧ k ∈ S) ∨ (pair n k ∈ L ∧ x k) ∨ (pair n k ∈ R ∧ y k)

def CodedBit (M Y D n : ZFSet.{u}) :=
  ∃ W ∈ M, ∃ L ∈ M, ∃ R ∈ M, CircuitOrder W ∧
    W ⊆ grid ∧ L ⊆ grid ∧ R ⊆ grid ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∃ S ∈ M, S ⊆ omega ∧
      GateLaw omega W L R S (· ∈ x) (· ∈ y) ∧
      ∀ t, pair (pair x y) t ∈ D → (∅ ∈ S ↔ n ∈ t)

def BorelSquare (M Y D : ZFSet.{u}) :=
  IsFunc (prod Y Y) Y D ∧ D ∈ M ∧ ∀ n ∈ omega, CodedBit M Y D n

def CircuitLaw (M b a N z V F H o A B W L R : ZFSet.{u}) :=
  ∀ i ∈ b, ∀ j ∈ a, ∃ S ∈ M,
    (z ∈ S ↔ ∃ t ∈ V, pair (pair i j) t ∈ F ∧ pair t o ∈ H) ∧
    GateLaw N W L R S (fun n => pair i n ∈ A) (fun n => pair j n ∈ B)

theorem gates_unique {W L R S W' L' R' S' : ZFSet.{u}} {x y x' y' : ZFSet.{u} → Prop}
    (d : CircuitOrder W) (h : GateLaw omega W L R S x y) (t : GateLaw omega W' L' R' S' x' y')
    (w : ∀ i ∈ omega, ∀ j ∈ omega, pair i j ∈ W' ↔ pair i j ∈ W)
    (l : ∀ i ∈ omega, ∀ j ∈ omega, pair i j ∈ L' ↔ pair i j ∈ L)
    (r : ∀ i ∈ omega, ∀ j ∈ omega, pair i j ∈ R' ↔ pair i j ∈ R)
    (p : ∀ i ∈ omega, x' i ↔ x i) (q : ∀ i ∈ omega, y' i ↔ y i) :
    ∅ ∈ S' ↔ ∅ ∈ S := by
  have a (m : ↥(omega.{u})) : m.val ∈ S' ↔ m.val ∈ S := by
    induction m using d.induction with
    | h m ih =>
      rw [t _ m.property,h _ m.property]
      apply not_congr
      apply exists_congr
      intro j
      apply and_congr_right
      intro k
      rw [w _ m.property j k,l _ m.property j k,r _ m.property j k,p j k,q j k]
      exact or_congr (and_congr_right (fun e => ih ⟨j,k⟩ e)) Iff.rfl
  exact a ⟨_,omega_zero⟩

variable {A : Type (u+1)} {e : Env M A} (U : Space M)
  {b a n z v f h o l r w p q s i j : A → ZFSet.{u}}

def gateTest (hn : Slot e n) (hw : Slot e w) (hl : Slot e l) (hr : Slot e r)
    (hs : Slot e s) (hi : Slot e i) (hj : Slot e j) (hp : Slot e p) (hq : Slot e q) :
    Test e (fun t => GateLaw (n t) (w t) (l t) (r t) (s t) (fun k => pair (i t) k ∈ p t)
      (fun k => pair (j t) k ∈ q t)) :=
  Test.every U hn ((Test.mem Slot.new hs.up).iff
    (Test.someIn U hn.up
      (((Test.edge U Slot.new.up Slot.new hw.up.up).and (Test.mem Slot.new hs.up.up)).or
        (((Test.edge U Slot.new.up Slot.new hl.up.up).and
            (Test.edge U hi.up.up Slot.new hp.up.up)).or
          ((Test.edge U Slot.new.up Slot.new hr.up.up).and
            (Test.edge U hj.up.up Slot.new hq.up.up))))).not)

def circuitTest (hb : Slot e b) (ha : Slot e a) (hn : Slot e n) (hz : Slot e z)
    (hv : Slot e v) (hf : Slot e f) (hh : Slot e h) (ho : Slot e o)
    (hp : Slot e p) (hq : Slot e q) (hw : Slot e w) (hl : Slot e l) (hr : Slot e r) :
    Test e (fun t => CircuitLaw M (b t) (a t) (n t) (z t) (v t) (f t) (h t) (o t)
      (p t) (q t) (w t) (l t) (r t)) :=
  Test.every U hb (Test.every U ha.up (Test.ex
    (((Test.mem hz.up.up.up Slot.new).iff
      (Test.someIn U hv.up.up.up
        ((markTest U Slot.new.up.up.up Slot.new.up.up Slot.new hf.up.up.up.up).and
          (Test.edge U Slot.new ho.up.up.up.up hh.up.up.up.up)))).and
     (gateTest U hn.up.up.up hw.up.up.up hl.up.up.up hr.up.up.up Slot.new Slot.new.up.up
      Slot.new.up hp.up.up.up hq.up.up.up))))

end IU1634.Internal
