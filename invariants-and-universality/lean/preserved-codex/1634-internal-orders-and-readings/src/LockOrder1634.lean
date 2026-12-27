import LockedSets1634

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
variable {A : Type (u+1)} {e : Env M A} {v d r b s p q : A → ZFSet.{u}} (U : Space M)

def OnPairs (M : ZFSet.{u})
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}) :=
  ∃ d ∈ M, ∃ r ∈ M, ∃ b ∈ M, ∃ s ∈ M,
    x = pair d r ∧ y = pair b s ∧ F d r b s

def onPairsTest {F : A → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hp : Slot e p) (hq : Slot e q)
    (hf : Test e.more.more.more.more (fun w => F w.2.2.2.2 w.2.2.2.1 w.2.2.1 w.2.1 w.1)) :
    Test e (fun w => OnPairs M (F w) (p w) (q w)) :=
  Test.ex (Test.ex (Test.ex (Test.ex
    ((Test.pairIs U Slot.new.up.up.up Slot.new.up.up hp.up.up.up.up).and
      ((Test.pairIs U Slot.new.up Slot.new hq.up.up.up.up).and hf)))))

def Locks (V D R B S : ZFSet.{u}) :=
  B ⊆ D ∧ S ⊆ R ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ y ∈ V,
    (pair i y ∈ R ∧ pair j y ∈ R) ↔ (pair i y ∈ S ∧ pair j y ∈ S)

def locksTest (hv : Slot e v) (hd : Slot e d) (hr : Slot e r) (hb : Slot e b) (hs : Slot e s) :
    Test e (fun w => Locks (v w) (d w) (r w) (b w) (s w)) :=
  (subtest U hb hd).and ((subtest U hs hr).and
    (Test.every U hb (Test.every U hb.up ((Test.eq Slot.new.up Slot.new).not.imp
      (Test.every U hv.up.up
        (((Test.edge U Slot.new.up.up Slot.new hr.up.up.up).and
          (Test.edge U Slot.new.up Slot.new hr.up.up.up)).iff
        ((Test.edge U Slot.new.up.up Slot.new hs.up.up.up).and
          (Test.edge U Slot.new.up Slot.new hs.up.up.up))))))))

def RowLe (M V : ZFSet.{u}) := OnPairs M (Locks V)
def LockedLe (M V : ZFSet.{u}) := OnPairs M (fun d r b s => RowLe M V d b ∧ RowLe M V r s)

def rowLeTest (hv : Slot e v) (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => RowLe M (v w) (p w) (q w)) :=
  onPairsTest U (F := fun w => Locks (v w)) hp hq
    (locksTest U hv.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new)

def lockedTest (hv : Slot e v) (hp : Slot e p) (hq : Slot e q) :
    Test e (fun w => LockedLe M (v w) (p w) (q w)) :=
  onPairsTest U (F := fun w d r b s => RowLe M (v w) d b ∧ RowLe M (v w) r s) hp hq
    ((rowLeTest U hv.up.up.up.up Slot.new.up.up.up Slot.new.up).and
      (rowLeTest U hv.up.up.up.up Slot.new.up.up Slot.new))

variable {V X Y Z T K : ZFSet.{u}}

theorem compose_pairs {F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (tr : ∀ a b c d e f, F a b c d → F c d e f → F a b e f)
    (h : OnPairs M F X Y) (k : OnPairs M F Y Z) : OnPairs M F X Z := by
  obtain ⟨a,ha,b,hb,c,_,d,_,rfl,rfl,f⟩ := h
  obtain ⟨c',_,d',_,e,he,r,hr,hc,rfl,g⟩ := k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp hc
  exact ⟨a,ha,b,hb,e,he,r,hr,rfl,rfl,tr _ _ _ _ _ _ f g⟩

theorem row_trans (h : RowLe M V X Y) (k : RowLe M V Y Z) : RowLe M V X Z := by
  refine compose_pairs ?_ h k
  intro a b c d e f A B
  exact ⟨fun _ u => A.1 (B.1 u),fun _ u => A.2.1 (B.2.1 u),fun i hi j hj ne y hy =>
    (A.2.2 i (B.1 hi) j (B.1 hj) ne y hy).trans (B.2.2 i hi j hj ne y hy)⟩

theorem lock_trans (h : LockedLe M V X Y) (k : LockedLe M V Y Z) : LockedLe M V X Z :=
  compose_pairs (fun _ _ _ _ _ _ a b => ⟨row_trans a.1 b.1,row_trans a.2 b.2⟩) h k

theorem row_self (h : Row M T V K X) : RowLe M V X X := by
  obtain ⟨d,hd,r,hr,rfl,_⟩ := h
  exact ⟨d,hd,r,hr,d,hd,r,hr,rfl,rfl,fun _ h => h,fun _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩

include U in
theorem row_in (h : Row M T V K X) : X ∈ M := by
  obtain ⟨d,hd,r,hr,rfl,_⟩ := h
  exact U.pairing hd hr

structure IsLocked (M T V K : ZFSet.{u}) (P : InternalForcing M) : Prop where
  cond : ∀ p, p ∈ P.carrier ↔ Block M T V K p
  order : ∀ p q : P.Conditions, P.le p q ↔ LockedLe M V p.val q.val

include U in
theorem locked_exists (ht : T ∈ M) (hv : V ∈ M) (hk : K ∈ M) :
    ∃ P, IsLocked M T V K P := by
  obtain ⟨C,hC,hs⟩ := blocks U ht hv hk
  have w := two hv hv
  have v := (w.cons hC).cons hC
  have h : relation C C (LockedLe M V) ∈ M :=
    relation_mem U hC hC w (lockedTest U (parameter v 2).up.up Slot.new.up Slot.new)
  have self (p) (hp : p ∈ C) : LockedLe M V p p := by
    obtain ⟨a,b,rfl,ha,hb,_⟩ := (hs _).mp hp
    have x := row_in U ha
    have y := row_in U hb
    exact ⟨a,x,b,y,a,x,b,y,rfl,rfl,row_self ha,row_self hb⟩
  let f := fun p (h : p ∈ C) q (_ : q ∈ C) r (_ : r ∈ C) =>
    fun u : LockedLe M V p q => fun k : LockedLe M V q r => lock_trans u k
  exact ⟨orderIn U hC h self f,hs,fun p q => order_read U hC h self f p q⟩

end IU1634.Internal
