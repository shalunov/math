import Response824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {U W E s x p q d f X Y Z r : M.obj} {side : Bool}

def readings (U p d x r s : M.obj) :=
  (∀ i, Holds M U (port h (zero h) (zero h) i) ↔ onBit M x i) ∧
  (∀ i, Holds M U (port h (one h) (two h) i) ↔ onBit M s i) ∧
  (Holds M U (port h (zero h) (two h) (zero h)) ↔ I M p x r) ∧
  (Holds M U (port h (two h) (two h) (zero h)) ↔ I M d r r)

theorem controls (cp : code M p) (rep : represented M q f) (cd : code M d)
    (rx : real M x) (rr : real M r) (a : bank h U X Y Z) (c : triple M p q d x r X Y Z) :
    readings h U p d x r (M.app f r) :=
  ⟨fun i => (a.2.1.2 _).symm.trans (leaves h c.1 i).1,
   fun i => (a.2.2.1.2 _).symm.trans ((emitted h rep.2.1 rr rr c.2.1 i).symm.trans
     (rep.2.2 r _ rr i.property).symm),
   (a.2.1.2 _).symm.trans (emitted h cp rx rr c.1 (zero h)).symm,
   (a.2.2.2.2 _).symm.trans (emitted h cd rr rr c.2.2 (zero h)).symm⟩

def prescribed (W E U : M.obj) (side : Bool) (w : O M) :=
  ∀ i a, pins h W E side a w i → (Holds M U i ↔ a = true)

theorem req (w : O M) : requiresAt (pins h W E side true) (pins h W E side false)
    (Holds M U) w ↔ prescribed h W E U side w := by
  constructor
  · intro m i a pi
    cases a
    · exact iff_of_false (m.2 i pi) Bool.false_ne_true
    · exact iff_of_true (m.1 i pi) rfl
  · exact fun m => ⟨fun i p => (m i _ p).mpr rfl,fun i p b => Bool.false_ne_true ((m i _ p).mp b)⟩

theorem sign_rule {P Q : Prop} (e : ∀ a : Bool, (P ↔ a = true) → (Q ↔ a = true)) :
    Q ↔ P := by
  by_cases u : P
  · exact (e true (iff_of_true u rfl)).trans (iff_of_true rfl u)
  · exact (e false (iff_of_false u Bool.false_ne_true)).trans (iff_of_false Bool.false_ne_true u)

include h in
theorem pattern_iff (n v : O M) : Run.pattern M W (M.succ n.val) v.val x ↔
    ∀ i : O M, (M.mem i.val n.val ∨ i = n) → (Arc M W v i ↔ onBit M x i) := by
  constructor
  · intro b i g
    exact b _ ((h.succ_iff ..).mpr (g.symm.imp_left (congrArg Subtype.val)))
  · intro b i g
    exact b ⟨i,h.lt_nat (h.succ_nat n.property) g⟩
      (((h.succ_iff ..).mp g).symm.imp_right fun t => Subtype.ext t)
end Brief824.Game
