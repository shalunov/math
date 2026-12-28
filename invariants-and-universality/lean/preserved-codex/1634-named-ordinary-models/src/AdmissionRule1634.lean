import ScopeRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

section
variable (u : Space M) {A : Type (u+1)} {e : Env M A}
    {p q T i D x y z L U V X : A → ZFSet.{u}}

def inRowTest (t : Slot e T) (j : Slot e i) (a : Slot e x) (b : Slot e y) (c : Slot e z)
    (d : Slot e p) : Test e (fun w => InRow M (T w) (i w) (x w) (y w) (z w) (p w)) :=
  Test.ex (Test.ex ((Test.pairIs u a.up.up b.up.up Slot.new.up).and
    ((Test.pairIs u j.up.up Slot.new.up Slot.new).and
      (markTest u Slot.new c.up.up d.up.up t.up.up))))

def underTest (l : Slot e L) (r : Slot e p) (a : Slot e q) :
    Test e (fun w => UnderBase M (L w) (p w) (q w)) :=
  Test.ex ((Test.ex (Test.pairIs u Slot.new.up Slot.new r.up.up)).and
    (Test.edge u Slot.new a.up l.up))

def settleTest (l : Slot e L) (t : Slot e T) (a : Slot e U) (v : Slot e V)
    (h : Slot e X) (d : Slot e D) (j : Slot e i) (b : Slot e y) (c : Slot e z) (k : Slot e q) :
    Test e (fun w => CanSettle M (L w) (T w) (U w) (V w) (X w) (D w) (i w) (y w) (z w) (q w)) :=
  Test.every u b (Test.every u h.up
    ((markTest u d.up.up j.up.up Slot.new t.up.up).imp
      ((underTest u l.up.up Slot.new k.up.up).imp (Test.someIn u h.up.up
        ((markTest u d.up.up.up j.up.up.up Slot.new t.up.up.up).and
          ((fullLeTest u l.up.up.up Slot.new Slot.new.up).and
            ((inRowTest u a.up.up.up j.up.up.up Slot.new.up.up b.up.up.up c.up.up.up Slot.new).or
              (inRowTest u v.up.up.up j.up.up.up Slot.new.up.up b.up.up.up c.up.up.up Slot.new))))))))
end

def PermissionCode (M b L T U V X F W D i A p : ZFSet.{u}) :=
  (∃ z ∈ b, pair p z ∈ W ∧ A = pair one z) ∨
    ∃ y ∈ b, ∃ z ∈ b, ∃ q ∈ M, pair p z ∈ W ∧ Img M A y z ∧ Part M true p q ∧
      Stamped b F y z ∧ InThin M q i z ∧ CanSettle M L T U V X D i y z q

def GateRule (M c b L T U V X F W : ZFSet.{u}) :=
  fun D k => ∃ i ∈ c, ∃ A ∈ atoms b, ∃ p ∈ X, ∃ h ∈ M,
    h = pair i A ∧ k = pair h p ∧ PermissionCode M b L T U V X F W D i A p

variable (B : Ground M l) {b c L T U V X F W Y N : ZFSet.{u}}

set_option maxHeartbeats 3400000 in
include B in
theorem gate_rule_in (cm : c ∈ M) (bm : b ∈ M) (lm : L ∈ M) (tm : T ∈ M)
    (um : U ∈ M) (vm : V ∈ M) (xm : X ∈ M) (fm : F ∈ M) (wm : W ∈ M)
    (ym : Y ∈ M) (nm : N ∈ M) :
    relation Y N (GateRule M c b L T U V X F W) ∈ M := by
  have u := B.space
  have z := B.transitive B.nat omega_zero
  have a := ((((two cm bm).cons fm).cons wm).cons z).cons (B.transitive B.bits one_digit)
  have d := (((((a.cons (atoms_in u bm z)).cons lm).cons tm).cons um).cons vm).cons xm
  have w := (d.cons nm).cons ym
  apply relation_mem u ym nm d
  unfold GateRule PermissionCode InThin Stamped Img
  simp only [Part]
  refine exMember u ?_ (exMember u ?_ (exMember u ?_ (exModel (Test.and ?_ (Test.and ?_
    (Test.or ?_ (exMember u ?_ (exMember u ?_ (exModel (Test.and ?_ (Test.and ?_ (Test.and ?_
      (Test.and ?_ (Test.and ?_ (settleTest u ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))))))))))))))
  all_goals space_def u w
  all_goals exact parameter w 13

end IU1634.Internal
