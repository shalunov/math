import LowerRun824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree.Lower
open Syntax Run
universe u v
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def equationF (w z o d p x r V a k i : Nat) : Formula :=
  .imp (Syntax.index w a k i) (equiv (.mem i V) (either
    (both (.eq a z) (cell x k o)) (either (both (.eq a o) (cell r k o))
      (both (neg (.mem a d)) (.all (.imp (arc (w+1) (o+1) (p+1) (i+1) 0)
        (neg (.mem 0 (V+1)))))))))

def circuitF (w z o d p x r V : Nat) := both
  (.all (.imp (.mem 0 (V+1)) (.mem 0 (w+1))))
  (.all (.all (.all (equationF (w+3) (z+3) (o+3) (d+3)
    (p+3) (x+3) (r+3) (V+3) 2 1 0))))

def memberF (w z o d p x r : Nat) :=
  someQ (both (circuitF (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) (r+1) 0)
    (someQ (both (Syntax.index (w+2) (d+2) (z+2) 0) (.mem 0 1))))

include h

theorem equation_ok (w z o d p x r V a k i : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (hp : real M (s p)) (hx : real M (s x)) (hr : real M (s r)) :
    (equationF w z o d p x r V a k i).holds M.mem s ↔
    (idx M (s a) (s k) (s i) → (M.mem (s i) (s V) ↔
      (s a = M.empty ∧ M.app (s x) (s k) = M.one) ∨
      (s a = M.one ∧ M.app (s r) (s k) = M.one) ∨
      (¬ M.mem (s a) M.two ∧ ∀ j, edge M (s p) (s i) j → ¬ M.mem j (s V)))) := by
  rw [equationF,imp_ok,index_ok h _ _ _ _ _ hw]
  apply imp_congr_right
  intro g
  have f := fun j => arc_ok h (push j s) (w+1) (o+1) (p+1) (i+1) 0 hw ho hp
  simp only [equiv_ok,either_ok,both_ok,eq_ok,cell_ok _ h,mem_ok,neg_ok,all_ok,imp_ok,
    hz,ho,hd,ReadSyntax.one_cell h hx g.2.1,ReadSyntax.one_cell h hr g.2.1,f,push]

theorem circuit_ok (w z o d p x r V : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (hp : real M (s p)) (hx : real M (s x)) (hr : real M (s r)) :
    (circuitF w z o d p x r V).holds M.mem s ↔
      Circuit.correct M (s p) (s x) (s r) (s V) := by
  simp only [circuitF,both_ok,all_ok,imp_ok,mem_ok,push,hw]
  exact and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun k => forall_congr' fun i =>
    equation_ok h (push i (push k (push a s))) (w+3) (z+3) (o+3) (d+3)
      (p+3) (x+3) (r+3) (V+3) 2 1 0 hw hz ho hd hp hx hr)

theorem member_ok (w z o d p x r : Nat)
    (hw : s w = M.omega) (hz : s z = M.empty) (ho : s o = M.one) (hd : s d = M.two)
    (hp : real M (s p)) (hx : real M (s x)) (hr : real M (s r)) :
    (memberF w z o d p x r).holds M.mem s ↔ I M (s p) (s x) (s r) := by
  have t := fun V => circuit_ok h (push V s) (w+1) (z+1) (o+1) (d+1)
    (p+1) (x+1) (r+1) 0 hw hz ho hd hp hx hr
  have i := fun V u => index_ok h (push u (push V s)) (w+2) (d+2) (z+2) 0 hw
  simp only [memberF,some_ok,both_ok,t,i,mem_ok,push,hz,hd]
  constructor
  · rintro ⟨V,⟨a,y⟩,u,b,m⟩
    exact ⟨V,u,a,b,m,y⟩
  · rintro ⟨V,u,a,b,m,y⟩
    exact ⟨V,⟨a,y⟩,u,b,m⟩

end Brief824.Degree.Lower
