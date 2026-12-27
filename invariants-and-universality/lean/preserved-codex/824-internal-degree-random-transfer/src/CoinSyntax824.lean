import CoinLaw824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

def validF (w z o d p : Nat) :=
  both (mapGraph p w d) (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 (w+2))))
    (.imp (neg (.eq 0 (z+1))) (someQ (both (.mem 0 1) (.all (.imp (.mem 0 2)
      (neg (arc (w+3) (o+3) (p+3) 1 0)))))))))
def eventF (w z o d p x : Nat) :=
  someQ (both (ReadSyntax.correct (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0)
    (someQ (both (Syntax.index (w+2) (d+2) (z+2) 0) (.mem 0 1))))
variable (v : Nat → M.obj)
include h

theorem valid_ok (w z o d p : Nat) (a : v w = M.omega) (b : v z = M.empty)
    (c : v o = M.one) (e : v d = M.two) :
    (validF w z o d p).holds M.mem v ↔ code M (v p) := by
  rw [validF,both_ok,mapGraph_ok h,a,e,code]
  refine and_congr_right fun r => ?_
  have t := fun S i j => arc_ok h (push j (push i (push S v))) (w+3) (o+3) (p+3) 1 0 a c r
  simp only [all_ok,imp_ok,mem_ok,neg_ok,eq_ok,some_ok,both_ok,t,push,a,b]
  rfl

theorem event_ok (w z o d p x : Nat) (a : v w = M.omega) (b : v z = M.empty)
    (c : v o = M.one) (e : v d = M.two) (rp : real M (v p)) (rx : real M (v x)) :
    (eventF w z o d p x).holds M.mem v ↔ event M (v p) (v x) := by
  have t := fun V => ReadSyntax.correct_ok h (push V v) (w+1) (z+1) (o+1) (d+1)
    (p+1) (x+1) 0 a b c e rp rx
  have i := fun V u => index_ok h (push u (push V v)) (w+2) (d+2) (z+2) 0 a
  simp only [eventF,some_ok,both_ok,t,i,mem_ok,push,b,e]
  constructor
  · rintro ⟨V,⟨s,r⟩,u,d',m⟩
    exact ⟨V,u,s,d',m,r⟩
  · rintro ⟨V,u,s,d',m,r⟩
    exact ⟨V,⟨s,r⟩,u,d',m⟩

theorem code_domain : ∃ C, ∀ p, M.mem p C ↔ code M p := by
  obtain ⟨R,r⟩ := h.cantor_exists
  obtain ⟨C,t⟩ := h.separation (validF 1 2 3 4 0)
    (push M.omega (push M.empty (push M.one fun _ => M.two))) R
  refine ⟨C,?_⟩
  intro p
  rw [t,r,valid_ok h _ _ _ _ _ _ rfl rfl rfl rfl]
  exact ⟨And.right,fun e => ⟨e.1,e⟩⟩

def packsF (k n D J d : Nat) :=
  both (.all (.imp (.mem 0 (D+1)) (.all (.imp (mapGraph 0 (k+2) (d+2))
    (someQ (both (mapGraph 0 (n+3) (d+3)) (jobF (J+3) 2 1 0)))))))
    (.all (.all (.all (.all (.all (.imp (.mem 4 (D+5)) (.imp (.mem 3 (D+5))
      (.imp (mapGraph 2 (k+5) (d+5)) (.imp (mapGraph 1 (k+5) (d+5))
        (.imp (mapGraph 0 (n+5) (d+5)) (.imp (jobF (J+5) 4 2 0)
          (.imp (jobF (J+5) 3 1 0) (both (.eq 4 3) (.eq 2 1))))))))))))))
theorem packs_ok (k n D J d : Nat) (e : v d = M.two) :
    (packsF k n D J d).holds M.mem v ↔ packs M (v k) (v n) (v D) (v J) := by
  simp only [packsF,packs,both_ok,some_ok,all_ok,imp_ok,mem_ok,eq_ok,mapGraph_ok h,job_ok h,push,e]
end Brief824.Degree
