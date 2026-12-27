import Probe824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {W : M.obj}
def realizes (W : M.obj) (c : Context M) (i : O M) (z : c.B.obj) :=
  ∃ q : Program M, Table.named W i.val q ∧ ∀ n, nat c.B n → run (Run.up c.j q) z c.x n
def computes (W : M.obj) (c : Context M) (i : O M) := realizes W c i c.y

include h
theorem computes_code (d : Principal.dictionary M W) : coded (computes W) := by
  obtain ⟨b,rb,bz⟩ := h.characteristic .bot (fun _ => M.empty)
  obtain ⟨t,rt,to'⟩ := h.characteristic (.eq 0 0) (fun _ => M.empty)
  have r := repeated h (right_code h)
  have a := disj h (conj h (probe_code h d rb) (complement h r)) (conj h (probe_code h d rt) r)
  refine simultaneous h a ?_
  intro c i
  let u := fun n : O M => ∃ q : Program M, Table.named W i.val q ∧ run (Run.up c.j q) c.y c.x (num c n).val
  have e (n : O M) :
      ((probe W b c i n ∧ ¬right c n) ∨ (probe W t c i n ∧ right c n)) ↔ u n := by
    have k := (c.ry.2 _ (num c n).property).1
    by_cases m : right c n
    · have y := (Bad.at_bit c.j rt n).mpr ((to' _ n.property).mpr rfl)
      have g := c.j.outside.bit_present (((c.j.real_iff _).mpr rt).2 _ (num c n).property).1 k
        (iff_of_true y m)
      simp only [probe,u,m,not_true_eq_false,and_false,false_or,and_true,Principal.depends g]
    · have y : ¬onBit c.B (c.j.i b) (num c n) := fun f => (bz _ n.property).mp ((Bad.at_bit c.j rb n).mp f)
      have g := c.j.outside.bit_present (((c.j.real_iff _).mpr rb).2 _ (num c n).property).1 k
        (iff_of_false y m)
      simp only [probe,u,m,not_false_eq_true,and_false,or_false,and_true,Principal.depends g]
  simp only [mat_ok,e]
  constructor
  · intro v
    obtain ⟨q,y,_⟩ := v (zero h)
    refine ⟨q,y,?_⟩
    intro n nn
    obtain ⟨i',a⟩ := Bad.onto c.j ⟨n,nn⟩
    obtain ⟨q',y',g⟩ := v i'
    rw [← Table.rigid h y y'] at g
    exact (show (num c i').val = n from congrArg Subtype.val a) ▸ g
  · rintro ⟨q,y,v⟩ n
    exact ⟨q,y,v _ (num c n).property⟩

theorem program_iff (d : Principal.dictionary M W) (c : Context M) (z : c.B.obj) :
    (∃ i, realizes W c i z) ↔ tle c.B z c.x := by
  constructor
  · rintro ⟨i,q,y,t⟩
    obtain ⟨n,a,b,g,f⟩ := program_up c.j (Table.good y)
    exact ⟨_,_,_,_,_,n,a,b,g,f,t⟩
  · rintro ⟨l,o,r,a,b,n,t,g,f,u,v⟩
    obtain ⟨q,p,eq⟩ := Run.back c.j (t := ⟨l,o,r,a,b⟩) ⟨n,t,g,f,u⟩
    obtain ⟨i,y⟩ := Table.enumeration h (Principal.working h d) p
    refine ⟨i,q,y,?_⟩
    rw [eq]
    exact v

theorem reducibility : coded (fun c : Context M => fun _ => tle c.B c.y c.x) := by
  obtain ⟨W,d⟩ := Word.mark_table h
  refine recode (some_of h (computes_code h d) (all_rel h)) ?_
  intro c _
  simp only [any,true_and,computes]
  exact program_iff h d c c.y

theorem probe_read {b : M.obj} (rb : real M b) (o : ∀ i : O M, onBit M b i)
    {c : Context M} {i : O M} {z : c.B.obj} (rz : real c.B z) (m : realizes W c i z) (n : O M) :
    probe W b c i n ↔ onBit c.B z (num c n) := by
  obtain ⟨q,t,r⟩ := m
  have a := (Bad.at_bit c.j rb n).mpr (o n)
  constructor
  · rintro ⟨q',t',s⟩
    rw [← Table.rigid h t t'] at s
    exact (run_unique c.j.outside (program_up c.j (Table.good t)) (r _ (num c n).property) s).trans a
  · intro e
    have g := c.j.outside.bit_present (((c.j.real_iff _).mpr rb).2 _ (num c n).property).1
      (rz.2 _ (num c n).property).1 (iff_of_true a e)
    exact ⟨q,t,(Principal.depends g).mpr (r _ (num c n).property)⟩
end Brief824.Degree
