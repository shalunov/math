import CoinOrder824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def classes (M : Sets.{u}) (C Q V : M.obj) :=
  (∀ p, M.mem p C ↔ code M p) ∧ M.Map V C Q ∧
    (∀ p, code M p → value M p (M.app V p)) ∧
    ∀ U, M.mem U Q ↔ ∃ p, code M p ∧ value M p U

variable {C Q V U p q : M.obj}
include h
theorem value_unique (u : value M p U) (v : value M p V) : U = V :=
  h.ext U V fun t => (u t).trans (v t).symm

theorem self_class (cp : code M p) (u : value M p U) : M.mem p U :=
  (u p).mpr ⟨cp,ae_of_iff h fun _ _ => Iff.rfl⟩

theorem class_graph : ∃ C Q V, classes M C Q V := by
  obtain ⟨C,c⟩ := code_domain h
  obtain ⟨G,o⟩ := internal_order h
  let t := someQ (both (.mem 0 2) (.all (equiv (.mem 0 2)
    (both (cell 4 1 0) (cell 4 0 1)))))
  obtain ⟨Q,r⟩ := h.separation t (push C fun _ => G) (M.power C)
  have eq (U) : M.mem U Q ↔ ∃ p, code M p ∧ value M p U := by
    rw [r]
    simp only [t,some_ok,both_ok,mem_ok,all_ok,equiv_ok,cell_ok _ h,push,c]
    constructor
    · rintro ⟨_,p,cp,u⟩
      exact ⟨p,cp,(graph_value o cp).mp u⟩
    · rintro ⟨p,cp,u⟩
      exact ⟨(h.power_spec ..).mpr (fun _ m => (c _).mpr ((u _).mp m).1),
        p,cp,(graph_value o cp).mpr u⟩
  obtain ⟨V,m,d⟩ := h.tabulate (D := C) (Y := Q) (value M)
    (.all (equiv (.mem 0 1) (both (cell 4 3 0) (cell 4 0 3)))) (fun _ => G)
    (by
      intro p a U _
      simp only [all_ok,equiv_ok,mem_ok,both_ok,cell_ok _ h,push]
      exact graph_value o ((c _).mp a))
    (by
      intro p a
      obtain ⟨U,u⟩ := value_exists h ((c _).mp a)
      exact ⟨U,(eq _).mpr ⟨p,(c _).mp a,u⟩,u,fun _ v => value_unique h v u⟩)
  exact ⟨C,Q,V,c,m,fun _ cp => d _ ((c _).mpr cp),eq⟩

theorem quotient_eq (z : choice M) (t : classes M C Q V) (a : code M p) (b : code M q) :
    M.app V p = M.app V q ↔ aeEq M (event M p) (event M q) := by
  have u := t.2.2.1 p a
  have v := t.2.2.1 q b
  constructor
  · intro e
    rw [e] at u
    exact ((u q).mp (self_class h b v)).2
  · intro e
    apply h.ext
    intro s
    rw [u,v]
    exact and_congr Iff.rfl ⟨ae_eq_trans h z ⟨e.2,e.1⟩,ae_eq_trans h z e⟩

def belowClass (M : Sets.{u}) (U V : M.obj) :=
  ∃ p q, M.mem p U ∧ M.mem q V ∧ aeLe M (event M p) (event M q)

theorem quotient_le (z : choice M) (t : classes M C Q V) (a : code M p) (b : code M q) :
    belowClass M (M.app V p) (M.app V q) ↔ aeLe M (event M p) (event M q) := by
  have u := t.2.2.1 p a
  have v := t.2.2.1 q b
  constructor
  · rintro ⟨x,y,c,d,e⟩
    exact ae_trans h z ((u _).mp c).2.1 (ae_trans h z e ((v _).mp d).2.2)
  · exact fun e => ⟨p,q,self_class h a u,self_class h b v,e⟩

theorem class_order (t : classes M C Q V) :
    ∃ E, ∀ U W, M.atPair E U W ↔ M.mem U Q ∧ M.mem W Q ∧ belowClass M U W := by
  obtain ⟨G,g⟩ := internal_order h
  let r := someQ (someQ (both (ord 2 1 0) (both (.mem 1 3) (both (.mem 0 3)
    (someQ (someQ (both (.mem 1 3) (both (.mem 0 2) (cell 6 1 0)))))))))
  obtain ⟨E,e⟩ := h.separation r (push Q fun _ => G) (M.power (M.power Q))
  refine ⟨E,?_⟩
  intro X Y
  rw [Sets.atPair,e]
  simp only [r,some_ok,both_ok,mem_ok,ord_ok _ h,cell_ok _ h,push]
  constructor
  · rintro ⟨_,_,_,u,a,b,p,q,d,f,l⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj u
    exact ⟨a,b,p,q,d,f,((g p q).mp l).2.2⟩
  · rintro ⟨a,b,p,q,d,f,l⟩
    obtain ⟨_,_,u⟩ := (t.2.2.2 _).mp a
    obtain ⟨_,_,v⟩ := (t.2.2.2 _).mp b
    exact ⟨h.ordered_in a b,X,Y,rfl,a,b,p,q,d,f,(g p q).mpr ⟨((u _).mp d).1,((v _).mp f).1,l⟩⟩
end Brief824.Degree
