import CoinBudget824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {A q k K H : M.obj}
def lowerTest (M : Sets.{u}) (A q i x : M.obj) :=
  event M (M.app A i) x ∧ ¬ event M q x
def allowance (M : Sets.{u}) (K A q i U : M.obj) :=
  smallOpen M U (M.app K (M.succ i)) ∧
  ∀ x, real M x → lowerTest M A q i x → openCover M U x
def allowF (w z o d K A q i U : Nat) :=
  someQ (someQ (someQ (both (Path.F.inc (i+3) 2) (both (cell (K+3) 2 1)
    (both (cell (A+3) (i+3) 0) (both (openF (w+3) (d+3) (U+3) 1)
      (.all (.imp (mapGraph 0 (w+4) (d+4)) (.imp
        (both (eventF (w+4) (z+4) (o+4) (d+4) 1 0)
          (neg (eventF (w+4) (z+4) (o+4) (d+4) (q+4) 0)))
        (coversF (w+4) (d+4) (U+4) 0))))))))))
include h
theorem allow_ok (v : Nat → M.obj) (w z o d B T p i U : Nat)
    (a : v w = M.omega) (b : v z = M.empty) (c : v o = M.one) (e : v d = M.two)
    (m : regVec M (v B)) (t : events M (v T)) (l : code M (v p)) (ni : nat M (v i)) :
    (allowF w z o d B T p i U).holds M.mem v ↔ allowance M (v B) (v T) (v p) (v i) (v U) := by
  obtain ⟨⟨_,s⟩,y⟩ := t
  have g := fun j n r => open_ok h (push r (push n (push j v))) (w+3) (d+3) (U+3) 1 a e
  simp only [allowF,some_ok,both_ok,Path.F.inc_ok h _,cell_ok _ h,g,push,allowance]
  have ex {α : Sort _} (x : α) (P : α → α → α → Prop) :
      (∃ u a b, u = x ∧ P u a b) ↔ ∃ a b, P x a b :=
    ⟨fun ⟨_,a,b,e,t⟩ => ⟨a,b,e ▸ t⟩,fun ⟨a,b,t⟩ => ⟨x,a,b,rfl,t⟩⟩
  rw [ex]
  simp only [h.cell_app m (h.succ_nat ni),h.cell_app s ni]
  have ex' (x y : M.obj) (P : M.obj → M.obj → Prop) :
      (∃ a b, x = a ∧ y = b ∧ P a b) ↔ P x y :=
    ⟨fun ⟨_,_,rfl,rfl,t⟩ => t,fun t => ⟨x,y,rfl,rfl,t⟩⟩
  rw [ex']
  refine and_congr Iff.rfl ?_
  rw [all_ok]
  refine forall_congr' fun x => ?_
  let u := push x (push (M.app (v T) (v i)) (push (M.app (v B) (M.succ (v i))) (push (M.succ (v i)) v)))
  simp only [imp_ok,mapGraph_ok h,push,a,e]
  refine imp_congr_right fun rx => ?_
  rw [both_ok,neg_ok,event_ok h u (w+4) (z+4) (o+4) (d+4) 1 0 a b c e (y _ ni).1 rx,
    event_ok h u (w+4) (z+4) (o+4) (d+4) (p+4) 0 a b c e l.1 rx,
    covers_ok h u (w+4) (d+4) (U+4) 0 a e rx]
  rfl

theorem trim_open (g : Game.words M H) {U : M.obj} (n : smallOpen M U k) :
    ∃ V, M.mem V (M.power H) ∧ smallOpen M V k ∧ ∀ x, openCover M U x → openCover M V x := by
  obtain ⟨V,v⟩ := h.separation (.mem 0 1) (fun _ => U) H
  have t : ∀ s, M.mem s V ↔ M.mem s H ∧ M.mem s U := v
  refine ⟨V,(h.power_spec ..).mpr (fun _ e => ((t _).mp e).1),?_,?_⟩
  · intro i ni
    obtain ⟨D,d,z⟩ := n _ ni
    refine ⟨D,?_,z⟩
    rintro x ⟨m,s,l,b,r⟩
    exact d x ⟨m,s,l,((t _).mp b).2,r⟩
  · rintro x ⟨s,l,b,r⟩
    exact ⟨s,l,(t _).mpr ⟨(g _).mpr ⟨⟨_,r.1⟩,r.2.1⟩,b⟩,r⟩
end Brief824.Degree
