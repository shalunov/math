import CoverSyntax824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

def leF (w z o d p q : Nat) : Formula :=
  .all (.imp (.mem 0 (w+1)) (someQ (both (openF (w+2) (d+2) 0 1)
    (.all (.imp (mapGraph 0 (w+3) (d+3))
      (.imp (both (eventF (w+3) (z+3) (o+3) (d+3) (p+3) 0)
        (neg (eventF (w+3) (z+3) (o+3) (d+3) (q+3) 0)))
        (coversF (w+3) (d+3) 1 0)))))))
def orderGraph (M : Sets.{u}) (G : M.obj) :=
  ∀ p q, M.atPair G p q ↔ code M p ∧ code M q ∧ aeLe M (event M p) (event M q)
def value (M : Sets.{u}) (p V : M.obj) :=
  ∀ q, M.mem q V ↔ code M q ∧ aeEq M (event M p) (event M q)
include h
theorem le_ok (v : Nat → M.obj) (w z o d p q : Nat)
    (a : v w = M.omega) (b : v z = M.empty) (c : v o = M.one) (e : v d = M.two)
    (rp : real M (v p)) (rq : real M (v q)) :
    (leF w z o d p q).holds M.mem v ↔ aeLe M (event M (v p)) (event M (v q)) := by
  rw [leF,all_ok]
  refine forall_congr' fun k => ?_
  rw [imp_ok,mem_ok]
  change (M.mem k (v w) → _) ↔ _
  rw [a]
  refine imp_congr_right fun _ => ?_
  rw [some_ok]
  refine exists_congr fun U => ?_
  have g := open_ok h (push U (push k v)) (w+2) (d+2) 0 1 a e
  rw [both_ok,g,all_ok]
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  let s := push x (push U (push k v))
  simp only [imp_ok,mapGraph_ok h,push,a,e]
  refine imp_congr_right fun rx => ?_
  rw [both_ok,neg_ok,event_ok h s (w+3) (z+3) (o+3) (d+3) (p+3) 0 a b c e rp rx,
    event_ok h s (w+3) (z+3) (o+3) (d+3) (q+3) 0 a b c e rq rx,
    covers_ok h s (w+3) (d+3) 1 0 a e rx]
  rfl

theorem internal_order : ∃ G, orderGraph M G := by
  obtain ⟨C,t⟩ := code_domain h
  let s := push C (push M.omega (push M.empty (push M.one fun _ => M.two)))
  let f := someQ (someQ (both (ord 2 1 0)
    (both (.mem 1 3) (both (.mem 0 3) (leF 4 5 6 7 1 0)))))
  obtain ⟨G,u⟩ := h.separation f s (M.power (M.power C))
  refine ⟨G,?_⟩
  intro p q
  rw [Sets.atPair,u]
  simp only [f,some_ok,both_ok,ord_ok _ h,mem_ok,push,s,t]
  have l := fun (a : code M p) (b : code M q) =>
    le_ok h (push q (push p (push (M.ordered p q) s))) 4 5 6 7 1 0 rfl rfl rfl rfl a.1 b.1
  constructor
  · rintro ⟨_,_,_,e,a,b,v⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact ⟨a,b,(l a b).mp v⟩
  · rintro ⟨a,b,v⟩
    exact ⟨h.ordered_in ((t _).mpr a) ((t _).mpr b),p,q,rfl,a,b,(l a b).mpr v⟩

omit h in
theorem graph_value {p G V : M.obj} (o : orderGraph M G) (cp : code M p) :
    (∀ q, M.mem q V ↔ M.atPair G p q ∧ M.atPair G q p) ↔ value M p V := by
  have e (q) : (M.atPair G p q ∧ M.atPair G q p) ↔ code M q ∧ aeEq M (event M p) (event M q) := by
    rw [o,o]
    exact ⟨fun ⟨⟨_,a,x⟩,_,_,y⟩ => ⟨a,x,y⟩,fun ⟨a,x,y⟩ => ⟨⟨cp,a,x⟩,a,cp,y⟩⟩
  simp only [e,value]

theorem value_exists {p : M.obj} (cp : code M p) : ∃ V, value M p V := by
  obtain ⟨C,t⟩ := code_domain h
  obtain ⟨G,o⟩ := internal_order h
  obtain ⟨V,e⟩ := h.separation (both (cell 1 2 0) (cell 1 0 2)) (push G fun _ => p) C
  refine ⟨V,(graph_value o cp).mp ?_⟩
  intro q
  rw [e,t,both_ok,cell_ok _ h,cell_ok _ h]
  exact ⟨And.right,fun u => ⟨((o p q).mp u.1).2.1,u⟩⟩
end Brief824.Degree
