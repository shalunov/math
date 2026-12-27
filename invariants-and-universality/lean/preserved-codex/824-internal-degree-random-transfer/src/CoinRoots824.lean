import CoinJoins824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def outF (w z o d p x i : Nat) :=
  someQ (both (ReadSyntax.correct (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0)
    (someQ (both (Syntax.index (w+2) (d+2) (i+2) 0) (.mem 0 1))))
def matchesRoot (M : Sets.{u}) (p i q : M.obj) :=
  ∀ x, real M x → (event M q x ↔ eval M p x x i)
variable {p : M.obj}
include h
theorem out_ok (v : Nat → M.obj) (w z o d p x i : Nat) (a : v w = M.omega) (b : v z = M.empty)
    (c : v o = M.one) (e : v d = M.two) (rp : real M (v p)) (rx : real M (v x)) :
    (outF w z o d p x i).holds M.mem v ↔ eval M (v p) (v x) (v x) (v i) := by
  have t := fun V => ReadSyntax.correct_ok h (push V v) (w+1) (z+1) (o+1) (d+1)
    (p+1) (x+1) 0 a b c e rp rx
  have l := fun V u => index_ok h (push u (push V v)) (w+2) (d+2) (i+2) 0 a
  simp only [outF,some_ok,both_ok,t,l,mem_ok,push,e]
  constructor
  · rintro ⟨V,⟨s,r⟩,u,d',m⟩
    exact ⟨V,u,s,d',m,r⟩
  · rintro ⟨V,u,s,d',m,r⟩
    exact ⟨V,⟨s,r⟩,u,d',m⟩

theorem root_table (cp : code M p) :
    ∃ G, ∀ i q, nat M i → code M q → (M.atPair G i q ↔ matchesRoot M p i q) := by
  obtain ⟨C,t⟩ := code_domain h
  let v := push M.omega (push M.empty (push M.one (push M.two fun _ => p)))
  let r := someQ (someQ (both (ord 2 1 0) (.all (.imp (mapGraph 0 4 7)
    (equiv (eventF 4 5 6 7 1 0) (outF 4 5 6 7 8 0 2))))))
  obtain ⟨G,g⟩ := h.separation r v (prodBound M M.omega C)
  refine ⟨G,?_⟩
  intro i q ni cq
  rw [Sets.atPair,g,and_iff_right (bounded_pair h ni ((t _).mpr cq))]
  simp only [r,some_ok,both_ok,ord_ok _ h,push]
  let s := push q (push i (push (M.ordered i q) v))
  have e : (Formula.all (.imp (mapGraph 0 4 7)
      (equiv (eventF 4 5 6 7 1 0) (outF 4 5 6 7 8 0 2)))).holds M.mem s ↔ matchesRoot M p i q := by
    rw [all_ok]
    refine forall_congr' fun x => ?_
    rw [imp_ok,mapGraph_ok h]
    refine imp_congr_right fun rx => ?_
    rw [equiv_ok,event_ok h (push x s) 4 5 6 7 1 0 rfl rfl rfl rfl cq.1 rx,
      out_ok h (push x s) 4 5 6 7 8 0 2 rfl rfl rfl rfl cp.1 rx]
    rfl
  constructor
  · rintro ⟨_,_,b,a⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj b
    exact e.mp a
  · exact fun a => ⟨i,q,rfl,e.mpr a⟩

theorem root_sets (cp : code M p) :
    ∃ T, alternatives M T ∧ ∀ i, nat M i → ∀ q, M.mem q (M.app T i) → matchesRoot M p i q := by
  obtain ⟨C,c⟩ := code_domain h
  obtain ⟨G,g⟩ := root_table h cp
  let P := fun i U => ∀ q, M.mem q U ↔ M.mem q C ∧ M.atPair G i q
  obtain ⟨T,m,e⟩ := h.tabulate (D := M.omega) (Y := M.power C) P
    (.all (equiv (.mem 0 1) (both (.mem 0 4) (cell 5 3 0)))) (push C fun _ => G)
    (by
      intro i _ U _
      simp only [all_ok,equiv_ok,mem_ok,both_ok,cell_ok _ h,push,P]) (by
      intro i _
      obtain ⟨U,r⟩ := h.separation (cell 1 2 0) (push G fun _ => i) C
      have t : P i U := by
        intro q
        rw [r,cell_ok _ h]
        rfl
      exact ⟨U,(h.power_spec ..).mpr (fun _ a => ((t _).mp a).1),t,
        fun _ u => h.ext _ _ fun y => (u y).trans (t y).symm⟩)
  refine ⟨T,⟨⟨_,m⟩,?_⟩,?_⟩
  · intro i ni
    obtain ⟨q,cq,r⟩ := as_event h (P := fun x => eval M p x x i)
      (at_fixed h (given h cp) ⟨i,ni⟩) (fun _ _ => Iff.rfl)
    exact ⟨h.ne_empty ((e _ ni q).mpr ⟨(c _).mpr cq,(g _ _ ni cq).mpr r⟩),
      fun _ b => (c _).mp ((e _ ni _).mp b).1⟩
  · intro i ni q b
    obtain ⟨a,d⟩ := (e _ ni _).mp b
    exact (g _ _ ni ((c _).mp a)).mp d

theorem separate_outputs (d : ∀ D, ∃ E, wellOrder M D E) (cp : code M p) :
    ∃ A, events M A ∧ ∀ i, nat M i → matchesRoot M p i (M.app A i) := by
  obtain ⟨T,a,t⟩ := root_sets h cp
  obtain ⟨A,r,e⟩ := choose_events h a d
  exact ⟨A,r,fun _ ni => t _ ni _ (e _ ni)⟩
end Brief824.Degree
