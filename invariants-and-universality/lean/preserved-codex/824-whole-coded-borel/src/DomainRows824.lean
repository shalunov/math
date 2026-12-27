import MovingCone824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Syntax
variable {A G : M.obj}

def winningGraph (W E p G : M.obj) :=
  ∀ d q, code M d → code M q → ∀ f, represented M q f →
    (M.atPair G d q ↔ chooses h W E p d f)
def attainable (W E p d : M.obj) :=
  code M d ∧ ∃ f, codedMap M f ∧ chooses h W E p d f

include h
theorem first_row (a : events M A) {r : M.obj} (rr : real M r)
    (e : ∃ i, nat M i ∧ event M (M.app A i) r) :
    ∃ i, nat M i ∧ event M (M.app A i) r ∧ ∀ j, M.mem j i → ¬event M (M.app A j) r := by
  obtain ⟨⟨_,m⟩,v⟩ := a
  let t := push A (push M.omega (push M.empty (push M.one (push M.two fun _ => r))))
  let q := someQ (both (cell 2 1 0) (eventF 3 4 5 6 0 7))
  obtain ⟨U,u⟩ := h.separation q t M.omega
  have b (i) : M.mem i U ↔ nat M i ∧ event M (M.app A i) r := by
    rw [u]
    refine and_congr_right fun ni => ?_
    simp only [q,t,some_ok,both_ok,cell_ok _ h,push,h.cell_app m ni,exists_eq_left']
    exact event_ok h (push (M.app A i) (push i t)) 3 4 5 6 0 7 rfl rfl rfl rfl (v _ ni).1 rr
  obtain ⟨i,n,t'⟩ := e
  obtain ⟨j,a',g⟩ := h.foundation _ (h.ne_empty ((b i).mpr ⟨n,t'⟩))
  obtain ⟨x,y⟩ := (b j).mp a'
  exact ⟨j,x,y,fun l p w => g _ p ((b _).mpr ⟨h.lt_nat x p,w⟩)⟩

theorem attained_iff (e : winningGraph h W E p G) (c : code M d) :
    attainable h W E p d ↔ ∃ q, code M q ∧ M.atPair G d q := by
  constructor
  · rintro ⟨_,f,m,s⟩
    obtain ⟨q,u⟩ := (codedMap_iff _).mp m
    exact ⟨_,u.2.1,(e _ _ c u.2.1 f u).mpr s⟩
  · rintro ⟨q,b,v⟩
    obtain ⟨f,u⟩ := h.read_function b
    exact ⟨c,f,(codedMap_iff _).mpr ⟨_,u⟩,(e _ _ c b _ u).mp v⟩

theorem attainable_sets (e : winningGraph h W E p G) :
    ∃ D d, M.mem d D ∧ ∀ u, M.mem u D ↔ attainable h W E p u := by
  obtain ⟨C,c⟩ := code_domain h
  obtain ⟨D,l⟩ := h.separation (someQ (both (.mem 0 2) (cell 3 1 0))) (push C fun _ => G) C
  have v (u) : M.mem u D ↔ attainable h W E p u := by
    rw [l]
    simp only [some_ok,both_ok,mem_ok,cell_ok _ h,push,c]
    exact ⟨fun ⟨a,b⟩ => (attained_iff h e a).mpr b,fun a => ⟨a.1,(attained_iff h e a.1).mp a⟩⟩
  obtain ⟨d,b,g⟩ := bottom h
  obtain ⟨f,u⟩ := h.read_function b
  exact ⟨_,d,(v _).mpr ⟨b,f,(codedMap_iff _).mpr ⟨d,u⟩,
    fun _ rx z => False.elim (g _ rx z)⟩,v⟩

theorem winning_rows (wo : ∀ D, ∃ L, wellOrder M D L) (e : winningGraph h W E p G)
    (a : events M A) (b : ∀ i, nat M i → attainable h W E p (M.app A i)) :
    ∃ B, events M B ∧ ∀ i, nat M i → ∀ f, represented M (M.app B i) f →
      chooses h W E p (M.app A i) f := by
  obtain ⟨C,c⟩ := code_domain h
  obtain ⟨_,m⟩ := a.1
  let P := fun i U => ∀ q, M.mem q U ↔ M.mem q C ∧ M.atPair G (M.app A i) q
  let t := Formula.all (equiv (.mem 0 1) (both (.mem 0 4) (someQ (both (cell 6 4 0) (cell 7 0 1)))))
  obtain ⟨T,r,u⟩ := h.tabulate (D:=M.omega) (Y:=M.power C) P t (push C (push A fun _ => G))
    (by
      intro i ni U _
      simp only [P,t,all_ok,equiv_ok,mem_ok,both_ok,some_ok,cell_ok _ h,push,h.cell_app m ni,exists_eq_left'])
    (by
      intro i _
      obtain ⟨U,g⟩ := h.separation (cell 1 2 0) (push G fun _ => M.app A i) C
      have d : P i U := by
        intro q
        rw [g,cell_ok _ h]
        rfl
      exact ⟨_,(h.power_spec ..).mpr (fun _ o => ((d _).mp o).1),d,fun _ v =>
        h.ext _ _ fun q => (v q).trans (d q).symm⟩)
  have f : alternatives M T := by
    refine ⟨⟨_,r⟩,?_⟩
    intro i ni
    obtain ⟨q,cq,y⟩ := (attained_iff h e (a.2 _ ni)).mp (b _ ni)
    exact ⟨h.ne_empty ((u i ni q).mpr ⟨(c _).mpr cq,y⟩),
      fun _ d => (c _).mp ((u i ni _).mp d).1⟩
  obtain ⟨B,v,g⟩ := choose_events h f wo
  exact ⟨_,v,fun i ni y ry =>
    (e _ _ (a.2 _ ni) (v.2 _ ni) y ry).mp ((u i ni _).mp (g i ni)).2⟩
end Brief824.Degree
