import GameRanks824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

/-- Untagged functions on initial segments of the internal natural numbers. -/
def words (M : Sets.{u}) (H : M.obj) :=
  ∀ t, M.mem t H ↔ ∃ n : O M, M.Map t n.val M.two

def strategy (M : Sets.{u}) (S : M.obj) :=
  ∃ H, words M H ∧ M.Map S H M.two

def obeys (M : Sets.{u}) (E S x : M.obj) (side : Bool) :=
  ∀ n, owner M E side n → ∀ t, M.Map t n.val M.two → Word.begins M x n.val t →
    M.app S t = M.app x n.val

variable {n m k : O M} {W x t : M.obj}
include h
theorem finite_domain : ∃ H, words M H := by
  obtain ⟨H,u⟩ := h.separation (someQ (both (.mem 0 2) (mapGraph 1 0 3)))
    (push M.omega fun _ => M.two) (M.power (M.power (M.power M.omega)))
  refine ⟨H,?_⟩
  intro t
  rw [u]
  simp only [some_ok,both_ok,mem_ok,mapGraph_ok h,push]
  constructor
  · rintro ⟨_,n,a,b⟩
    exact ⟨⟨n,a⟩,b⟩
  · rintro ⟨n,mt⟩
    refine ⟨(h.power_spec ..).mpr ?_,_,n.property,mt⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := mt.1 e he
    exact h.ordered_in (h.lt_nat n.property hi) (h.lt_nat (two h).property (mt.2 _ hi).1)

theorem length_unique (u : M.Map t n.val M.two) (v : M.Map t m.val M.two) : n = m := by
  refine Subtype.ext (h.ext _ _ ?_)
  intro i
  exact ⟨fun e => (h.fmap v (u.2 i e).2).1,fun e => (h.fmap u (v.2 i e).2).1⟩

theorem initial (rx : real M x) (n : O M) :
    ∃ t, M.Map t n.val M.two ∧ Word.begins M x n.val t :=
  h.tabulate (D := n.val) (Y := M.two) (fun j y => M.app x j = y) (cell 3 2 0) (fun _ => x)
    (fun j jn y t => by rw [cell_ok _ h]; exact h.cell_app rx (h.lt_nat n.property jn) y)
    (fun j jn => ⟨_,(rx.2 _ (h.lt_nat n.property jn)).1,rfl,fun _ a => a.symm⟩)

theorem continuation (mt : M.Map t n.val M.two) : ∃ x, real M x ∧ Word.begins M x n.val t := by
  obtain ⟨x,rx,g⟩ := h.characteristic (cell 1 0 2) (push t fun _ => M.one)
  refine ⟨x,rx,?_⟩
  intro i u
  have ni := h.lt_nat n.property u
  refine h.bit_present (rx.2 _ ni).1 (mt.2 _ u).1 ?_
  rw [g _ ni,cell_ok _ h]
  exact h.cell_app mt u _

omit h in
theorem history_of_initial (u : Word.begins M x n.val t) :
    hist M W x n.val k.val ↔ hist M W t n.val k.val := by
  have e : ∀ i, Run.pattern M W n.val i x ↔ Run.pattern M W n.val i t := by
    intro i
    refine forall_congr' fun j => imp_congr_right fun b => ?_
    rw [u j b]
  exact and_congr (e _) (forall_congr' fun i => imp_congr Iff.rfl (not_congr (e i)))

theorem word_history (w : works M W) (mt : M.Map t n.val M.two) :
    ∃ k : O M, hist M W t n.val k.val := by
  obtain ⟨x,rx,u⟩ := continuation h (n := n) mt
  obtain ⟨k,q⟩ := hist_exists h w rx n
  exact ⟨k,(history_of_initial (n := n) (k := k) u).mp q⟩
end Brief824.Game
