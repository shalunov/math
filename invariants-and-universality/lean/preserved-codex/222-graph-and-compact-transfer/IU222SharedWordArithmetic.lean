import IU823WordsFO
import IU222SharedNatGraph
import IU222CompactPrefixTransfer

/-! Exact word arithmetic, the shared mark code, and closed-hit transfer
from the actual common-omega embedding. No L[p] input is asserted. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.SharedNatGraph.Embed
universe u
variable {I O : Model.{u}} (e : Embed I O)
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 7400

theorem nat_pick (b : N I) {P : N I → Prop} {Q : N O → Prop}
    (h : ∀ i, Q (e.nat i) ↔ P i) : e.nat (pick b P) = pick (e.nat b) Q := by
  rcases (pick_iff b P _).mp rfl with ⟨a,u⟩|⟨d,v⟩
  · apply (pick_iff _ _ _).mpr
    refine .inl ⟨(h _).mpr a,fun j c => ?_⟩
    obtain ⟨i,rfl⟩ := e.nat_onto j
    exact congrArg e.nat (u _ ((h _).mp c))
  · apply (pick_iff _ _ _).mpr
    refine .inr ⟨congrArg e.nat d,?_⟩
    rintro ⟨j,c,t⟩
    obtain ⟨i,rfl⟩ := e.nat_onto j
    exact v ⟨i,(h _).mp c,fun k b => e.nat_injective (t _ ((h _).mpr b))⟩

theorem nat_plus (i j : N I) : e.nat (plus i j) = plus (e.nat i) (e.nat j) :=
  e.nat_iter i j stS (fun _ v => e.nat_succ v)

theorem nat_pred (i : N I) : e.nat (pred i) = pred (e.nat i) := by
  unfold pred
  exact (e.nat_iter 0 i (fun a _ => a) (fun _ _ => rfl)).trans (by rw [e.nat_zero])

theorem nat_tri (i : N I) : e.nat (tri i) = tri (e.nat i) := by
  unfold tri
  exact (e.nat_iter 0 i (t:=fun k x => plus x (S k)) stT (fun a v => by rw [e.nat_plus,e.nat_succ])).trans (by rw [e.nat_zero])

theorem nat_cp (i j : N I) : e.nat (cp i j) = cp (e.nat i) (e.nat j) := by
  simp only [cp,e.nat_plus,e.nat_tri]

theorem nat_lo (v : N I) : e.nat (lo v) = lo (e.nat v) := by
  unfold lo
  have tr (i : N I) : (∃ b, cp (e.nat i) b = e.nat v) ↔ ∃ b, cp i b = v := by
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨q,rfl⟩ := e.nat_onto t
      exact ⟨q,e.nat_injective ((e.nat_cp _ _).trans h)⟩
    · rintro ⟨q,rfl⟩
      exact ⟨e.nat q,(e.nat_cp _ _).symm⟩
  exact (e.nat_pick 0 tr).trans (by rw [e.nat_zero])

theorem nat_hi (v : N I) : e.nat (hi v) = hi (e.nat v) := by
  unfold hi
  have tr (i : N I) : (∃ a, cp a (e.nat i) = e.nat v) ↔ ∃ a, cp a i = v := by
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨q,rfl⟩ := e.nat_onto t
      exact ⟨q,e.nat_injective ((e.nat_cp _ _).trans h)⟩
    · rintro ⟨q,rfl⟩
      exact ⟨e.nat q,(e.nat_cp _ _).symm⟩
  exact (e.nat_pick 0 tr).trans (by rw [e.nat_zero])

theorem nat_pop (v i : N I) : e.nat (pop v i) = pop (e.nat v) (e.nat i) := by
  unfold pop
  exact e.nat_iter v i (fun _ a => a.hi) (fun _ z => e.nat_hi z)

theorem nat_cut (v i : N I) : e.nat (cut v i) = cut (e.nat v) (e.nat i) :=
  e.nat_iter v i psStep (fun _ z => e.nat_pred z)

theorem nat_look (v i : N I) : e.nat (look v i) = look (e.nat v) (e.nat i) := by
  simp only [look,e.nat_lo,e.nat_pop,e.nat_hi,e.nat_cut,e.nat_pred]

theorem nat_bool (i : N I) : e.nat (bool i) = bool (e.nat i) := by
  unfold IU823FO.bool
  by_cases u : i = 0
  · rw [ite_eq_left u,e.nat_zero,ite_eq_left ((congrArg e.nat u).trans e.nat_zero)]
  · have k : e.nat i ≠ 0 := fun r => u (e.nat_injective (r.trans e.nat_zero.symm))
    rw [ite_eq_right u,ite_eq_right k,e.nat_one]

theorem mark_iff (W : Real I) (j w : N I) :
    Mark (e.real W) (e.nat j) (e.nat w) ↔ Mark W j w := by
  change O.mem (cp (e.nat j) (e.nat w)).v (e.inc W.v) ↔ I.mem (cp j w).v W.v
  rw [← e.nat_cp]
  exact e.mem_iff _ _

/-- The exact finite-screen consumer's premises are derived from the actual
membership chart and one original marked real, without changing the graph. -/
def wordNumberLink (W : Real I) : IU222FO.DigitPredictor.WordNumberLink I O W (e.real W) where
  forward := e.nat
  back := fun i => (e.nat_onto i).choose
  left_inv := fun i => e.nat_injective (e.nat_onto (e.nat i)).choose_spec
  right_inv := fun i => (e.nat_onto i).choose_spec
  lt_iff := e.nat_lt_iff
  add := e.nat_plus
  len := e.nat_lo
  letter := fun w i => (e.nat_bool (look w i)).trans (congrArg IU823FO.bool (e.nat_look w i))
  mark := e.mark_iff W

theorem closedHit_iff (W : Real I) (j w : N I) :
    IU222FO.DigitPredictor.ClosedHit (e.real W) (e.nat j) (e.nat w) ↔
      IU222FO.DigitPredictor.ClosedHit W j w :=
  (e.wordNumberLink W).closedHit_iff j w

end IU222FO.SharedNatGraph.Embed
