import AlgAssembler824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {n x y D J : M.obj}

def affine (M : Sets.{u}) (twice : Bool) (D : M.obj) :=
  regVec M D ∧ M.app D M.empty = M.empty ∧
    ∀ n, nat M n → M.app D (M.succ n) =
      if twice then M.succ (M.succ (M.app D n)) else M.succ (M.app D n)

include h
theorem affine_step (twice : Bool) :
    ∃ J, regVec M J ∧ ∀ n, nat M n → M.app J n = if twice then M.succ (M.succ n) else M.succ n := by
  cases twice
  · exact h.tabulate (D := M.omega) (Y := M.omega) (fun i j => j = M.succ i)
      (Path.F.inc 2 0) (fun _ => M.empty) (fun _ _ _ _ => Path.F.inc_ok h ..)
      (fun _ ni => ⟨_,h.succ_nat ni,rfl,fun _ e => e⟩)
  · exact h.tabulate (D := M.omega) (Y := M.omega) (fun i j => j = M.succ (M.succ i))
      (Run.F.inc 2 (Path.F.inc 0 1)) (fun _ => M.empty)
      (fun _ _ _ _ => (Run.F.inc_ok h ..).trans (Path.F.inc_ok h ..))
      (fun _ ni => ⟨_,h.succ_nat (h.succ_nat ni),rfl,fun _ e => e⟩)

theorem affine_exists (twice : Bool) : ∃ D, affine M twice D := by
  obtain ⟨J,m,e⟩ := affine_step h twice
  obtain ⟨D,m',z,g⟩ := orbit_exists h m
  exact ⟨D,m',z,fun n nn => (g n nn).trans (e _ (m'.2 n nn).1)⟩

/-- Two counters suffice to project either half of an interleaved real, with no
assumption of standard input or running time. The zero offset, unit stride program
also implements the identity reduction. -/
theorem subsample (twice offset : Bool) (ry : real M y) (ad : affine M twice D)
    (e : ∀ n, nat M n → M.app x n =
      M.app y (if offset then M.succ (M.app D n) else M.app D n)) :
    tle M x y := by
  let op : Nat → Nat := fun i => match i with | 0 => 1 | 4 => 2 | _ => 0
  let reg : Nat → Nat := fun i => match i with | 0 | 5 => 0 | _ => 1
  let yes : Nat → Nat := fun i => match i with
    | 0 => if offset then 3 else 4
    | 1 => if twice then 2 else 0
    | 2 => 0
    | 3 => 4
    | 4 => 5
    | _ => 6
  let no : Nat → Nat := fun i => match i with | 0 => 1 | _ => 6
  obtain ⟨q,p,z,w⟩ := fixed_program h op reg yes no 6
  refine ⟨q.len,q.op,q.reg,q.yes,q.no,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,?_⟩
  intro n nn
  obtain ⟨J,m,g⟩ := affine_step h twice
  have o : orbit M D J := ⟨ad.1,ad.2.1,fun i ni =>
    (ad.2.2 i ni).trans (g _ (ad.1.2 _ ni).1).symm⟩
  have d : reached q y n M.empty M.empty (M.app D n) := by
    refine consume h p ry m o nn ?_
    intro a b na nb u
    have u' := read_take h (w 0 (by decide)) na u
    rw [g _ nb]
    cases twice
    · exact read_inc h (w 1 (by decide)) u'
    · exact read_inc h (w 2 (by decide)) (read_inc h (w 1 (by decide)) u')
  refine read_bit h (w 4 (by decide)) (w 5 (by decide)) ry ?_ z (e _ nn)
  cases offset
  · exact read_dec h (w 0 (by decide)) d
  · exact read_inc h (w 3 (by decide)) (read_dec h (w 0 (by decide)) d)

theorem tle_refl (rx : real M x) : tle M x x := by
  obtain ⟨D,m,e⟩ := budget_exists h h.zero_nat
  refine subsample h false false rx (D := D) ⟨m,e⟩ ?_
  have id : ∀ i, nat M i → M.app D i = i := by
    refine inductionNat h _ (cell 1 0 0) (fun _ => D)
      (fun _ t => (cell_ok _ h ..).trans (h.cell_app m t _)) e.1 ?_
    intro i ni k
    rw [e.2 i ni,k]
  intro i ni
  rw [id i ni]
  rfl
end Brief824.Degree
