import DomainGraphPay824

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410
namespace Brief824.Degree.DomainGraph
open Syntax Indexed UnionCode Game
universe u
variable {M : Sets.{u}} (h : ZF M)
variable (v : Nat → M.obj)

def followsF (w z o W E s x : Nat) : Formula :=
  .all (.all (.all (.all (
    .imp (Syntax.index (w+4) 3 2 1) (
    .imp (Syntax.index (w+4) (o+4) 1 0) (
    .imp (equiv (.mem 3 (E+4)) (cell (s+4) (z+4) (o+4))) (
    .imp (minimalF (W+4) (x+4) 3 2 (o+4))
      (equiv (cell (s+4) 0 (o+4)) (cell (x+4) 3 (o+4))))))))))

include h
theorem history_ok (W x n k o : Nat)
    (rx : real M (v x)) (nn : nat M (v n)) (e : v o = M.one) :
    (minimalF W x n k o).holds M.mem v ↔ hist M (v W) (v x) (v n) (v k) := by
  have r : ∀ l, (∀ i, M.mem i (v n) → (M.atPair (v W) l i ↔ M.atPair (v x) i M.one)) ↔
      Run.pattern M (v W) (v n) l (v x) :=
    fun _ => forall_congr' fun i => imp_congr_right fun b =>
      iff_congr Iff.rfl (h.cell_app rx (h.lt_nat nn b) _)
  simp only [minimalF,histF,both_ok,all_ok,imp_ok,neg_ok,mem_ok,equiv_ok,cell_ok _ h,push,e]
  exact and_congr (r _) (forall_congr' fun l => imp_congr Iff.rfl (not_congr (r l)))

theorem follows_ok (w z o W E s x : Nat) (a : v w = M.omega) (b : v z = M.empty)
    (c : v o = M.one) (rs : real M (v s)) (rx : real M (v x)) {side : Bool}
    (sel : onBit M (v s) (zero h) ↔ side = true) :
    (followsF w z o W E s x).holds M.mem v ↔ follows h (v W) (v E) (v s) (v x) side := by
  have g (n k l i : M.obj) := index_ok h (push i (push l (push k (push n v)))) (w+4) 3 2 1 a
  have t (n k l i : M.obj) := index_ok h (push i (push l (push k (push n v)))) (w+4) (o+4) 1 0 a
  have y (n k l i : M.obj) (nn : nat M n) :=
    history_ok h (push i (push l (push k (push n v)))) (W+4) (x+4) 3 2 (o+4) rx nn c
  have e : M.atPair (v s) M.empty M.one ↔ side = true :=
    (h.cell_app rs h.zero_nat M.one).trans sel
  simp only [followsF,all_ok,imp_ok,g,t,equiv_ok,mem_ok,cell_ok _ h,push,b,c,e]
  constructor
  · intro f n own k hist
    let l := pair h n k
    let i := slot h n k
    have m := f _ _ _ _ (Indexed.index h n k) (Indexed.index h (one h) l)
      own ((y _ _ l.val i.val n.property).mpr hist)
    exact (h.cell_app rs i.property _).symm.trans (m.trans (h.cell_app rx n.property _))
  · intro f n k l i a' b' own m
    let n' : O M := ⟨n,a'.1⟩
    let k' : O M := ⟨k,a'.2.1⟩
    have r := f n' own k' ((y n k l i a'.1).mp m)
    have d := Address.index_unique h a' (Indexed.index h n' k')
    rw [d] at b'
    have u := Address.index_unique h b' (Indexed.index h (one h) (pair h n' k'))
    rw [u]
    exact (h.cell_app rs (slot h n' k').property _).trans
      (r.trans (h.cell_app rx a'.1 _).symm)

end Brief824.Degree.DomainGraph
