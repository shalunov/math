import IU11121InternalProduct
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

theorem next_val (a : N V) : (a+1).val = V.succ a.val := by
  have h : UnionOf V.toSets a.val (V.singleton a.val) (V.succ a.val) := fun z =>
    (V.mem_succ _ _).trans (or_congr Iff.rfl (Forcing.singleton_iff V.laws _ _).symm)
  have d : Disjoint V.toSets a.val (V.singleton a.val) :=
    fun z m l => not_self V _ (((Forcing.singleton_iff V.laws _ _).mp l) ▸ m)
  have t := sum_count a.finite (fin_single V a.val) d h
  let n : N V := ⟨V.succ a.val,V.laws.infinity.1.2 _ a.num⟩
  rw [singleton_count, number_val] at t
  exact congrArg N.val (t.symm.trans (number_val n))

theorem step_le : A+1 ≤ B ↔ A < B := by
  rw [N.sub,next_val,N.lt]
  constructor
  · exact fun h => h _ ((V.mem_succ _ _).mpr (.inr rfl))
  · intro m z hz
    exact ((V.mem_succ _ _).mp hz).elim (fun r => (num_card V B.num).1.1 _ m _ r) (fun e => e.symm ▸ m)

theorem next_pos (a : N V) : 0 < a+1 := (N.nonneg _).trans_lt (plus_incr _ N.one_pos)

theorem ge_one (h : 0 < A) : 1 ≤ A := by simpa using (step_le.mpr h)

def Grid (V : ZFCModel.{0}) (x m n : V.obj) :=
  V.mem n V.omega ∧ (n = V.empty ∨ V.mem (V.ordered n m) x) ∧ ¬V.mem (V.ordered (V.succ n) m) x

theorem dGrid (V : ZFCModel.{0}) (x m n : Nat) :
    V.D (fun z => Grid V (z x) (z m) (z n)) := by
  unfold Grid
  treeCode V; exact 0

theorem grid_exists (cx : Cut V.toSets x) (hm : 0 < M) : ∃ a : N V, Grid V x M.val a.val := by
  by_contra no
  have base := V.induct (push x (V.env M.val)) (fun z =>
    z 0 = V.empty ∨ V.mem (V.ordered (z 0) (z 2)) (z 1)) (by treeCode V; exact 0)
  have all : ∀ n, V.mem n V.omega → n = V.empty ∨ V.mem (V.ordered n M.val) x := by
    apply base
    · exact .inl rfl
    intro n hn h
    exact .inr (Classical.byContradiction fun k => no ⟨⟨n,hn⟩,hn,h,k⟩)
  obtain ⟨p,hp,neg⟩ := cx.1
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos hp
  have l : a*M < (a*M+1)*b :=
    (plus_incr _ N.one_pos).trans_le (by simpa using mul_le_mul_of_nonneg_left (ge_one bp) (N.nonneg (a*M+1)))
  exact neg (cx.2.2 _ _ hp ((all _ (a*M+1).num).resolve_left (N.pos.mp (next_pos _)))
    ((frac_lt bp hm).mpr l))

def idx (V : ZFCModel.{0}) (x : V.obj) (M : N V) : N V := by
  classical
  exact if h : ∃ a : N V, Grid V x M.val a.val then h.choose else 0

theorem idx_spec (cx : Cut V.toSets x) (hm : 0 < M) : Grid V x M.val (idx V x M).val := by
  unfold idx
  rw [dite_eq_left (grid_exists cx hm)]
  exact (grid_exists cx hm).choose_spec

theorem shifted_bound (h : A ≤ B+C) (l : B+D ≤ E) : A+D ≤ E+C := by
  grind

end
end IU11121.ProductSpace

