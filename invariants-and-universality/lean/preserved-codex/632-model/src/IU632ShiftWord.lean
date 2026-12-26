import IU632Bound
import IU632Orbit

/-! A canonical sequence of nested recurrent words, invariant under
moving the start of either input by an arbitrary internal offset. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Shift
open Classical
universe u
variable {M : Model.{u}} {x y : Real M} {n w j i a b r s : N M}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Aligned (x y : Real M) (r s : N M) := ∀ i, bit x (plus r i) = bit y (plus s i)

theorem Aligned.symm (h : Aligned x y r s) : Aligned y x s r := fun i => (h i).symm

theorem Aligned.move (h : Aligned x y r s) (j : N M) :
    Aligned x y (plus r j) (plus s j) := by
  intro i
  rw [plusAssoc,plusAssoc]
  exact h _

theorem delta (h : r ≤ j) : ∃ i, j = plus r i := by
  rcases split_sum r (S j) j (tll (next j) (leQ _ _)) with e|⟨i,_,eq⟩
  · exact (nlt h e).elim
  · exact ⟨i,eq⟩

theorem add_cancel_le (h : plus r i ≤ plus r j) : i ≤ j :=
  (total _ _).resolve_right (fun t => nlt h (strictR r t))

def Occurs (x : Real M) (n w j : N M) :=
  ∀ i, i < n → bit x (plus j i) = look w i

def Recurrent (x : Real M) (n w : N M) := ∀ k, ∃ j, k ≤ j ∧ Occurs x n w j

def appendBit (n w a : N M) :=
  tab (S n) (fun i => if i = n then a else look w i)

/-- Prefer 0 exactly when that longer word still occurs arbitrarily late. -/
def growWord (x : Real M) (n w : N M) :=
  if Recurrent x (S n) (appendBit n w 0) then appendBit n w 0 else appendBit n w 1

def wordsOf (x : Real M) := iter 0 (growWord x)

section Formula
variable {Γ : Type u} {A : Ctx M Γ} {f : Γ → Real M} {m p t : Γ → N M}

theorem numBit (hf : RV A f) (hm : Num A m) :
    Num A (fun u => bit (f u) (m u)) := hf.bit.call hm

theorem d_occurs (hf : RV A f) (hm : Num A m) (hp : Num A p) (ht : Num A t) :
    D A (fun u => Occurs (f u) (m u) (p u) (t u)) := by
  unfold Occurs
  apply D.allN
  apply D.imp; · fd
  exact Num.eq (numBit hf.up (ht.up.add (Num.norm (V.last _)))) (hp.up.look (Num.norm (V.last _)))

theorem d_recurrent (hf : RV A f) (hm : Num A m) (hp : Num A p) :
    D A (fun u => Recurrent (f u) (m u) (p u)) := by
  unfold Recurrent
  apply D.allN
  apply D.exN
  apply D.and; · fd
  exact d_occurs hf.up.up hm.up.up hp.up.up (Num.norm (V.last _))

theorem numAppend (hm : Num A m) (hp : Num A p) (ht : Num A t) :
    Num A (fun u => appendBit (m u) (p u) (t u)) :=
  hm.s.tab (Num.cond ((Num.norm (V.last _)).eq hm.up) ht.up (hp.up.look (Num.norm (V.last _))))

theorem numGrow (hf : RV A f) (hm : Num A m) (hp : Num A p) :
    Num A (fun u => growWord (f u) (m u) (p u)) :=
  Num.cond (d_recurrent hf hm.s (numAppend hm hp (Num.const _)))
    (numAppend hm hp (Num.const _)) (numAppend hm hp (Num.const _))

theorem fnWords (hf : RV A f) : FnV A (fun u => wordsOf (f u)) :=
  Num.iter (A:=A.up) (s:=fun u => growWord (f u.1)) (Num.const _) (Num.norm (V.last _))
    (numGrow hf.up.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

end Formula

theorem insideWords (x : Real M) : Inside (wordsOf x) :=
  (fnWords (A:=base M) (RV.const x)).internal M.empty

theorem grow_step (x : Real M) : Step (growWord x) := fun h k => numGrow (RV.const x) h k

theorem word_next (x : Real M) (n : N M) :
    wordsOf x (S n) = growWord x n (wordsOf x n) := iter_succ _ (grow_step x) n

theorem occ_append : Occurs x (S n) (appendBit n w a) j ↔
    Occurs x n w j ∧ bit x (plus j n) = a := by
  have d : Inside (fun i => if i = n then a else look w i) := graph_exists (by fw)
  have rd (i) (h : i < S n) :
      look (appendBit n w a) i = if i = n then a else look w i := look_tab d h
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · rw [h i (trans hi (next _)),rd _ (trans hi (next _)),ite_eq_right (ne_of_lt hi)]
    · rw [h n (next n),rd _ (next _),ite_eq_left rfl]
  · rintro ⟨h,e⟩ i hi
    rw [rd _ hi]
    rcases ltS.mp hi with rfl|t
    · rwa [ite_eq_left rfl]
    · rw [ite_eq_right (ne_of_lt t),h i t]

theorem recurrent_step (h : Recurrent x n w) : Recurrent x (S n) (growWord x n w) := by
  unfold growWord
  split
  next h0 => exact h0
  next h0 =>
    intro k
    apply Classical.byContradiction
    intro h1
    apply h0
    intro t
    obtain ⟨j,hj,d⟩ := h (plus t k)
    rcases bit_cases x (plus j n) with e|e
    · exact ⟨j,ll (leP _ _) hj,occ_append.mpr ⟨d,e⟩⟩
    · exact (h1 ⟨j,ll (leQ _ _) hj,occ_append.mpr ⟨d,e⟩⟩).elim

theorem recurrent (x : Real M) (n : N M) : Recurrent x n (wordsOf x n) := by
  apply D.ind (r:=fun i => Recurrent x i (wordsOf x i)) _ _ _ n
  · exact d_recurrent (.const _) (Num.norm (V.root _))
      ((FnV.fixed (insideWords x)).call (Num.norm (V.root _)))
  · exact fun k => ⟨k,refl _,fun i hi => (lt0 i hi).elim⟩
  · intro i hi; rw [word_next]; exact recurrent_step hi

theorem occ_down (h : i ≤ n) (d : Occurs x n (wordsOf x n) j) :
    Occurs x i (wordsOf x i) j := by
  apply D.ind (r:=fun k => i ≤ k → Occurs x k (wordsOf x k) j →
    Occurs x i (wordsOf x i) j) _ _ _ n h d
  · unfold Occurs; rw [← (insideWords x).graph.fun_eq,← (bitIn x).graph.fun_eq]; fw
  · intro e
    rw [anti e (zle _)]
    exact id
  · intro k ih e hk
    rcases e with eq|lt
    · rwa [eq]
    apply ih (ltS.mp lt)
    rw [word_next,growWord] at hk
    split at hk <;> exact (occ_append.mp hk).1

theorem Aligned.occurs (g : Aligned x y r s) (n w : N M) :
    Occurs x n w r ↔ Occurs y n w s :=
  ⟨fun d i hi => (g i).symm.trans (d i hi),fun d i hi => (g i).trans (d i hi)⟩

theorem Aligned.recur (g : Aligned x y r s) (h : Recurrent x n w) : Recurrent y n w := by
  intro k
  obtain ⟨j,hj,u⟩ := h (plus r k)
  obtain ⟨i,rfl⟩ := delta (ll (leP _ _) hj)
  exact ⟨_,ll (add_cancel_le hj) (leQ _ _),((g.move i).occurs n w).mp u⟩

theorem Aligned.words (g : Aligned x y r s) : wordsOf x = wordsOf y := by
  have e : growWord x = growWord y := by
    funext n w
    unfold growWord
    have t : Recurrent x (S n) (appendBit n w 0) ↔ Recurrent y (S n) (appendBit n w 0) :=
      ⟨g.recur,g.symm.recur⟩
    rw [t]
  unfold wordsOf
  rw [e]

end InvariantsUniversality.Chapter6.InternalJ.Shift
