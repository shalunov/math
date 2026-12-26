import IU1643Iteration

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

variable {D : Book} {c : Cut} {p q : P}

theorem read_mono {N : Name} {n m : ℕ} (h : Read (Ext D c) N n p m)
    (hq : Ext D c q p) : Read (Ext D c) N n q m := by
  obtain ⟨r,hr,hpr⟩ := h
  exact ⟨r, hr, trans hq hpr⟩

theorem decide_many (D : Book) (c : Cut) (p : P) (n : ℕ) (s : Finset I) :
    ∃ q B, Ext D c q p ∧ ∀ a ∈ s, Valid (Ext D c) (D a) →
        ∃ m, Read (Ext D c) (D a) n q m ∧ m ≤ B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,0,refl .., by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q,B,hq,h⟩ := ih
    by_cases v : Valid (Ext D c) (D a)
    · obtain ⟨r,m,hr,hm⟩ := v.1 q n
      refine ⟨r,max m B,trans hr hq, ?_⟩
      intro b hb vb
      rcases Finset.mem_insert.mp hb with rfl|ht
      · exact ⟨m, hm, le_max_left ..⟩
      obtain ⟨l,hl,e⟩ := h b ht vb
      exact ⟨l,read_mono hl hr,e.trans (le_max_right ..)⟩
    · refine ⟨q,B,hq, ?_⟩
      intro b hb vb
      rcases Finset.mem_insert.mp hb with rfl|ht
      · exact False.elim (v vb)
      exact h b ht vb

theorem splice (p q : P) (i : I) (x : Cell) :
    ∃ r : P, (∀ j, j < i → r j = q j) ∧ r i = x ∧ ∀ j, i < j → r j = p j := by
  let f (j : I) := if j < i then q j else if j = i then x else p j
  have h (j : I) (hj : f j ≠ 0) : j ∈ insert i (q.support ∪ p.support) := by
    rcases lt_trichotomy j i with l | rfl | g
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finsupp.mem_support_iff.mpr (by simpa [f,l] using hj)))
    · exact Finset.mem_insert_self .. 
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finsupp.mem_support_iff.mpr (by simpa [f,g.not_gt,g.ne'] using hj)))
  refine ⟨Finsupp.onFinset _ f h, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · simp [f,hj]
  · simp [f]
  · simp [f,hj.not_gt,hj.ne']

theorem longer (D : Book) (p : P) (i : I) :
    ∃ q, Ext D ⊤ q p ∧ (p i).stem.length < (q i).stem.length := by
  obtain ⟨q,B,hq,h⟩ := decide_many D i p (p i).stem.length (p i).guards
  obtain ⟨r,e,u,v⟩ := splice p q i ⟨(p i).stem ++ [B],(p i).guards⟩
  have hr : Ext D i r q := same fun j hj => e j (WithTop.coe_lt_coe.mp hj)
  refine ⟨r,refine_at (trans hr hq) ?_ v, by simp [u]⟩
  rw [u]
  refine ⟨Finset.Subset.refl _, by simp, fun n hn => ?_, ?_⟩
  · simp only [atN,List.getElem?_append_left hn]
  intro a ha va n lo hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  have en : n = (p i).stem.length := by omega
  subst n
  obtain ⟨m,hm,hB⟩ := h a ha va
  exact ⟨m,read_mono hm hr,by simpa [atN,List.getElem?_concat_length] using hB⟩

def Digit (i : I) (n : ℕ) (p : P) (m : ℕ) :=
  n < (p i).stem.length ∧ atN (p i).stem n = m

def Total (D : Book) {X Y : Type} (f : X → P → Y → Prop) :=
  (∀ p x, ∃ q y, Ext D ⊤ q p ∧ f x q y) ∧
  (∀ x p y z, f x p y → f x p z → y = z) ∧
  (∀ x p q y, f x p y → Ext D ⊤ q p → f x q y)

theorem generic_real (D : Book) (i : I) : Total D (Digit i) := by
  refine ⟨fun p n => ?_, fun _ _ _ _ a b => a.2.symm.trans b.2, ?_⟩
  · induction n with
    | zero =>
      obtain ⟨q,hq,eq⟩ := longer D p i
      exact ⟨q,_,hq,(Nat.zero_le _).trans_lt eq,rfl⟩
    | succ n ih =>
      obtain ⟨q,_,hq,g,_⟩ := ih
      obtain ⟨r,hr,e⟩ := longer D q i
      exact ⟨r,_,trans hr hq,lt_of_le_of_lt (Nat.succ_le_of_lt g) e,rfl⟩
  · intro n p q y a b
    obtain ⟨_,e,u,_⟩ := ext_iff.mp b i (WithTop.coe_lt_top i)
    exact ⟨a.1.trans_le e,(u n a.1).trans a.2⟩

end
end InvariantsUniversality.FixedMoving.Iteration
