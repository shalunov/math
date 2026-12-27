import IU883PrefixTails
open IU16410 IU823FO IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883.Causal
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b : Γ → Real M}
variable {x y u v z : Real M} {n m L : N M}

/-- Decode with the distinguished first orientation zero. On an unflagged
symbol the common bit is passed through, and the memory stays fixed. -/
def recover (f b s : N M) := if f = 0 then b else if s = 0 then 0 else bx b (pred s)
def advance (f b s : N M) := if f = 0 then s else S (recover f b s)
def backStep (z : Real M) (i s : N M) := advance (bit z (ev i)) (bit z (S (ev i))) s
def backState (z : Real M) := iter 0 (backStep z)
def headBit (z : Real M) (i : N M) :=
  recover (bit z (ev i)) (bit z (S (ev i))) (backState z i)
def otherBit (z : Real M) (i : N M) := bx (headBit z i) (bit z (ev i))
def rowZero (z : Real M) := tape (headBit z)
def rowOne (z : Real M) := tape (otherBit z)
def Normal (x y : Real M) := ∀ i, Clear x y i → bit x i ≠ bit y i → bit x i = 0

theorem recover_num (f : Num A i) (g : Num A j) (h : Num A k) :
    Num A (fun t => recover (i t) (j t) (k t)) :=
  Num.cond (f.eq (Num.const _)) g
    (Num.cond (h.eq (Num.const _)) (Num.const _) (g.bx h.pred))

theorem advance_num (f : Num A i) (g : Num A j) (h : Num A k) :
    Num A (fun t => advance (i t) (j t) (k t)) :=
  Num.cond (f.eq (Num.const _)) h (recover_num f g h).s

theorem back_num (h : RV A a) (p : Num A i) (s : Num A j) :
    Num A (fun t => backStep (a t) (i t) (j t)) :=
  advance_num (h.bit.call (p.add p)) (h.bit.call (p.add p).s) s

theorem back_step (z : Real M) : Step (backStep z) :=
  fun p s => back_num (RV.const _) p s

theorem back_v (h : RV A a) (p : Num A i) :
    Num A (fun t => backState (a t) (i t)) :=
  Num.iter (s:=fun t => backStep (a t)) (Num.const _) p
    (back_num h.up.up (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem back_initial (z : Real M) : backState z 0 = 0 := iter_zero _ (back_step z)
theorem back_update (z : Real M) (i : N M) :
    backState z (S i) = advance (bit z (ev i)) (bit z (S (ev i))) (backState z i) :=
  iter_succ _ (back_step z) _

theorem head_v (h : RV A a) : FnV A (fun t => headBit (a t)) := by
  have p := Num.norm (V.last A)
  exact recover_num (h.up.bit.call (p.add p)) (h.up.bit.call (p.add p).s) (back_v h.up p)

theorem other_v (h : RV A a) : FnV A (fun t => otherBit (a t)) := by
  have p := Num.norm (V.last A)
  exact ((head_v h).up.call p).bx (h.up.bit.call (p.add p))

theorem row_zero_v (h : RV A a) : RV A (fun t => rowZero (a t)) := (head_v h).tape
theorem row_one_v (h : RV A a) : RV A (fun t => rowOne (a t)) := (other_v h).tape

theorem zero_bit (z : Real M) (i : N M) : bit (rowZero z) i = bool (headBit z i) :=
  ((head_v (RV.const (A:=base M) z)).internal M.empty).bit_tape i
theorem one_bit (z : Real M) (i : N M) : bit (rowOne z) i = bool (otherBit z i) :=
  ((other_v (RV.const (A:=base M) z)).internal M.empty).bit_tape i

theorem pick_normal (x y : Real M) : Normal x y ∨ Normal y x := by
  by_cases h : ∃ i, bit x i ≠ bit y i
  · obtain ⟨j,k,t⟩ := Machine.least (P:=fun i => bit x i ≠ bit y i) (by histFO) h
    have unique (i) (c : Clear x y i) (g : bit x i ≠ bit y i) : i = j :=
      Machine.Smallest.eq (P:=fun i => bit x i ≠ bit y i)
        ⟨g,fun m l a => a (c m l)⟩ ⟨k,t⟩
    rcases opposite k with ⟨a,_⟩|⟨_,b⟩
    · left; intro i c g; rwa [unique i c g]
    · right; intro i c g; rwa [unique i (fun m l => (c m l).symm) (Ne.symm g)]
  · exact .inl fun i _ e => (h ⟨i,e⟩).elim

theorem recover_normal (p : Normal x y) (i : N M) :
    recover (flag x y i) (payload x y i) (memory x y i) = bit x i := by
  by_cases e : bit x i = bit y i
  · simp only [recover,flag,payload,emit,ite_eq_left e,ite_true]
  unfold recover flag payload emit
  rw [ite_eq_right e,ite_eq_right e,ite_eq_right nz]
  by_cases s : memory x y i = 0
  · rw [ite_eq_left s]; exact (p i (state_clear s) e).symm
  · rw [ite_eq_right s,ite_eq_right s,bxlaw,bit_bool]

theorem memory_recovered (p : Normal x y) (i : N M) :
    backState (encode x y) i = memory x y i := by
  apply D.ind (r:=fun i => backState (encode x y) i = memory x y i) _ _ _ i
  · have n := Num.norm (V.root M)
    exact (back_v (RV.const _) n).eq (state_num _ _ n)
  · rw [back_initial,initial]
  · intro j e
    rw [back_update,read_flag,read_payload,e,advance,recover_normal p,update]
    by_cases k : bit x j = bit y j <;> simp [flag,k,nz]

theorem normal_decode (p : Normal x y) :
    rowZero (encode x y) = x ∧ rowOne (encode x y) = y := by
  have r (i) : headBit (encode x y) i = bit x i := by
    rw [headBit,read_flag,read_payload,memory_recovered p,recover_normal p]
  constructor
  · apply Real.by_bit; intro i
    rw [zero_bit,r,bit_bool]
  · apply Real.by_bit; intro i
    rw [one_bit,otherBit,r,read_flag,flag]
    rcases binary x i with l|l <;> rcases binary y i with k|k <;>
      simp [l,k,bx,nz,Ne.symm nz]

def Rows (z x y : Real M) :=
  (rowZero z = x ∧ rowOne z = y) ∨ (rowZero z = y ∧ rowOne z = x)

theorem on_image (x y : Real M) :
    Rows (encode x y) x y ∧ Normal (rowZero (encode x y)) (rowOne (encode x y)) ∧
      encode (rowZero (encode x y)) (rowOne (encode x y)) = encode x y := by
  rcases pick_normal x y with h|h
  · obtain ⟨e,f⟩ := normal_decode h
    refine ⟨.inl ⟨e,f⟩,?_⟩
    rw [e,f]; exact ⟨h,rfl⟩
  · rw [transpose x y]
    obtain ⟨e,f⟩ := normal_decode h
    refine ⟨.inr ⟨e,f⟩,?_⟩
    rw [e,f]; exact ⟨h,rfl⟩

theorem fiber_exact (x y u v : Real M) :
    encode x y = encode u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have e := (on_image x y).1
    rw [h] at e
    rcases e with ⟨l,r⟩|⟨l,r⟩ <;> rcases (on_image u v).1 with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨l.symm.trans a,r.symm.trans b⟩
    · exact .inr ⟨l.symm.trans a,r.symm.trans b⟩
    · exact .inr ⟨r.symm.trans b,l.symm.trans a⟩
    · exact .inl ⟨r.symm.trans b,l.symm.trans a⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact transpose _ _


theorem state_local (p : Close x y (ev L)) (h : n ≤ L) : backState x n = backState y n := by
  apply D.ind (r:=fun j => j ≤ L → backState x j = backState y j) _ _ _ n h
  · have j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((back_v (RV.const _) j).eq (back_v (RV.const _) j))
  · intro _; rw [back_initial,back_initial]
  · intro i e t
    have k := Sle.mp t
    rw [back_update,back_update,e (le_of_lt k),p _ (evlt k),p _ (trans (next _) (evlt k))]

theorem decoder_prefix (p : Close x y (ev L)) :
    Close (rowZero x) (rowZero y) L ∧ Close (rowOne x) (rowOne y) L := by
  have r (i) (l : i < L) : headBit x i = headBit y i := by
    rw [headBit,headBit,p _ (evlt l),p _ (trans (next _) (evlt l)),state_local p (le_of_lt l)]
  constructor
  · intro i l; rw [zero_bit,zero_bit,r _ l]
  · intro i l; rw [one_bit,one_bit,otherBit,otherBit,r _ l,p _ (trans (next _) (evlt l))]

theorem first_orientation (x y : Real M) (i : N M)
    (p : ∀ j, j < i → bit (encode x y) (ev j) = 0)
    (q : bit (encode x y) (ev i) = 1) :
    bit (rowZero (encode x y)) i = 0 ∧ bit (rowOne (encode x y)) i = 1 := by
  let a := rowZero (encode x y)
  let b := rowOne (encode x y)
  have k : encode a b = encode x y := (on_image x y).2.2
  have c : Clear a b i := by
    intro j l
    have r := p j l
    rw [← k,read_flag,flag] at r
    by_cases t : bit a j = bit b j
    · exact t
    · rw [ite_eq_right t] at r; exact (nz r).elim
  have g : bit a i ≠ bit b i := by
    intro e
    have f := (common_symbol e).1
    rw [k,q] at f
    exact nz f
  have s : bit a i = 0 := (on_image x y).2.1 _ c g
  rcases opposite g with ⟨_,v⟩|⟨l,_⟩
  · exact ⟨s,v⟩
  · exact (nz (l.symm.trans s)).elim

end IU883.Causal
