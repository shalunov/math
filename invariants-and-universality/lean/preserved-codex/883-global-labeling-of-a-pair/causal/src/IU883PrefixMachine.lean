import IU883Obstruction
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

/-- State zero is empty, state S b remembers orientation b. -/
def tick (x y : Real M) (n s : N M) := if bit x n = bit y n then s else S (bit x n)
def memory (x y : Real M) := iter 0 (tick x y)
def flag (x y : Real M) (n : N M) := if bit x n = bit y n then (0 : N M) else 1
def emit (r t s : N M) := if r = t then r else if s = 0 then 0 else bx r (pred s)
def payload (x y : Real M) (n : N M) := emit (bit x n) (bit y n) (memory x y n)
def encode (x y : Real M) := join (tape (flag x y)) (tape (payload x y))

theorem tick_num (h : RV A a) (g : RV A b) (p : Num A i) (q : Num A j) :
    Num A (fun t => tick (a t) (b t) (i t) (j t)) :=
  Num.cond ((h.bit.call p).eq (g.bit.call p)) q (h.bit.call p).s

theorem tick_step (x y : Real M) : Step (tick x y) :=
  fun p q => tick_num (RV.const _) (RV.const _) p q

theorem mem_num (h : RV A a) (g : RV A b) (p : Num A i) :
    Num A (fun t => memory (a t) (b t) (i t)) :=
  Num.iter (s:=fun t => tick (a t) (b t)) (Num.const _) p
    (tick_num h.up.up g.up.up (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem initial (x y : Real M) : memory x y 0 = 0 := iter_zero _ (tick_step x y)
theorem update (x y : Real M) (n : N M) :
    memory x y (S n) = if bit x n = bit y n then memory x y n else S (bit x n) :=
  iter_succ _ (tick_step x y) _

theorem flag_v (h : RV A a) (g : RV A b) :
    FnV A (fun t => flag (a t) (b t)) := by
  have r := Num.norm (V.last A)
  exact Num.cond ((h.up.bit.call r).eq (g.up.bit.call r)) (Num.const _) (Num.const _)

theorem payload_v (h : RV A a) (g : RV A b) :
    FnV A (fun t => payload (a t) (b t)) := by
  have r := Num.norm (V.last A)
  have f := h.up.bit.call r
  have s := mem_num h.up g.up r
  exact Num.cond (f.eq (g.up.bit.call r)) f
    (Num.cond (s.eq (Num.const _)) (Num.const _) (f.bx s.pred))

theorem encode_v (h : RV A a) (g : RV A b) :
    RV A (fun t => encode (a t) (b t)) :=
  (flag_v h g).tape.join (payload_v h g).tape

theorem binary (x : Real M) (i : N M) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit; split
  · exact .inr rfl
  · exact .inl rfl

theorem read_flag (x y : Real M) (i : N M) : bit (encode x y) (ev i) = flag x y i := by
  have d := (flag_v (RV.const (A:=base M) x) (RV.const y)).internal M.empty
  unfold encode ev
  rw [(join_spec _ _ i).1,d.bit_tape]
  unfold flag; split <;> simp

theorem read_payload (x y : Real M) (i : N M) :
    bit (encode x y) (S (ev i)) = payload x y i := by
  have d := (payload_v (RV.const (A:=base M) x) (RV.const y)).internal M.empty
  unfold encode ev
  rw [(join_spec _ _ i).2,d.bit_tape]
  unfold payload emit
  split
  · exact bit_bool _ _
  split
  · exact b0
  unfold bx; split
  · exact bb _
  split <;> simp

def Clear (x y : Real M) (n : N M) := ∀ i, i < n → bit x i = bit y i
def LastAt (x y : Real M) (n j : N M) :=
  j < n ∧ bit x j ≠ bit y j ∧ ∀ k, j < k → k < n → bit x k = bit y k

/-- Description of both runs just before the current symbol. -/
def History (x y : Real M) (n : N M) :=
  (Clear x y n ∧ memory x y n = 0 ∧ memory y x n = 0) ∨
  ∃ j, LastAt x y n j ∧ memory x y n = S (bit x j) ∧ memory y x n = S (bit y j)

theorem bit_num (x : Real M) (p : Num A i) : Num A (fun t => bit x (i t)) :=
  (RV.const x).bit.call p
theorem state_num (x y : Real M) (p : Num A i) : Num A (fun t => memory x y (i t)) :=
  mem_num (RV.const _) (RV.const _) p

macro "histFO" : tactic => `(tactic| repeat' first
  | with_reducible apply bit_num | with_reducible apply state_num | fo7)

theorem history_spec (x y : Real M) (n : N M) : History x y n := by
  apply D.ind (r:=History x y) _ _ _ n
  · unfold History Clear LastAt; histFO
  · exact .inl ⟨fun i l => (lt0 i l).elim,initial _ _,initial _ _⟩
  · intro k h
    unfold History; rw [update,update]
    by_cases e : bit x k = bit y k
    · rw [ite_eq_left e,ite_eq_left e.symm]
      rcases h with ⟨c,l,t⟩ | ⟨j,⟨r,s,g⟩,l,t⟩
      · refine .inl ⟨fun i hi => ?_,l,t⟩
        rcases ltS.mp hi with rfl|p
        · exact e
        · exact c i p
      · refine .inr ⟨j,⟨trans r (next _),s,fun i hi u => ?_⟩,l,t⟩
        rcases ltS.mp u with rfl|p
        · exact e
        · exact g i hi p
    · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
      exact .inr ⟨k,⟨next _,e,fun i l t => (nlt (ltS.mp t) l).elim⟩,rfl,rfl⟩

theorem three_states (x y : Real M) (n : N M) :
    memory x y n = 0 ∨ memory x y n = 1 ∨ memory x y n = S 1 := by
  rcases history_spec x y n with ⟨_,h,_⟩|⟨j,_,h,_⟩
  · exact .inl h
  · rw [h]
    rcases binary x j with e|e
    · exact .inr (.inl (congrArg S e))
    · exact .inr (.inr (congrArg S e))


theorem last_unique {j k : N M} (h : LastAt x y n j) (g : LastAt x y n k) : j = k := by
  rcases total j k with (rfl|p)|p
  · rfl
  · exact (g.2.1 (h.2.2 _ p g.1)).elim
  · exact (h.2.1 (g.2.2 _ p h.1)).elim

theorem clear_state (h : Clear x y n) : memory x y n = 0 := by
  rcases history_spec x y n with ⟨_,s,_⟩|⟨j,g,_⟩
  · exact s
  · exact (g.2.1 (h _ g.1)).elim

theorem state_clear (h : memory x y n = 0) : Clear x y n := by
  rcases history_spec x y n with ⟨c,_⟩|⟨j,_,s,_⟩
  · exact c
  · exact (sn _ (s.symm.trans h)).elim

theorem last_state (h : LastAt x y n m) : memory x y n = S (bit x m) := by
  rcases history_spec x y n with ⟨c,_⟩|⟨j,g,s,_⟩
  · exact (h.2.1 (c _ h.1)).elim
  · rwa [← last_unique g h]

theorem common_symbol (e : bit x n = bit y n) :
    bit (encode x y) (ev n) = 0 ∧ bit (encode x y) (S (ev n)) = bit x n := by
  rw [read_flag,read_payload,flag,payload,emit,ite_eq_left e,ite_eq_left e]
  exact ⟨rfl,rfl⟩

theorem first_symbol (e : bit x n ≠ bit y n) (h : Clear x y n) :
    bit (encode x y) (ev n) = 1 ∧ bit (encode x y) (S (ev n)) = 0 := by
  rw [read_flag,read_payload,flag,payload,emit,ite_eq_right e,ite_eq_right e,
    clear_state h,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem later_symbol (e : bit x n ≠ bit y n) (h : LastAt x y n m) :
    bit (encode x y) (ev n) = 1 ∧
      bit (encode x y) (S (ev n)) = bx (bit x n) (bit x m) := by
  rw [read_flag,read_payload,flag,payload,emit,ite_eq_right e,ite_eq_right e,
    last_state h,ite_eq_right (sn _),pred_s]
  exact ⟨rfl,rfl⟩

theorem opposite (e : bit x n ≠ bit y n) :
    (bit x n = 0 ∧ bit y n = 1) ∨ (bit x n = 1 ∧ bit y n = 0) := by
  rcases binary x n with l|l <;> rcases binary y n with k|k
  · exact (e (l.trans k.symm)).elim
  · exact .inl ⟨l,k⟩
  · exact .inr ⟨l,k⟩
  · exact (e (l.trans k.symm)).elim

theorem transpose (x y : Real M) : encode x y = encode y x := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨n,rfl|rfl⟩
  · rw [read_flag,read_flag,flag,flag,show (bit x n = bit y n) = (bit y n = bit x n) from propext eq_comm]
  rw [read_payload,read_payload,payload,payload,emit,emit]
  by_cases e : bit x n = bit y n
  · rw [ite_eq_left e,ite_eq_left e.symm,e]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
  rcases history_spec x y n with ⟨_,a,b⟩|⟨j,g,a,b⟩
  · rw [a,b,ite_eq_left rfl,ite_eq_left rfl]
  · rw [a,b,ite_eq_right (sn _),ite_eq_right (sn _),pred_s,pred_s]
    rcases opposite e with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases opposite g.2.1 with ⟨r,s⟩|⟨r,s⟩ <;> simp [u,v,r,s,bx,nz]

theorem ev_mono (h : n ≤ m) : ev n ≤ ev m := ll (monoL _ h) (monoR _ h)
theorem ev_down (h : ev n < ev m) : n < m :=
  (split_lt _ _).resolve_right fun k => nlt (ev_mono k) h

theorem prefix_state (p : Close x u L) (q : Close y v L) {i : N M} (l : i ≤ L) :
    memory x y i = memory u v i := by
  apply D.ind (r:=fun j => j ≤ L → memory x y j = memory u v j) _ _ _ i l
  · histFO
  · intro _; rw [initial,initial]
  · intro j e h
    have g := Sle.mp h
    rw [update,update,p j g,q j g,e (le_of_lt g)]

theorem causal (p : Close x u L) (q : Close y v L) :
    Close (encode x y) (encode u v) (ev L) := by
  intro i l
  rcases parity i with ⟨n,rfl|rfl⟩
  · have a := ev_down l
    rw [read_flag,read_flag,flag,flag,p n a,q n a]
  · have a := ev_down (trans (next _) l)
    rw [read_payload,read_payload,payload,payload,p n a,q n a,prefix_state p q (le_of_lt a)]

end IU883.Causal
