import IU882BlockTest
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Direct
universe u
variable {M : Model.{u}}
open Machine
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M} {i j k : Γ → N M}

/-- Depth i excludes the internal program codes ≤ i, even after all
possible changes to the bits before n. -/
def Good (i n w : N M) :=
  n < lo (lo w) ∧ lo (lo w) = lo (hi w) ∧
  ∀ x y : Real M, Slice n (lo w) x → Slice n (hi w) y →
    ∀ t, t ≤ i → ¬ ComputesAt x y t

theorem good_exists (i n : N M) : ∃ w, Good i n w := by
  obtain ⟨m,b⟩ := tabBound n
  obtain ⟨u,v,l,r,h⟩ := progress n (S (cp m i))
  refine ⟨cp u v,?_⟩
  rw [Good,lo_cp,hi_cp]
  refine ⟨l,r,fun x y a c t k => ?_⟩
  have d := h _ (ltS.mpr (cp_mono (b x) k)) x y a c
  rw [lo_cp,hi_cp] at d
  exact d rfl

theorem dGood (h : Num A i) (d : Num A j) (e : Num A k) :
    D A fun z => Good (i z) (j z) (k z) := by
  unfold Good
  blockD

def block (i n : N M) := pick 0 (Smallest (Good i n))
theorem block_ok (i n : N M) : Good i n (block i n) := by
  obtain ⟨w,h⟩ := least (P:=Good i n)
    (dGood (Num.const _) (Num.const _) (Num.norm (V.root M))) (good_exists i n)
  rw [block,pick_spec h (fun _ e => e.eq h)]
  exact h.1

theorem dBlock (h : Num A i) (d : Num A j) :
    Num A (fun t => block (i t) (j t)) := by
  apply Num.pick (r:=fun t => Smallest (Good (i t) (j t)))
  unfold Smallest
  repeat' first | with_reducible apply dGood | fo2

def more (i n : N M) := lo (lo (block i n))
def pos (i : N M) := iter 0 more i
def slot (t : N M) := pick 0 (Smallest fun i => t < pos (S i))
theorem more_step : Step (M:=M) more := fun a b => (dBlock a b).lo.lo
theorem pos_zero : pos (0 : N M) = 0 := iter_zero _ more_step
theorem pos_next (i : N M) : pos (S i) = lo (lo (block i (pos i))) :=
  iter_succ _ more_step i
theorem dPos (h : Num A i) : Num A (fun t => pos (i t)) :=
  Num.iter (s:=fun _ => more) (Num.const _) h
    (more_step (Num.norm (V.last _)).up (Num.norm (V.last _)))
theorem dSlot (h : Num A i) : Num A (fun t => slot (i t)) := by
  apply Num.pick (r:=fun t => Smallest fun j => i t < pos (S j))
  unfold Smallest
  repeat' first | with_reducible apply dPos | fo2
theorem pos_lt (i : N M) : pos i < pos (S i) := by
  rw [pos_next]
  exact (block_ok i _).1

theorem pos_bound (i : N M) : i ≤ pos i := by
  apply D.ind (r:=fun j => j ≤ pos j) _ (zle _) _ i
  · exact (Num.norm (V.root M)).le (dPos (Num.norm (V.root M)))
  · intro j h; exact Sle.mpr (llt h (pos_lt _))

theorem pos_mono {i j : N M} (h : i ≤ j) : pos i ≤ pos j := by
  apply D.ind (r:=fun j => i ≤ j → pos i ≤ pos j) _ _ _ j h
  · repeat' first | with_reducible apply dPos | fo2
  · intro l
    rw [anti l (zle _)]
    exact refl _
  · intro k ih l
    rcases l with rfl|t
    · exact refl _
    · exact le_of_lt (llt (ih (ltS.mp t)) (pos_lt k))

theorem slot_ok (t : N M) : Smallest (fun i => t < pos (S i)) (slot t) := by
  obtain ⟨i,h⟩ := least (P:=fun i => t < pos (S i))
    ((Num.const _).lt (dPos (Num.norm (V.root M)).s))
    ⟨t,llt (pos_bound t) (pos_lt _)⟩
  rw [slot,pick_spec h (fun _ e => e.eq h)]
  exact h

theorem slot_low {t i : N M} (h : pos i ≤ t) : i ≤ slot t :=
  (total _ _).resolve_right fun e =>
    nlt (ll (pos_mono (Sle.mpr e)) h) (slot_ok t).1

theorem slot_at {t i : N M} (h : pos i ≤ t) (e : t < pos (S i)) : slot t = i :=
  anti ((total _ _).resolve_right fun l => (slot_ok t).2 _ l e) (slot_low h)

def select (x : Real M) (i : N M) :=
  if bit x i = 0 then lo (block i (pos i)) else hi (block i (pos i))

def digit (x : Real M) (t : N M) := look (select x (slot t)) t
def encode (x : Real M) := tape (digit x)

theorem dDigit (h : RV A a) (d : Num A i) :
    Num A (fun t => digit (a t) (i t)) := by
  have r := dSlot d
  have e := dBlock r (dPos r)
  exact (Num.cond ((h.bit.call r).eq (Num.const 0)) e.lo e.hi).look d

theorem dEncode (h : RV A a) : RV A (fun t => encode (a t)) :=
  FnV.tape (t:=fun t => digit (a t)) (dDigit h.up (Num.norm (V.last _)))

theorem encode_bit (x : Real M) (t) :
    bit (encode x) t = bool (look (select x (slot t)) t) :=
  (graph_exists (t:=digit x) (dDigit (RV.const x) (Num.norm (V.root M)))).bit_tape t

theorem slice_select (x : Real M) (i : N M) : Slice (pos i) (select x i) (encode x) := by
  intro t a b
  have k : lo (select x i) = pos (S i) := by
    rw [select,pos_next]; split
    · rfl
    · exact (block_ok _ _).2.1.symm
  rw [k] at b
  rw [encode_bit,slot_at a b]
end IU882.Direct
