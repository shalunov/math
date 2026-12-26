import IU823Compute
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}

def size (w : ℕ) := w.unpair.1
def push (w t : ℕ) := Nat.pair (size w+1) (Nat.pair t w.unpair.2)
def rest (w k : ℕ) := loop k w (fun _ t => t.unpair.2)
def get (w i : ℕ) := (rest w.unpair.2 (size w-1-i)).unpair.1
def tab (n : ℕ) (f : Baire) := loop n 0 (fun i w => push w (f i))

@[simp] theorem size_zero : size 0 = 0 := by simp [size]
@[simp] theorem size_push (w d : ℕ) : size (push w d) = size w + 1 := by
  simp only [size,push,Nat.unpair_pair]
theorem rest_shift (w k : ℕ) : rest w (k+1) = rest w.unpair.2 k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t : ℕ => t.unpair.2) ih
theorem get_push_lt (w d : ℕ) {i : ℕ} (h : i < size w) : get (push w d) i = get w i := by
  unfold get
  rw [size_push,show size w+1-1-i = size w-1-i+1 by omega, rest_shift]
  simp only [push, Nat.unpair_pair]
@[simp] theorem get_push (w d : ℕ) : get (push w d) (size w) = d := by
  unfold get
  rw [size_push,show size w+1-1-size w = 0 by omega]
  simp only [rest,loop_zero,push,Nat.unpair_pair]
@[simp] theorem size_tab (n : ℕ) (f : Baire) : size (tab n f) = n := by
  induction n with
  | zero => exact size_zero
  | succ n ih => exact (size_push _ _).trans (congrArg Nat.succ ih)
theorem get_tab {n i : ℕ} (f : Baire) (hi : i < n) : get (tab n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change get (push (tab n f) (f n)) i = f i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rw [get_push_lt _ _ (by simpa using h),ih h]
    · simpa only [size_tab] using get_push (tab i f) (f i)

def cat (a b : ℕ) := tab (size a + size b)
  (fun i => if i < size a then get a i else get b (i-size a))
@[simp] theorem size_cat (a b : ℕ) : size (cat a b) = size a + size b := size_tab _ _
theorem get_cat_lt {a b i : ℕ} (h : i < size a) : get (cat a b) i = get a i := by
  unfold cat
  rw [get_tab _ (by omega),ite_eq_left h]
theorem get_cat_ge {a b i : ℕ} (h : size a ≤ i) (u : i < size a + size b) :
    get (cat a b) i = get b (i-size a) := by
  unfold cat
  rw [get_tab _ u,ite_eq_right (not_lt.mpr h)]
def Pre (a b : ℕ) := size a ≤ size b ∧ ∀ i < size a, get a i = get b i
theorem Pre.refl (a) : Pre a a := ⟨le_rfl,fun _ _ => rfl⟩
theorem Pre.trans {a b c} (h : Pre a b) (k : Pre b c) : Pre a c :=
  ⟨h.1.trans k.1,fun i hi => (h.2 i hi).trans (k.2 i (hi.trans_le h.1))⟩
theorem Pre.cat (a b : ℕ) : Pre a (IU823.cat a b) :=
  ⟨by simp,fun _ h => (get_cat_lt h).symm⟩

theorem C.size (hf : C o f) : C o (fun a i => IU823.size (f a i)) := hf.left
theorem C.push (hf : C o f) (hg : C o g) :
    C o (fun a i => IU823.push (f a i) (g a i)) :=
  hf.size.succ.pair (hg.pair hf.right)

theorem C.get (hf : C o f) (hg : C o g) : C o (fun a i => IU823.get (f a i) (g a i)) :=
  (C.loop (s:=fun _ _ _ x => x.unpair.2)
    ((hf.size.sub (C.kon 1)).sub hg) hf.right C.id.right.right.right).left

theorem C.tab {t : δ → ℕ → ℕ → ℕ} (hf : C o f)
    (ht : C o (fun a i => t a i.unpair.1 i.unpair.2)) :
    C o (fun a i => IU823.tab (f a i) (t a i)) := by
  have he := ht.ap (C.id.left.pair C.id.right.left)
  have j : C o (fun a i => t a i.unpair.1 i.unpair.2.unpair.1) :=
    he.congr (by intro a i; simp only [Nat.unpair_pair])
  exact C.loop (s:=fun a i k w => IU823.push w (t a i k)) hf (C.kon 0) (C.id.right.right.push j)

theorem C.cat (hf : C o f) (hg : C o g) :
    C o (fun a i => IU823.cat (f a i) (g a i)) := by
  unfold IU823.cat
  apply C.tab (hf.size.add hg.size)
  have u := hf.ap C.id.left
  have v := hg.ap C.id.left
  exact C.iflt C.id.right u.size (u.get C.id.right) (v.get (C.id.right.sub u.size))

def block (n : ℕ) := if size n.unpair.1 = 0 then push 0 0 else n.unpair.1
def send (w : ℕ) (b : Bool) := Nat.pair w b.toNat
def digit (n : ℕ) := decide (n ≠ 0)
def label (n : ℕ) := digit n.unpair.2
def bitsOf (w i : ℕ) := digit (get w i)

@[simp] theorem block_send {w : ℕ} (h : 0 < size w) (b : Bool) : block (send w b) = w := by
  simp [block,send,Nat.ne_of_gt h]
@[simp] theorem label_send (w : ℕ) (b : Bool) : label (send w b) = b := by
  cases b <;> simp [label,send,digit]
@[simp] theorem digit_bool (b : Bool) : digit b.toNat = b := by cases b <;> rfl
theorem block_pos (m : ℕ) : 0 < size (block m) := by
  unfold block; split
  · simp
  · omega

theorem C.block (hf : C o f) : C o (fun a i => IU823.block (f a i)) :=
  hf.left.size.ifz ((C.kon 0).push (C.kon 0)) hf.left

def concat (p : Baire) (n : ℕ) := loop n 0 (fun i w => cat w (block (p i)))
def input (p : Baire) : Tape := fun i => bitsOf (concat p (i+1)) i
def witness (p : Baire) : Tape := fun i => label (p (i+i+1))

@[simp] theorem concat_zero (p) : concat p 0 = 0 := rfl
theorem concat_succ (p i) : concat p (i+1) = cat (concat p i) (block (p i)) := rfl
theorem concat_ge (p i) : i ≤ size (concat p i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [concat_succ,size_cat]; have := block_pos (p i); omega

theorem concat_pre {i j} (p) (h : i ≤ j) : Pre (concat p i) (concat p j) := by
  induction h with
  | refl => exact Pre.refl _
  | step h ih => exact ih.trans (Pre.cat _ _)

theorem input_get (p : Baire) (n i : ℕ) (hi : i < size (concat p n)) :
    input p i = bitsOf (concat p n) i := by
  unfold input bitsOf
  apply congrArg digit
  rcases le_total n (i+1) with h|h
  · exact ((concat_pre p h).2 i hi).symm
  · exact (concat_pre p h).2 i (Nat.lt_succ_self i |>.trans_le (concat_ge p _))

theorem C.concat (hf : C o f) (hg : C o g) :
    C o (fun a i => IU823.concat (f a) (g a i)) :=
  C.loop (s:=fun a _ j w => IU823.cat w (IU823.block (f a j))) hg (C.kon 0)
    (C.id.right.right.cat (hf.ap C.id.right.left).block)
theorem C.input (hf : C o f) : C o (fun a => bit (IU823.input (f a))) :=
  ((hf.concat C.id.succ).get C.id).bool
theorem C.witness (hf : C o f) : C o (fun a => bit (IU823.witness (f a))) :=
  (hf.ap (C.id.add C.id).succ).right.bool
end IU823
