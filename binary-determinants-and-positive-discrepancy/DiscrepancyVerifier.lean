module

public import DiscrepancyCore
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Verifying completion by opposite-sign pairs

All stages work in the same space of 32 binary column types. A generator
at stage k balances the first k rows; its signed defect is the excess in
row k over row 0. One conformal subvector per opposite-sign pair suffices.
The induction is on total mass, then on absolute defect.
-/

namespace BinaryDiscrepancy.Tiny

abbrev Vec := Fin 32 → ℕ

def b (i : ℕ) (j : Fin 32) : ℕ := if j.val.testBit i then 1 else 0

def Good (k : ℕ) (x : Vec) : Prop := ∀ i < k, row b x i = row b x 0

def defect (k : ℕ) (x : Vec) : ℤ := (row b x k : ℤ) - (row b x 0 : ℤ)

def Fits (u v : ℤ) : Prop := (0 ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ 0)

def Covers (k : ℕ) (A : Set Vec) : Prop :=
  ∀ x, x 0 = 0 → 0 < tot x → Good k x → ∃ a ∈ A, a ≤ x

variable {x a c : Vec} {A : Set Vec} {k : ℕ}

lemma defect_add (k : ℕ) (a c : Vec) :
    defect k (a+c) = defect k a + defect k c := by
  simp only [defect,row_add]
  omega

lemma good_sub (hx : Good k x) (ha : Good k a) (hle : a≤x) : Good k (x-a) := by
  have hh : x-a+a=x := funext fun j => Nat.sub_add_cancel (hle j)
  intro i hi
  apply Nat.add_right_cancel (m:=row b a i)
  rw [← row_add,ha i hi,← row_add,hh,hx i hi]

lemma good_succ : Good (k+1) x ↔ Good k x ∧ defect k x = 0 := by
  unfold Good defect
  constructor
  · intro h
    exact ⟨fun i hi => h _ (by omega),by rw [h k (by omega)]; omega⟩
  rintro ⟨h,h'⟩ i hi
  rcases Nat.eq_or_lt_of_le (show i≤k by omega) with rfl|h''
  · omega
  exact h i h''

def CompletePairs (k : ℕ) (A : Set Vec) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, 0 < defect k a → defect k c < 0 →
    ∃ z ∈ A, z≤a+c ∧ Fits (defect k z) (defect k a + defect k c)

lemma CompletePairs.either (h : CompletePairs k A) (ha : a∈A) (hc : c∈A)
    (hop : (0<defect k a ∧ defect k c<0) ∨ (defect k a<0 ∧ 0<defect k c)) :
    ∃ z ∈ A, z≤a+c ∧ Fits (defect k z) (defect k a + defect k c) := by
  rcases hop with h₁|h₂
  · exact h _ ha _ hc h₁.1 h₁.2
  simpa only [add_comm c a,add_comm (defect k c) (defect k a)] using
    h _ hc _ ha h₂.2 h₂.1

lemma improve {a x c z : ℤ} (hc : Fits c (x-a)) (hn : c ≠ 0)
    (hz : Fits z (a+c)) : Fits z x ∨ z.natAbs < a.natAbs := by
  unfold Fits at *
  omega

lemma complete_exists (hA : Covers k A) (hgood : ∀ a ∈ A, 0<tot a ∧ Good k a)
    (hP : CompletePairs k A) (h0 : x 0 = 0) (hp : 0 < tot x) (hx : Good k x) :
    ∃ a ∈ A, a≤x ∧ Fits (defect k a) (defect k x) := by
  induction hn : tot x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨a,ha,hle⟩ := hA _ h0 hp hx
    clear hA
    induction ht : (defect k a).natAbs using Nat.strong_induction_on generalizing a with
    | h t inner =>
      by_cases hf : Fits (defect k a) (defect k x)
      · exact ⟨a,ha,hle,hf⟩
      obtain ⟨ha',hga⟩ := hgood _ ha
      have hlt : tot (x-a)<n := by have := tot_sub hle; omega
      have he : x-a+a=x := funext fun j => Nat.sub_add_cancel (hle j)
      have hy : 0 < tot (x-a) := by
        by_contra! h
        rw [tot_of_eq (Nat.eq_zero_of_le_zero h),zero_add] at he
        subst a
        unfold Fits at hf
        omega
      have hz : (x-a) 0 = 0 := by simp [h0]
      obtain ⟨c,hc,hc',hc''⟩ := ih _ hlt hz hy (good_sub hx hga hle) rfl
      have hh : defect k (x-a) = defect k x - defect k a := by
        have hu := defect_add k (x-a) a
        rw [he] at hu
        omega
      rw [hh] at hc''
      have hle' : a+c≤x := by
        rw [add_comm]
        exact (show c+a≤x-a+a from fun j => Nat.add_le_add_right (hc' j) _).trans_eq he
      by_cases hnz : defect k c = 0
      · exact ⟨c,hc,(show c≤a+c from fun j => Nat.le_add_left _ _).trans hle',by rw [hnz];unfold Fits;omega⟩
      obtain ⟨z,hm,hz',hfit⟩ := hP.either ha hc (by unfold Fits at hf hc''; omega)
      rcases improve hc'' hnz hfit with hh|hh
      · exact ⟨z,hm,hz'.trans hle',hh⟩
      exact inner _ (by rw [← ht];exact hh) z hm (hz'.trans hle') rfl

lemma covers_succ (hA : Covers k A) (hgood : ∀ a ∈ A, 0<tot a ∧ Good k a)
    (hP : CompletePairs k A) :
    Covers (k+1) {a | a ∈ A ∧ defect k a = 0} := by
  intro x h0 hp hx
  obtain ⟨hx,hx'⟩ := good_succ.mp hx
  obtain ⟨a,ha,hle,hfit⟩ := complete_exists hA hgood hP h0 hp hx
  exact ⟨a,⟨ha,by unfold Fits at hfit;omega⟩,hle⟩

/-- Four-bit multiplicities, with the top bit reserved as a guard. -/
def raw (x : ℕ) := x % (2^128)
def nib (x j : ℕ) := (x >>> (4*j)) % 16
def digits (x : ℕ) : Vec := fun j => nib x j.val
def guard : ℕ := 0x88888888888888888888888888888888
def thin (x : ℕ) : Bool := (x &&& guard) == 0

lemma guard_bit : ∀ j : Fin 32, guard.testBit (4*j.val+3) = true := by decide +kernel

lemma thin_iff {x j : ℕ} (h : thin x = true) (hj : j<32) : nib x j < 8 := by
  have hh := congrArg (fun z : ℕ => z.testBit (4*j+3)) (beq_iff_eq.mp h)
  change (x &&& guard).testBit _ = Nat.testBit 0 _ at hh
  rw [Nat.testBit_and, guard_bit ⟨j,hj⟩,Bool.and_true,Nat.zero_testBit,
    ← Nat.testBit_shiftRight] at hh
  rw [Nat.testBit_eq_decide_div_mod_eq] at hh
  change decide ((x >>> (4*j)) / 8 % 2 = 1) = false at hh
  unfold nib
  have hf : ∀ a : ℕ, decide (a / 8 % 2 = 1) = false → a%16 < 8 := by
    intro a ha; have := of_decide_eq_false ha; omega
  exact hf _ hh

lemma thin_shift_add {x y : ℕ} (hx : thin x) (hy : thin y) (j : ℕ) (hj : j≤32) :
    (x+y) >>> (4*j) = x >>> (4*j) + y >>> (4*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx' := thin_iff hx (show j < 32 by omega)
    have hy' := thin_iff hy (show j < 32 by omega)
    rw [Nat.mul_succ,Nat.shiftRight_add,ih (by omega),
      Nat.shiftRight_add,Nat.shiftRight_add]
    unfold nib at hx' hy'
    rw [Nat.shiftRight_eq_div_pow _ 4, Nat.shiftRight_eq_div_pow _ 4,
      Nat.shiftRight_eq_div_pow _ 4]
    change (_ + _)/16 = _/16 + _/16
    have hq : ∀ a b : ℕ, a%16<8 → b%16<8 → (a+b)/16 = a/16+b/16 := by
      intro a b ha hb
      rw [Nat.add_div (by omega),ite_eq_right (by omega),add_zero]
    exact hq _ _ hx' hy'

lemma digits_add {x y : ℕ} (hx : thin x) (hy : thin y) :
    digits (x+y) = digits x + digits y := by
  funext j
  have h := thin_iff hx j.isLt
  have h' := thin_iff hy j.isLt
  unfold nib at h h'
  simp only [digits,nib,Pi.add_apply,thin_shift_add hx hy _ j.isLt.le]
  omega

/-- One word-level subvector check, with no possible carry into another
column. No assumption is made about the process producing the table. -/
def contained (x y z : ℕ) : Bool := (z ≤ x+y) && thin (x+y-z)

lemma digits_le {x y z : ℕ} (hx : thin x) (hy : thin y) (hz : thin z)
    (hc : contained x y z) : digits z ≤ digits x + digits y := by
  obtain ⟨hle,ht⟩ := Bool.and_eq_true_iff.mp hc
  have hh := digits_add hz ht
  rw [Nat.add_sub_of_le (of_decide_eq_true hle),digits_add hx hy] at hh
  rw [hh]
  exact fun j => Nat.le_add_right _ _

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN p n && p n

lemma tally_eq (f : ℕ → ℕ) (n : ℕ) :
    tally f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Finset.sum_range_succ]

lemma tally32 (f : ℕ → ℕ) : tally f 32 = ∑ j : Fin 32, f j.val := by
  rw [tally_eq]
  symm
  refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  exact fun j hj => ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩

lemma allN_iff {p : ℕ → Bool} {n : ℕ} :
    allN p n ↔ ∀ j < n, p j := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN,Bool.and_eq_true_iff,ih]
    exact ⟨fun h j hj => by rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
                            · exact h.2
                            exact h.1 _ hl,
      fun h => ⟨fun j hj => h j (by omega),h _ (by omega)⟩⟩

def score (x i : ℕ) : ℕ := tally (fun j => if j.testBit i then nib x j else 0) 32

lemma score_eq (x i : ℕ) : score x i = row b (digits x) i := by
  rw [score,tally32]
  simp [row,b,digits,ite_mul]

structure Book where
  p : ℕ
  n : ℕ
  z : ℕ
  data : ℕ

namespace Book
variable (C : Book)

def size := C.p + C.n + C.z
def atIndex (j : ℕ) := (C.data >>> (132*j)) % 2^132
def word (j : ℕ) := raw (C.atIndex j)
def tag (j : ℕ) := C.atIndex j >>> 128
def item (j : ℕ) := digits (C.word j)
def pool : Set Vec := {a | ∃ i<C.size, C.item i=a}
def zeros (j : ℕ) := C.word (C.p + C.n + j)
def neutral : Set Vec := {a | ∃ i<C.z, digits (C.zeros i)=a}

def checkAt (k M i : ℕ) : Bool :=
  let v := C.word i
  let d := score v 0
  let t := C.tag i
  thin v && (0 < tally (nib v) 32) && (score v k + 8 == t + d) &&
    allN (fun j => score v j == d) k &&
    (if i<C.p then 8 < t else if i<C.p+C.n then t<8 else (t==8) && (d≤M))

def checkItems (k M : ℕ) := allN (C.checkAt k M) C.size

structure Sound (k M : ℕ) : Prop where
  small : ∀ i<C.size, thin (C.word i)
  pos : ∀ i<C.size, 0<tot (C.item i)
  good : ∀ i<C.size, Good k (C.item i)
  tags : ∀ i<C.size, defect k (C.item i) = (C.tag i:ℤ)-8
  first : ∀ i<C.p, 8<C.tag i
  second : ∀ i<C.p+C.n, C.p≤i → C.tag i<8
  last : ∀ i<C.size, C.p+C.n≤i → C.tag i=8 ∧ row b (C.item i) 0 ≤ M

end Book

namespace Book
variable {C : Book} {M : ℕ}

lemma sound_of_check (h : C.checkItems k M) : C.Sound k M := by
  have hadd (i) (hi : i<C.size) := (allN_iff.mp h) i hi
  simp only [checkAt,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,
    allN_iff,score_eq] at hadd
  constructor
  · exact fun i hi => (hadd i hi).1.1.1.1
  · intro i hi
    have hh := (hadd i hi).1.1.1.2
    rw [tally32] at hh
    exact hh
  · exact fun i hi => (hadd i hi).1.2
  · intro i hi
    have hh := (hadd i hi).1.1.2
    unfold defect item
    omega
  · intro i hi
    have hh := (hadd i (by unfold size;omega)).2
    simpa only [hi,↓reduceIte,decide_eq_true_eq] using hh
  · intro i hi hp
    have hh := (hadd i (by unfold size;omega)).2
    simpa only [hi,Nat.not_lt.mpr hp,↓reduceIte,decide_eq_true_eq] using hh
  intro i hi hp
  have hh := (hadd i hi).2
  simpa only [Nat.not_lt.mpr hp,Nat.not_lt.mpr (show C.p≤i by omega),↓reduceIte,
    Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq, score_eq,item] using hh

lemma Sound.neg_id (h : C.Sound k M) {i : ℕ} (hi : i<C.size) (hd : defect k (C.item i)<0) :
    C.p≤i ∧ i<C.p+C.n := by
  have he := h.tags _ hi
  constructor
  · exact Nat.le_of_not_lt (fun hu => by have := h.first _ hu;omega)
  exact Nat.lt_of_not_ge (fun hu => by have := (h.last _ hi hu).1;omega)

lemma Sound.pos_id (h : C.Sound k M) {i : ℕ} (hi : i<C.size) (hd : 0<defect k (C.item i)) :
    i<C.p := by
  have he := h.tags _ hi
  by_contra! hp
  by_cases hh : i<C.p+C.n
  · have := h.second _ hh hp;omega
  have := (h.last _ hi (by omega)).1
  omega

lemma Sound.zero_id (h : C.Sound k M) {i : ℕ} (hi : i<C.size) (hd : defect k (C.item i)=0) :
    C.p+C.n≤i := by
  have he := h.tags _ hi
  by_contra! hh
  by_cases hu : i<C.p
  · have := h.first _ hu;omega
  have := h.second _ hh (by omega)
  omega

lemma Sound.stable (h : C.Sound k M) (hA : Covers k C.pool)
    (hP : CompletePairs k C.pool) : Covers (k+1) C.neutral := by
  intro x h0 hp hx
  have hg : ∀ a ∈ C.pool, 0<tot a ∧ Good k a := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨h.pos _ hi,h.good _ hi⟩
  obtain ⟨a,⟨⟨i,hi,hi'⟩,hz⟩,hle⟩ := covers_succ hA hg hP _ h0 hp hx
  subst a
  have he := h.zero_id hi hz
  refine ⟨_,⟨i-(C.p+C.n),by unfold size at hi;omega,?_⟩,hle⟩
  unfold zeros item
  rw [Nat.add_sub_of_le he]

def GoodSet (k M : ℕ) (A : Set Vec) : Prop :=
  Covers k A ∧ ∀ a ∈ A, 0<tot a ∧ Good k a ∧ row b a 0 ≤ M

lemma Sound.bounds (h : C.Sound k M) (hA : Covers k C.pool)
    (hP : CompletePairs k C.pool) : GoodSet (k+1) M C.neutral := by
  refine ⟨h.stable hA hP,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  let i := C.p + C.n + j
  have hi : i<C.size := by unfold i size;omega
  have hh := h.last _ hi (show C.p+C.n≤i from Nat.le_add_right _ _)
  change 0<tot (C.item i) ∧ Good (k+1) (C.item i) ∧ row b (C.item i) 0 ≤ M
  refine ⟨h.pos _ hi,good_succ.mpr ⟨h.good _ hi,?_⟩,hh.2⟩
  rw [h.tags _ hi,hh.1]
  norm_num

/-- A 12-bit certificate supplies an index in the pool (at most 2458 entries). -/
def key (r i : ℕ) := (r >>> (12*i)) % 4096

def links (C : Book) (source : ℕ → ℕ) (m refs : ℕ) : Bool :=
  allN (fun i => let j := key refs i; (j<C.size) && (C.word j == source i)) m

lemma linked {source : ℕ → ℕ} {m refs : ℕ} (h : C.links source m refs)
    (hA : Covers k {a | ∃ i<m, digits (source i) = a}) : Covers k C.pool := by
  intro x h0 hp hx
  obtain ⟨a,⟨i,hi,he⟩,hle⟩ := hA _ h0 hp hx
  have hu : (key refs i < C.size) ∧ C.word (key refs i) = source i := by
    simpa only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] using
      (allN_iff.mp h) i hi
  exact ⟨a,⟨_,hu.1,(congrArg digits hu.2).trans he⟩,hle⟩

def fitTag (u v w : ℕ) : Bool :=
  ((8 ≤ w) && (w+8 ≤ u+v)) || ((u+v ≤ w+8) && (w ≤ 8))

def pairOK (C : Book) (i j t : ℕ) : Bool :=
  (t<C.size) && fitTag (C.tag i) (C.tag (C.p+j)) (C.tag t) &&
    contained (C.word i) (C.word (C.p+j)) (C.word t)

def checkRow (C : Book) (i cert : ℕ) : Bool :=
  allN (fun j => C.pairOK i j (key cert j)) C.n

def rowWitness (C : Book) (i : ℕ) : Prop := ∃ cert, C.checkRow i cert

def hasRows (C : Book) := ∀ i<C.p, C.rowWitness i

lemma Sound.complete (h : C.Sound k M) (hR : C.hasRows) : CompletePairs k C.pool := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨l,hl,rfl⟩ hp hn
  have hi' := h.pos_id hi hp
  obtain ⟨hl₁,hl₂⟩ := h.neg_id hl hn
  let j := l-C.p
  have hj : j<C.n := by unfold j;omega
  obtain ⟨r,hr⟩ := hR i hi'
  have hs : C.pairOK i j (key r j) := allN_iff.mp hr _ hj
  let t := key r j
  have ht : t<C.size ∧ fitTag (C.tag i) (C.tag l) (C.tag t) ∧
      contained (C.word i) (C.word l) (C.word t) := by
    simpa only [pairOK,show C.p+j=l by unfold j;omega,
      Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using hs
  refine ⟨C.item t,⟨t,ht.1,rfl⟩,
    digits_le (h.small _ hi) (h.small _ hl) (h.small _ ht.1) ht.2.2,?_⟩
  rw [h.tags _ ht.1,h.tags _ hi,h.tags _ hl]
  have hf := ht.2.1
  simp only [fitTag,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq] at hf
  unfold Fits
  omega

end Book

namespace Book
variable {C : Book} {M n : ℕ}

/-- Chunking at theorem boundaries bounds memory use by the kernel. -/
def ItemsTo (C : Book) (k M n : ℕ) := ∀ i<n, C.checkAt k M i = true
def RowsTo (C : Book) (n : ℕ) := ∀ i<n, C.rowWitness i

lemma items_zero (C : Book) (k M : ℕ) : C.ItemsTo k M 0 := by
  intro i hi; omega

lemma ItemsTo.extend (h : C.ItemsTo k M n) (m : ℕ)
    (hc : allN (fun j => C.checkAt k M (n+j)) m) : C.ItemsTo k M (n+m) := by
  intro i hi
  by_cases h' : i<n
  · exact h i h'
  have hh := allN_iff.mp hc (i-n) (by omega)
  rwa [Nat.add_sub_of_le (by omega : n≤i)] at hh

lemma ItemsTo.sound (h : C.ItemsTo k M C.size) : C.Sound k M :=
  sound_of_check (allN_iff.mpr h)

lemma rows_zero (C : Book) : C.RowsTo 0 := by intro i hi;omega

lemma RowsTo.next (h : C.RowsTo n) (t : ℕ) (hc : C.checkRow n t) : C.RowsTo (n+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
  · exact ⟨t,hc⟩
  exact h i hl

lemma from_checks {source : ℕ → ℕ} {m refs : ℕ}
    (hs : C.ItemsTo k M C.size) (hr : C.RowsTo C.p)
    (hl : C.links source m refs)
    (hA : Covers k {a | ∃ i<m, digits (source i) = a}) :
    GoodSet (k+1) M C.neutral :=
  hs.sound.bounds (linked hl hA) (hs.sound.complete hr)

end Book

def seed (i : ℕ) := 2^(4*(i+1))

lemma digits_seed : ∀ i : Fin 31, ∀ j : Fin 32,
    digits (seed i.val) j = if j.val = i.val+1 then 1 else 0 := by
  decide +kernel

lemma seed_covers : Covers 1 {a | ∃ i<31, digits (seed i) = a} := by
  intro x hx hp _
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! he
    have hz : x = 0 := funext fun i => Nat.eq_zero_of_le_zero (he i)
    simp [hz,tot] at hp
  have hne : j ≠ 0 := by intro he; subst j; omega
  have hne' : j.val ≠ 0 := by intro he;exact hne (Fin.ext he)
  let i : Fin 31 := ⟨j.val-1,by omega⟩
  have hi : i.val+1=j.val := by unfold i; simp; omega
  refine ⟨_,⟨i.val,i.isLt,rfl⟩,?_⟩
  intro l
  rw [digits_seed,hi]
  split
  · rename_i h
    exact (Fin.ext h).symm ▸ hj
  exact Nat.zero_le _

section Return
variable {s M : ℕ}

lemma write_bits (s : ℕ) (p : Fin s → Bool) :
    ∃ j < 2^s, ∀ i : Fin s, j.testBit i.val = p i := by
  induction s with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨j,hj,h⟩ := ih (fun i => p i.succ)
    refine ⟨Nat.bit (p 0) j,?_,?_⟩
    · rw [Nat.bit_val,pow_succ]
      cases (p 0) <;> simp <;> omega
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (h i)

def readBits (s : ℕ) (j : Fin 32) (i : Fin s) := j.val.testBit i.val

lemma encodes_bits (hs : s ≤ 5) :
    ∃ g : (Fin s → Bool) → Fin 32, (∀ p, readBits s (g p) = p) ∧ ∀ p, (g p).val < 2^s := by
  have hh : 2^s ≤ 32 := Nat.pow_le_pow_right (by decide) hs
  let g : (Fin s → Bool) → Fin 32 := fun p =>
    ⟨Classical.choose (write_bits s p), (Classical.choose_spec (write_bits s p)).1.trans_le hh⟩
  exact ⟨g,fun p => funext (Classical.choose_spec (write_bits s p)).2,
    fun p => (Classical.choose_spec (write_bits s p)).1⟩

lemma read_row (x : Vec) (i : Fin s) :
    row (incidence (Fin s)) (relabel (readBits s) x) i = row b x i.val := by
  rw [row_relabel]
  rfl

def cut (x : Vec) : Vec := fun j => if j=0 then 0 else x j

lemma cut_le (x : Vec) : cut x ≤ x := by
  intro j
  unfold cut
  split
  · exact Nat.zero_le _
  exact le_rfl

lemma cut_row (x : Vec) (i : ℕ) : row b (cut x) i = row b x i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=0
  · subst j
    simp [b]
  simp [cut,h]

lemma positive_degree (h0 : x 0 = 0) (hp : 0 < tot x) (hx : Good s x)
    (hh : ∀ j ∈ used x, j.val < 2^s) : 0 < row b x 0 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  have hh' := hh j (Nat.pos_of_ne_zero hj)
  have hbit : ∃ i<s, j.val.testBit i := by
    by_contra! hn
    have he : j.val=0 := by
      apply Nat.zero_of_testBit_eq_false
      intro i
      rcases lt_or_ge i s with hi|hi
      · simpa using hn i hi
      exact Nat.testBit_lt_two_pow (hh'.trans_le (Nat.pow_le_pow_right (by omega) hi))
    exact hj ((congrArg x (show j=0 from Fin.ext he)).trans h0)
  obtain ⟨i,hi,he⟩ := hbit
  rw [← hx _ hi]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨j,Finset.mem_univ _,by simp [b,he,Nat.pos_of_ne_zero hj]⟩

lemma to_tiny (hs : s ≤ 5) (hp : 0<s) (h : Book.GoodSet s M A) :
    TinyBound (incidence (Fin s)) M := by
  classical
  intro y e he hy
  obtain ⟨g,hg,hcard⟩ := encodes_bits hs
  let v := relabel g y
  have hf : relabel (readBits s) v = y := relabel_section _ _ _ (fun p _ => hg p)
  have hr (i) (hi : i<s) : row b (cut v) i=e := by
    rw [cut_row,← read_row v (⟨i,hi⟩ : Fin s),hf]
    exact hy _
  have hu : Good s (cut v) := fun i hi => (hr i hi).trans (hr 0 hp).symm
  have hv : 0<tot (cut v) := by
    by_contra! hn
    have hh := hr 0 hp
    rw [tot_of_eq (Nat.eq_zero_of_le_zero hn),row_zero] at hh
    omega
  obtain ⟨a,ha,hle⟩ := h.1 _ (by simp [cut]) hv hu
  obtain ⟨hpos,hgood,hm⟩ := h.2 a ha
  have hav := hle.trans (cut_le v)
  have hsub : ∀ j ∈ used a, j.val < 2^s := by
    intro j hj
    obtain ⟨p,_,hh⟩ := relabel_used (show j ∈ used (relabel g y) from lt_of_lt_of_le hj (hav j))
    rw [← hh]
    exact hcard p
  have ha0 : a 0=0 := by simpa [cut] using hle 0
  refine ⟨_,positive_degree ha0 hpos hgood hsub,hm,relabel (readBits s) a,?_,?_⟩
  · rw [← hf]
    intro p
    unfold relabel
    apply Finset.sum_le_sum
    intro j _
    split
    · exact hav j
    exact le_rfl
  intro i
  rw [read_row,hgood i.val i.isLt]

end Return

lemma tiny_one : TinyBound (incidence (Fin 1)) 1 := by
  intro x e he hx
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hx 0).trans_ne he.ne')
  have h' : incidence (Fin 1) 0 j * x j ≠ 0 := hj
  have h₁ : 0 < x j := Nat.pos_of_ne_zero (right_ne_zero_of_mul h')
  have h₂ : incidence (Fin 1) 0 j = 1 := by
    have := binary_incidence (Fin 1) 0 j
    have := left_ne_zero_of_mul h'
    omega
  refine ⟨1,by decide,le_rfl,copies j 1,?_,?_⟩
  · intro l
    by_cases h : l=j
    · subst l; simp [copies]; omega
    simp [copies,h]
  intro i
  rw [Subsingleton.elim i 0,row_copies,h₂,mul_one]

end BinaryDiscrepancy.Tiny
