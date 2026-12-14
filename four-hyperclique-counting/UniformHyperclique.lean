module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import SharpHyperclique
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Encodable.Pi
public import Modular

@[expose] public section
set_option backward.privateInPublic true


set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 750000

/- Part: Run -/
section
/-!
Strict indexed-array cost semantics. `val` is extensional: a returned function
of a finite index is a materialised array, not an instruction to recompute it.
`tab` allocates one array and writes all entries; `fold` forms one accumulator.
All generators below have explicit loops. Read, write, multiply, add, and
array/accumulator allocation are charged, before the common per-event surcharge
for address arithmetic, modular arithmetic and loop control.
-/
namespace HCU
variable {A B C R : Type}

namespace Run

variable [Fintype A] {n : ℕ}
theorem tab_bound {f : A → Run B} (h : ∀ a, (f a).ticks ≤ n) :
    (tab f).ticks ≤ 1+Fintype.card A * (n+1) := by
  apply Nat.add_le_add_left
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => Nat.add_le_add_right (h a) 1)).trans
    (le_of_eq (by simp))

theorem fold_bound [AddCommMonoid R] {f : A → Run R} (h : ∀ a, (f a).ticks ≤ n) :
    (fold f).ticks ≤ 1+Fintype.card A * (n+1) :=
  tab_bound h

theorem link_bound {x : Run B} {f : B → Run C} {m : ℕ}
    (h : x.ticks ≤ n) (k : ∀ a, (f a).ticks ≤ m) :
    (link x f).ticks ≤ n+m :=
  Nat.add_le_add h (k x.val)
end Run
end HCU

end

/- Part: Sort -/
section
/-!
The public computation of the grouping permutation. Ranks use the original
coordinate to break ties. Transposition spreads sorted entries round-robin.
No search over permutations or subsets is used.
-/
namespace HCU.Sort
variable {d m b ℓ U : ℕ}

lemma sorted_mono (w : Fin d → ℕ) {x y : Fin d} (h : x ≤ y) :
    w (sorted w x) ≤ w (sorted w y) := by
  by_contra! hn
  have e := pos_lt w (key_lt w hn)
  change (sorted w).symm (sorted w y) < (sorted w).symm (sorted w x) at e
  simp only [Equiv.symm_apply_apply] at e
  exact h.not_gt e

def deal (w : Fin (m*b) → ℕ) := (transposed m b).trans (sorted w)

def load (w : Fin (m*b) → ℕ) (i : Fin m) := ∑ k, w (deal w (i,k))

lemma spread (w : Fin (m*b) → ℕ) {L : ℕ} (h : ∀ t, w t ≤ L) (i j : Fin m) :
    load w i ≤ load w j + L := by
  cases b with
  | zero => simp [load]
  | succ b =>
    have hx : (∑ k : Fin b, w (deal w (i,k.castSucc))) ≤ ∑ k : Fin b, w (deal w (j,k.succ)) := by
      apply Finset.sum_le_sum
      intro k _
      apply sorted_mono
      change i.val + m * k.val ≤ j.val + m * (k.val + 1)
      rw [Nat.mul_succ]
      omega
    unfold load
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun k => w (deal w (j,k)))]
    have e := h (deal w (i, Fin.last b))
    omega

lemma balanced (w : Fin (m*b) → ℕ) {L T : ℕ} (hw : ∀ t, w t ≤ L)
    (h : ∑ t, w t ≤ m*b*T) (i : Fin m) :
    load w i ≤ b*T + L := by
  have eq : ∑ j : Fin m, load w j = ∑ t, w t := by
    rw [← (deal w).sum_comp w, Fintype.sum_prod_type]
    rfl
  by_contra! bad
  have : Nonempty (Fin m) := ⟨i⟩
  have hh : (∑ _j : Fin m, b*T) < ∑ j : Fin m, load w j := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    have := spread w hw i j
    omega
  rw [eq] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_assoc] at hh
  exact h.not_gt hh

def slab (w : Fin (ℓ*U*b) → ℕ) : (Fin ℓ × Fin U) × Fin b ≃ Fin (ℓ*U*b) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans (deal w)

theorem slab_bound (w : Fin (ℓ*U*b) → ℕ) {T : ℕ} (hw : ∀ t, w t ≤ b)
    (h : ∑ t, w t ≤ ℓ*U*b*T) (i : Fin ℓ × Fin U) :
    ∑ k, w (slab w (i,k)) ≤ b*(T+1) := by
  rw [Nat.mul_succ]
  exact balanced w hw h (finProdFinEquiv i)

end HCU.Sort

end

/- Part: Bits -/
section

/-!
A word-level implementation of residue multiplication; the only arithmetic
for residues is addition, comparison, subtraction, a shift and a bit test.
`ticks` here counts word events. One can instead charge each such event
linearly in the width of a word.
-/
namespace HCU.Bits
open Run
variable {M w : ℕ} [NeZero M]

def add (M x y : ℕ) : Run ℕ :=
  let z := x+y
  ⟨if z < M then z else z-M,3⟩

lemma add_eq (x y : ZMod M) : (add M x.val y.val).val = (x+y).val := by
  unfold add
  dsimp only
  split
  · exact (ZMod.val_add_of_lt (by assumption)).symm
  · exact (ZMod.val_add_of_le (by omega)).symm

lemma add_width (h : M ≤ 2^w) (x y : ZMod M) : x.val+y.val < 2^(w+1) := by
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  rw [pow_succ]
  omega

def times (M : ℕ) : ℕ → ℕ → ℕ → Run ℕ
  | 0, _, _ => fetch 0
  | w+1, x, y =>
    link (add M x x) fun u =>
    link (fetch (y/2)) fun v =>
    link (times M w u v) fun z =>
    link (fetch (if y%2 = 0 then 0 else x)) fun t => add M z t

lemma times_ticks (M w x y : ℕ) : (times M w x y).ticks = 8*w+1 := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    simp only [times,link,fetch,add,ih]
    omega

lemma times_eq (x : ZMod M) (y : ℕ) (hy : y < 2^w) :
    (times M w x.val y).val = (x*(y:ZMod M)).val := by
  induction w generalizing x y with
  | zero =>
    have hy0 : y=0 := by simp at hy; exact hy
    simp [times,fetch,hy0]
  | succ w ih =>
    have hhalf : y/2 < 2^w := by rw [pow_succ] at hy; omega
    have he : (if y%2=0 then 0 else x.val) = (x*(↑(y%2):ZMod M)).val := by
      rcases (by omega : y%2=0 ∨ y%2=1) with h|h <;> simp [h]
    simp only [times,link,fetch,add_eq,ih _ _ hhalf,he]
    have hy' : ((y:ℕ):ZMod M) = 2*(↑(y/2):ZMod M) + (↑(y%2):ZMod M) := by
      have h := congrArg (fun i : ℕ => (i:ZMod M)) (Nat.div_add_mod y 2).symm
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
    rw [hy']
    exact congrArg ZMod.val (by ring)

theorem kernels (h : M ≤ 2^w) (x y : ZMod M) :
    (add M x.val y.val).val = (x+y).val ∧ (times M w x.val y.val).val = (x*y).val ∧
      x.val+y.val < 2^(w+1) ∧ (times M w x.val y.val).ticks = 8*w+1 := by
  have hx := times_eq x y.val ((ZMod.val_lt y).trans_le h)
  rw [ZMod.natCast_zmod_val] at hx
  exact ⟨add_eq x y,hx,add_width h x y,times_ticks _ _ _ _⟩

theorem power_eq (a i : ℕ) : (power a i).val = a^i ∧ (power a i).ticks = i+1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    simp [power,link,fetch,ih.1,ih.2,pow_succ]

def readDigit (a i x : ℕ) :=
  link (power a i) fun p => link (fetch (x/p)) fun u => fetch (u%a)

theorem readDigit_eq (a i x : ℕ) :
    (readDigit a i x).val = x/a^i%a ∧ (readDigit a i x).ticks = i+3 := by
  simp [readDigit,link,fetch,(power_eq a i).1,(power_eq a i).2]

theorem size_eq (a n : ℕ) (ha : 1 < a) :
    (size a n ha).val = Nat.log a n + 1 ∧ (size a n ha).ticks = 2*Nat.log a n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [size]
    split
    · rename_i e
      simp [fetch,Nat.log_eq_zero_iff.mpr (Or.inl e)]
    · rename_i e
      have hh := ih (n/a) (Nat.div_lt_self (by omega) ha)
      simp only [link,fetch,hh.1,hh.2,Nat.log_of_one_lt_of_le ha (le_of_not_gt e)]
      exact ⟨trivial, by ring⟩

end HCU.Bits

end

/- Part: Plan -/
section

namespace HCU
open Run Fintype HC4
variable {d b ℓ U W H : ℕ}
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

/-- Proof-only wrappers preserve values in registers; they perform no search. -/
def certify {A B : Type} (x : Run A) (f : (a : A) → x.val = a → B) : Run B :=
  ⟨f x.val rfl,x.ticks⟩

namespace Plan

@[simp] lemma orient_val (s : Fin d → Channel W) : (orient s).val = direct s := rfl

lemma order_val (w : Fin d → ℕ) : (order w).val = Sort.sorted w :=
  Equiv.ext (fun i => Fin.ext (reorder_val w i))

lemma order_ticks (w : Fin d → ℕ) :
    (order w).ticks ≤ 10*(d+1)^2 := by
  simp only [order,keys,counts,reorder,Run.tab,fold,fetch,Finset.sum_const,
    Finset.card_univ,card_fin,smul_eq_mul]
  nlinarith

lemma layout_val (s : Fin (ℓ*U*b) → Channel W) :
    (layout ℓ U b H s).val =
      (direct s,Sort.slab (ℓ:=ℓ) (U:=U) (b:=b) (weights H s (direct s))) := by
  simp only [layout,link,orient_val,Run.tab,fetch,order_val]
  rfl

lemma layout_ticks (s : Fin (ℓ*U*b) → Channel W) :
    (layout ℓ U b H s).ticks ≤ 20*(ℓ*U*b+1)^2 := by
  simp only [layout,link,orient,Run.tab,fold,fetch,Finset.sum_const,Finset.card_univ,
    card_fin,smul_eq_mul]
  have ho := order_ticks (weights H s (direct s))
  change (1 + ℓ*U*b*(1+1) + 1) +
    (1+ℓ*U*b*(1+1)+((order (weights H s (direct s))).ticks+1)) ≤ _
  nlinarith

theorem valid (s : Fin (ℓ*U*b) → Channel W) (hw : W ≤ 2*H) (hb : 4*H+2 ≤ b)
    (i : Bundle ℓ U) :
    good H (fun j => s ((layout ℓ U b H s).val.2 (i,j))) (direct s) := by
  rw [layout_val]
  have he := Sort.slab_bound (ℓ:=ℓ) (U:=U) (b:=b) (T:=2*H+1) (weights H s (direct s))
    (fun t => (budget_ub (s t) (direct s) hw).trans hb) (budget_sum s hw) i
  exact he

end Plan
end HCU

end

/- Part: Scatter -/
section

/-!
One label of a fixed length and its bitwise extension. At variable length the
only variable work here is digit expansion, fixed lookups, and array writes.
In particular we do not search for a sphere of length depending on n.
-/
namespace HCU
open Fintype HC4
variable {n a p q m D d : ℕ} {I J R : Type}
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

lemma mem_faces (i : Face (Fin n)) : i ∈ faces n :=
  List.mem_map.mpr ⟨faceIndex n i, by simp, (faceIndex n).symm_apply_apply i⟩

@[simp] lemma faces_length (n : ℕ) : (faces n).length = n^3 := by
  simp only [faces,List.length_map,List.length_finRange]
  ring

section Writes
variable [DecidableEq J] (h : I → J) (v : I → R)

lemma untouched (j : J) (t : J → R) (xs : List I) (hj : ∀ i ∈ xs, j ≠ h i) :
    writes h v t xs j = t j := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [writes,List.foldl_cons,← writes,ih _ (fun i hi => hj i (List.mem_cons_of_mem _ hi))]
    exact Function.update_of_ne (hj x (by simp)) _ _

lemma hit (hh : Function.Injective h) (i : I) (t : J → R) (xs : List I) (hi : i ∈ xs) :
    writes h v t xs (h i) = v i := by
  induction xs generalizing t with
  | nil => simp at hi
  | cons x xs ih =>
    rw [writes,List.foldl_cons,← writes]
    by_cases e : i ∈ xs
    · exact ih _ e
    · obtain rfl : i=x := (List.mem_cons.mp hi).resolve_right e
      rw [untouched h v (h i) _ xs (fun j hj he => e ((hh he).symm ▸ hj)),Function.update_self]

end Writes

variable [CommRing R]

theorem scatter_eq (addr : Face (Fin n) → Face (Words q d))
    (ha : Function.Injective addr) (A : Table (Fin n) R) :
    (scatter addr A).val = extension addr A := by
  funext x y z
  change writes addr (fun i => A i.1 i.2.1 i.2.2) 0 (faces n) (x,y,z) =
    Function.extend addr (fun i => A i.1 i.2.1 i.2.2) 0 (x,y,z)
  by_cases h : (x,y,z) ∈ Set.range addr
  · obtain ⟨i,hi⟩ := h
    rw [← hi,hit _ _ ha _ _ _ (mem_faces i),ha.extend_apply]
  · rw [untouched _ _ _ _ _ (fun i _ e => h ⟨i,e.symm⟩),Function.extend_apply' _ _ _ h]

theorem scatter_map {R' : Type} [CommRing R'] (f : R →+* R')
    (addr : Face (Fin n) → Face (Words q d))
    (ha : Function.Injective addr) (A : Table (Fin n) R) :
    (scatter addr (fun i j k => f (A i j k))).val =
    fun x y z => f ((scatter addr A).val x y z) := by
  rw [scatter_eq _ ha,scatter_eq _ ha]
  funext x y z
  unfold extension
  by_cases h : (x,y,z) ∈ Set.range addr
  · obtain ⟨i,hi⟩ := h
    rw [← hi,ha.extend_apply,ha.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

lemma scatter_bound {ℓ U b rank : ℕ} (addr : Face (Fin n) → Face (Words q d))
    (ha : Function.Injective addr) (A : Table (Fin n) R)
    (e : Words q d ≃ XGrid ℓ U q b) (hr : card (Source q b U) ≤ rank) :
    (scatter addr A).ticks ≤ 1+4*rank^ℓ := by
  have hm : card (Face (Words q d)) ≤ rank^ℓ := by
    rw [card_congr (pack e e),card_fun,card_fin]
    exact Nat.pow_le_pow_left hr _
  have hn : n^3 ≤ rank^ℓ := by
    refine le_trans ?_ ((card_le_of_injective _ ha).trans hm)
    simp only [Face,card_prod,card_fin]
    exact le_of_eq (by ring)
  change 1+card (Face (Words q d)) + (faces n).length*3 ≤ _
  rw [faces_length]
  omega

end HCU

end

/- Part: Address -/
section

/-!
A mechanically checked implementation of the variable-length product indices.
Coordinates are low order first. Each homogeneous length-d product uses one of
the fixed codebooks e on a single letter. No length-dependent permutation is
assumed to be available.
-/
namespace HCU.Address
open Run HC4 Fintype
variable {a b d m n : ℕ} {A B R : Type}
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def word (e : A ≃ Fin a) (d : ℕ) : (Fin d → A) ≃ Fin (a^d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin d)) e).trans finFunctionFinEquiv

def encode (e : A ≃ Fin a) (x : Fin d → A) : Run ℕ :=
  fold fun i => times (fetch (e (x i)).val) (Bits.power a i.val)

def decode (_e : A ≃ Fin a) (d : ℕ) (v : Fin (a^d)) : Run (Fin d → ℕ) :=
  Run.tab (fun i => Bits.readDigit a i.val v.val)

theorem encode_eq (e : A ≃ Fin a) (x : Fin d → A) :
    (encode e x).val = (word e d x).val := by
  change (∑ i : Fin d, (e (x i)).val * (Bits.power a i.val).val) =
    ∑ i, (e (x i)).val * a^i.val
  exact Finset.sum_congr rfl (fun i _ => by rw [(Bits.power_eq _ _).1])

theorem decode_eq (e : A ≃ Fin a) (d : ℕ) (v : Fin (a^d)) (i : Fin d) :
    (decode e d v).val i = (e ((word e d).symm v i)).val := by
  change (Bits.readDigit a i.val v.val).val =
    (e (e.symm (finFunctionFinEquiv.symm v i))).val
  rw [Equiv.apply_symm_apply]
  exact (Bits.readDigit_eq _ _ _).1

theorem encode_ticks (e : A ≃ Fin a) (x : Fin d → A) :
    (encode e x).ticks ≤ 1+d*(d+4) := by
  refine (fold_bound (n:=d+3) (fun i => ?_)).trans ?_
  · simp only [times,fetch,(Bits.power_eq a i.val).2]
    omega
  · rw [card_fin]

theorem decode_ticks (e : A ≃ Fin a) (d : ℕ) (v : Fin (a^d)) :
    (decode e d v).ticks ≤ 1+d*(d+4) := by
  refine (tab_bound (n:=d+3) (fun i => ?_)).trans ?_
  · rw [(Bits.readDigit_eq _ _ _).2]; omega
  · rw [card_fin]

theorem decode_pad (h : n ≤ a^m) (i : Fin n) (j : Fin m) :
    (Bits.readDigit a j.val i.val).val = (HCU.digits h i j).val :=
  (Bits.readDigit_eq _ _ _).1

/-- Dense rectangular slices, tuple layouts and Cartesian loops. -/
def prodIndex (e : A ≃ Fin a) (f : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv

theorem prodIndex_val (e : A ≃ Fin a) (f : B ≃ Fin b) (x : A) (y : B) :
    (prodIndex e f (x,y)).val = (f y).val+b*(e x).val := rfl

theorem prodIndex_inv (e : A ≃ Fin a) (f : B ≃ Fin b) (i : Fin (a*b)) :
    (e ((prodIndex e f).symm i).1).val = i.val/b ∧
    (f ((prodIndex e f).symm i).2).val = i.val%b := by
  change (e (e.symm i.divNat)).val = _ ∧ (f (f.symm i.modNat)).val = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem input_cell (j : Fin 4) (x y z : Fin n) :
    (inputIndex n (j,x,y,z)).val = z.val + n*y.val + (n*n) * x.val + (n*(n*n))*j.val := rfl

/-- Implementation of finite quantification by counting mixed-radix addresses. -/
lemma dense_sum [Fintype A] [AddCommMonoid R] (e : A ≃ Fin a) (f : A → R) :
    ∑ x, f x = ∑ i : Fin a, f (e.symm i) := (e.symm.sum_comp f).symm

lemma dense_fold [Fintype A] [AddCommMonoid R] (e : A ≃ Fin a) (f : A → Run R) :
    (fold f).val = (fold (fun i => f (e.symm i))).val ∧
    (fold f).ticks = (fold (fun i => f (e.symm i))).ticks := by
  exact ⟨dense_sum e (fun i => (f i).val),
    congrArg (1+·) (dense_sum e (fun i => (f i).ticks+1))⟩

lemma dense_tab [Fintype A] (e : A ≃ Fin a) (f : A → Run R) :
    (Run.tab f).val = fun x => (Run.tab (fun i => f (e.symm i))).val (e x) := by
  funext x
  simp only [Run.tab,Equiv.symm_apply_apply]

lemma dense_tab_ticks [Fintype A] (e : A ≃ Fin a) (f : A → Run R) :
    (Run.tab f).ticks = (Run.tab (fun i => f (e.symm i))).ticks :=
  congrArg (1+·) (dense_sum e (fun i => (f i).ticks+1))

/-- A recursive slice requires just a base and a stride; no row is copied. -/
lemma cons_view (e : A ≃ Fin a) (x : A) (v : Fin d → A) :
    (word e (d+1) (consA x v)).val = (e x).val + a*(word e d v).val := by
  change (∑ i, (e (consA x v i)).val * a^i.val) = (e x).val + a*∑ i, (e (v i)).val * a^i.val
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [consA,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,
    mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The matrix-address argument is at most rank^d throughout the sweep. -/
lemma sweep_address {rank t : ℕ} (e : A ≃ Fin a) (ha : a ≤ rank)
    (ht : t ≤ d) (hr : 0 < rank) (x : Fin t → A) :
    (word e t x).val < rank^d :=
  (word e t x).isLt.trans_le
    ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hr ht))

end HCU.Address

end

/- Part: Sweep -/
section

namespace HCU
open Run Fintype
open HC4
variable {A B C K R : Type} [CommRing R]
    [Fintype A] [Fintype B] [Fintype C] {r d : ℕ}
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

theorem sweep_eq (W : Fin d → A → B → R) (v : (Fin d → A) → R) :
    (sweep W v).val = transform W v := by
  induction d with
  | zero =>
    funext y
    simp [sweep,Run.tab,fetch,transform]
    exact congrArg v (Subsingleton.elim _ _)
  | succ d ih =>
    funext y
    rw [transform_succ]
    simp only [sweep,link,Run.tab,fold,times,fetch,ih]

theorem sweep_bound (hr : 0 < r) (ha : card A ≤ r) (hb : card B ≤ r)
    (W : Fin d → A → B → R) (v : (Fin d → A) → R) : (sweep W v).ticks ≤ sw d r := by
  induction d with
  | zero => simp [sweep,Run.tab,fetch,sw]
  | succ d ih =>
    rw [sweep]
    refine (link_bound (n:=1+card A*(sw d r+1)) (m:=1+card (Fin (d+1) → B)*(1+card A*(3+1)+1))
      (tab_bound (fun a => ih _ _)) (fun rows => tab_bound (fun y =>
      fold_bound (fun a => le_refl 3)))).trans ?_
    rw [card_fun,card_fin]
    refine (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) 1)
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) 1) 1)) 1)).trans ?_
    have h1 : 1 ≤ r^(d+1) := Nat.one_le_pow _ _ hr
    have h2 : r ≤ r^(d+1) := Nat.le_self_pow (Nat.succ_ne_zero d) _
    unfold sw
    rw [pow_succ] at h1 h2 ⊢
    nlinarith only [h1,h2,Nat.zero_le (r^d*r*r)]

theorem pair_eq (T : Fin d → A → A → C → R)
    (F G : Fin d → A → Fin r → R) (P : Fin d → Fin r → C → R)
    (v w : (Fin d → A) → R)
    (h : ∀ i x y z, T i x y z = ∑ j, F i x j * G i y j * P i j z) :
    (pair F G P v w).val = contract T v w := by
  rw [contract_transform T v w F G P h]
  simp only [pair,link,Run.tab,times,fetch,sweep_eq]

theorem pair_bound (hr : 0 < r) (ha : card A ≤ r) (hc : card C ≤ r)
    (F G : Fin d → A → Fin r → R) (P : Fin d → Fin r → C → R)
    (v w : (Fin d → A) → R) :
    (pair F G P v w).ticks ≤ 3 * sw d r + (1 + r^d*4) := by
  have he := (card_fin r).le
  unfold pair
  refine (link_bound (sweep_bound hr ha he F v) (fun x =>
    link_bound (sweep_bound hr ha he G w) (fun y =>
      link_bound (tab_bound (n:=3) (fun s => le_refl 3)) (fun z =>
      sweep_bound hr he hc P z)))).trans ?_
  rw [card_fun,card_fin,card_fin]
  exact le_of_eq (by ring)

/-- Naturality, used to move an integral localization computation to a modulus. -/
theorem sweep_map {R' : Type} [CommRing R'] (f : R →+* R')
    (W : Fin d → A → B → R) (v : (Fin d → A) → R) :
    (sweep (fun i x y => f (W i x y)) (fun x => f (v x))).val =
      fun y => f ((sweep W v).val y) := by
  funext y
  simp [sweep_eq,transform,map_sum,map_prod]

theorem pair_map {R' : Type} [CommRing R'] (f : R →+* R')
    (F G : Fin d → A → Fin r → R) (P : Fin d → Fin r → C → R)
    (v w : (Fin d → A) → R) :
    (pair (fun i x j => f (F i x j)) (fun i x j => f (G i x j))
      (fun i j z => f (P i j z)) (fun x => f (v x)) (fun y => f (w y))).val =
        fun z => f ((pair F G P v w).val z) := by
  funext z
  simp [pair,link,Run.tab,times,fetch,sweep_eq,transform,map_sum,map_prod]

end HCU

end

/- Part: Matrix -/
section

/-!
The fixed finite tensor coefficients form one read-only table. No table
dimension depends on n. We charge writes of both packed arrays explicitly.
-/
namespace HCU
open Run Fintype HC4
variable {N H W b r U q rank ℓ d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
set_option maxHeartbeats 950000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def law (T : WiredSource K q W b r) (k : Core K q W b U r rank) : Prop :=
  ∀ w x y z, layer T w x y z = ∑ i, k (w,Sum.inl x,i) *
    k (w,Sum.inr (Sum.inl y),i) * k (w,Sum.inr (Sum.inr z),i)

theorem code_exists {T : WiredSource K q W b r} (h : Fast T U rank) :
    ∃ k : Core K q W b U r rank, law T k := by
  choose F G P hfgp using h.decomp
  exact ⟨fun w => Sum.elim (F w.1) (Sum.elim (G w.1) (P w.1)) w.2.1 w.2.2,hfgp⟩

theorem multiply_eq (k : Core K q W b U r rank) (T : WiredSource K q W b r)
    (h : law T k) (p : Slab ℓ U b d) (t : Grid ℓ U (Tag b W))
    (A B : Arg q d K) (z : YGrid ℓ U r × Words q d × Words q d) :
    (multiply k p t A B).val (pack (gridEq q p) (Equiv.refl _) z) =
      mix A B (fun x y i => factors (gridEq q p) T t x y i) z := by
  simp only [multiply,link,Run.tab,fetch]
  rw [pair_eq (fun i => layer T (t i)) _ _ _ _ _ (fun i => h (t i))]
  exact contract_eq_mix (gridEq q p) T t (RingHom.id K) A B z

theorem multiply_map (a : R →+* S) (k : Core R q W b U r rank)
    (p : Slab ℓ U b d) (t : Grid ℓ U (Tag b W)) (A B : Arg q d R) :
    (multiply (a ∘ k) p t (fun x y z => a (A x y z))
      (fun x y z => a (B x y z))).val = fun z => a ((multiply k p t A B).val z) := by
  exact pair_map a (fun i x j => k (t i,Sum.inl x,j))
    (fun i y j => k (t i,Sum.inr (Sum.inl y),j))
    (fun i j z => k (t i,Sum.inr (Sum.inr z),j)) (packin (gridEq q p) A) (packin (gridEq q p) B)

theorem multiply_bound (k : Core R q W b U r rank) (p : Slab ℓ U b d)
    (t : Grid ℓ U (Tag b W)) (A B : Arg q d R) (hr : 0 < rank)
    (h₁ : card (Source q b U) ≤ rank) (h₂ : card (Dest q b U r) ≤ rank) :
    (multiply k p t A B).ticks ≤ mc ℓ rank := by
  have htab (C : Arg q d R) :
      (Run.tab (fun x => fetch (packin (gridEq q p) C x))).ticks ≤ 1+rank^ℓ*2 := by
    refine (tab_bound (n:=1) (fun x => le_refl _)).trans ?_
    rw [card_fun,card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _)) _
  unfold multiply mc
  refine (link_bound (htab A) (fun v => link_bound (htab B) (fun w =>
    pair_bound hr h₁ h₂ _ _ _ v w))).trans ?_
  exact le_of_eq (by ring)

lemma dot_eq (k : Core K q W b U r rank) (T : WiredSource K q W b r) (h : law T k)
    (p : Slab ℓ U b d) (s : Fin d → Channel W) (A B C D : Arg q d K) :
    (dot k p s A B C D).val = square A B C D
      (wick (sidevec p s true T (RingHom.id K)) (sidevec p s false T (RingHom.id K))) := by
  rw [square_dot]
  simp only [dot,link,fold,times,fetch,multiply_eq k T h,sidevec,RingHom.id_apply]
  rfl

def mapped (a : R →+* S) (A : Arg q d R) : Arg q d S := fun x y z => a (A x y z)

lemma dot_map (a : R →+* S) (k : Core R q W b U r rank) (p : Slab ℓ U b d)
    (s : Fin d → Channel W) (A B C D : Arg q d R) :
    (dot (a ∘ k) p s (mapped a A) (mapped a B) (mapped a C) (mapped a D)).val =
      a ((dot k p s A B C D).val) := by
  simp only [dot,link,fold,times,fetch,map_sum,map_mul]
  unfold mapped
  rw [multiply_map a k,multiply_map a k]

lemma dot_bound (k : Core R q W b U r rank) (p : Slab ℓ U b d)
    (s : Fin d → Channel W) (A B C D : Arg q d R) (hr : 0 < rank)
    (h₁ : card (Source q b U) ≤ rank) (h₂ : card (Dest q b U r) ≤ rank) :
    (dot k p s A B C D).ticks ≤ dc ℓ rank := by
  have hOut : card (YGrid ℓ U r × Words q d × Words q d) ≤ rank^ℓ := by
    rw [card_congr (pack (gridEq q p) (Equiv.refl (YGrid ℓ U r))),card_fun,card_fin]
    exact Nat.pow_le_pow_left h₂ _
  unfold dot dc
  refine (link_bound (multiply_bound k p _ A B hr h₁ h₂)
    (fun x => link_bound (multiply_bound k p _ C D hr h₁ h₂)
      (fun y => fold_bound (n:=3) (fun z => le_refl 3)))).trans ?_
  change mc ℓ rank + (mc ℓ rank + (1 + card (YGrid ℓ U r × Words q d × Words q d) * 4)) ≤ _
  omega

end HCU

end

/- Part: Word -/
section

namespace HCU
open Run Fintype HC4
variable {N H W b r U q rank ℓ d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

lemma oriented (k : Core K q W b U r rank) (f : Cross K q H W)
    (T : WiredSource K q W b r) (h : law T k) (ht : Splits f T)
    (p : Slab ℓ U b d) (s : Fin d → Channel W)
    (hp : ∀ i, good H (fun j => s (p (i,j))) (direct s))
    (A B C D : Arg q d K) :
    (if direct s then dot k p s A B C D else
      dot k p s (flipW A) (flipW D) (flipW C) (flipW B)).val =
       square A B C D (dword f (RingHom.id K) s) := by
  have hi := dword_grid ht (RingHom.id K) p s hp
  cases e : direct s with
  | false =>
    have he : turnW (dword f (RingHom.id K) s) =
        wick (sidevec p s true T (RingHom.id K)) (sidevec p s false T (RingHom.id K)) := by
      funext x y z v
      simpa only [turnW,e,Bool.false_eq_true,if_false] using hi x v z y
    rw [square_swap,he]
    exact dot_eq k T h p s _ _ _ _
  | true =>
    have he : dword f (RingHom.id K) s =
        wick (sidevec p s true T (RingHom.id K)) (sidevec p s false T (RingHom.id K)) := by
      funext x y z v
      simpa only [e,if_true] using hi x y z v
    rw [he]
    exact dot_eq k T h p s _ _ _ _

lemma word_eq (E : Engine K N H W b r U rank) (k : Core K (side N) W b U r rank)
    (h : law E.T k) (s : Fin (span U b ℓ) → Channel W)
    (A B C D : Arg (side N) (span U b ℓ) K) :
    (word (ℓ:=ℓ) H k s A B C D).val = square A B C D (dword E.f (RingHom.id K) s) := by
  have hp := Plan.valid (ℓ:=ℓ) (U:=U) (b:=b) s E.f.small E.hb
  have hor : (Plan.layout ℓ U b H s).val.1 = direct s := rfl
  simp only [word,link,hor]
  exact oriented k E.f E.T h E.valid _ s hp A B C D

lemma word_map (a : R →+* S) (H : ℕ) (k : Core R q W b U r rank)
    (s : Fin (span U b ℓ) → Channel W) (A B C D : Arg q (span U b ℓ) R) :
    (word (ℓ:=ℓ) H (a ∘ k) s (mapped a A) (mapped a B) (mapped a C) (mapped a D)).val =
      a ((word (ℓ:=ℓ) H k s A B C D).val) := by
  simp only [word,link]
  split
  · exact dot_map a k _ _ _ _ _ _
  · exact dot_map a k _ _ (flipW A) (flipW D) (flipW C) (flipW B)

lemma word_bound (H : ℕ) (k : Core R q W b U r rank) (s : Fin (span U b ℓ) → Channel W)
    (A B C D : Arg q (span U b ℓ) R) (hr : 0 < rank)
    (h₁ : card (Source q b U) ≤ rank) (h₂ : card (Dest q b U r) ≤ rank) :
    (word (ℓ:=ℓ) H k s A B C D).ticks ≤ wc (span U b ℓ) ℓ rank := by
  unfold word wc
  apply link_bound (Plan.layout_ticks _)
  intro ep
  split <;> exact dot_bound _ _ _ _ _ _ _ hr h₁ h₂

theorem outer_eq (E : Engine K N H W b r U rank)
    (k : Core K (side N) W b U r rank) (h : law E.T k)
    (A B C D : Arg (side N) (span U b ℓ) K) :
    (outer H ℓ k A B C D).val = quad A B C D := by
  rw [← square_quad,dword_sum E.f (RingHom.id K),square_sum A B C D (dword E.f (RingHom.id K))]
  exact Finset.sum_congr rfl (fun s _ => word_eq E k h s A B C D)

lemma outer_map (a : R →+* S) (H : ℕ) (k : Core R q W b U r rank)
    (A B C D : Arg q (span U b ℓ) R) :
    (outer H ℓ (a ∘ k) (mapped a A) (mapped a B) (mapped a C) (mapped a D)).val =
      a ((outer H ℓ k A B C D).val) := by
  simp only [outer,fold,map_sum]
  exact Finset.sum_congr rfl (fun s _ => word_map a H k s A B C D)

lemma outer_bound (H : ℕ) (k : Core R q W b U r rank)
    (A B C D : Arg q (span U b ℓ) R) (hr : 0 < rank)
    (h₁ : card (Source q b U) ≤ rank) (h₂ : card (Dest q b U r) ≤ rank) :
    (outer H ℓ k A B C D).ticks ≤ oc W (span U b ℓ) ℓ rank := by
  unfold outer oc
  refine (fold_bound (fun s => word_bound (ℓ:=ℓ) H k s A B C D hr h₁ h₂)).trans ?_
  rw [card_fun,chan_card,card_fin]

end HCU

end

/- Part: Analytic -/
section

/- Numerical lemmas: the exact saving and a reserve for the overhead. -/
noncomputable section
namespace HC4.Uniformity
open Real
variable {N H W b r U rank : ℕ} {K : Type} [Field K]
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-- The asymptotic constraint on the fixed tables can be checked exactly in ℕ. -/
theorem save_iff (hN : 2 ≤ N) (hr : 0 < rank) :
    (log (rank : ℝ) + (U:ℝ)*b*log (channels W) ≤ 3.7308*(U:ℝ)*b*log (seed N)) ↔
    rank^10000 * channels W^(10000*U*b) ≤ seed N^(37308*U*b) := by
  have hn : 0 < seed N := lt_trans Nat.zero_lt_one (seed_gt hN)
  have hw : 0 < channels W := by unfold channels; omega
  have hh :
      (rank^10000 * channels W^(10000*U*b) ≤ seed N^(37308*U*b)) ↔
      (rank:ℝ)^10000 * (channels W:ℝ)^(10000*U*b) ≤ (seed N:ℝ)^(37308*U*b) := by
    exact_mod_cast Iff.rfl
  rw [hh]
  conv_rhs => rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem save_nat (E : Engine K N H W b r U rank) :
    rank^10000 * channels W^(10000*U*b) ≤ seed N^(37308*U*b) :=
  (save_iff E.hN E.hR).mp E.save

lemma poly (m t a : ℕ) :
    (a*m+1)^t ≤ ((a+1)^t * t.factorial * 2^t)*2^m := by
  have h : a*m+1 ≤ (a+1)*(m+1) := by nlinarith
  refine (Nat.pow_le_pow_left h t).trans ?_
  rw [mul_pow]
  have hx := Nat.pow_succ_le_ascFactorial (m+1) t
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at hx
  have hy := hx.trans (Nat.mul_le_mul_left t.factorial (Nat.choose_le_two_pow (m+t) t))
  rw [pow_add] at hy
  exact (Nat.mul_le_mul_left _ hy).trans (le_of_eq (by ring))

lemma block_large (E : Engine K N H W b r U rank) : 2*N^2+3 ≤ block N U b := by
  have h1 := E.hU
  have h2 : 0 < b := by have := E.hb; omega
  unfold block width
  rw [span_times]
  exact Nat.le_mul_of_pos_left _ (show 0 < step U b by unfold step; positivity)

lemma radix_eq (N U b : ℕ) : radix N U b = capacity N U b ^ scale N := by
  unfold radix block width capacity
  rw [span_times,pow_mul]

lemma radix_gt (E : Engine K N H W b r U rank) : 1 < radix N U b := by
  rw [radix_eq]
  exact one_lt_pow₀ (capacity_gt E) (by unfold scale; omega)

lemma pad (E : Engine K N H W b r U rank) (n : ℕ) :
    n ≤ radix N U b ^ digits N U b n :=
  (Nat.lt_pow_succ_log_self (radix_gt E) n).le

lemma pad_le {n : ℕ} (hn : 0 < n) :
    radix N U b ^ digits N U b n ≤ radix N U b * n := by
  rw [digits,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

/-- Any fixed polynomial in the array word length can be absorbed. -/
theorem polynomial_overhead (E : Engine K N H W b r U rank) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      let ℓ := length N U b n
      let d := span U b ℓ
      (((d+1)^t * channels W^d * rank^ℓ:ℕ) : ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) := by
  let g := capacity N U b
  let P := (step U b + 1)^t * t.factorial * 2^t
  have hg₀ : 0 < radix N U b := Nat.zero_lt_of_lt (radix_gt E)
  have hP : 0 < P := by
    have ht := Nat.factorial_pos t
    unfold P; positivity
  refine ⟨(P:ℝ)*(radix N U b:ℝ)^(3.731:ℝ), by positivity,?_⟩
  intro n hn
  let m := scale N * digits N U b n
  have hl : length N U b n = 10000*m := by unfold length width m; ring
  have hp : (span U b (10000*m)+1)^t ≤ P*2^m := by
    rw [span_times]
    exact poly m t _
  have tot := Nat.mul_le_mul_right (rank^(10000*m))
    (Nat.mul_le_mul_right (channels W^span U b (10000*m)) hp)
  rw [Nat.mul_assoc P, Nat.mul_assoc P] at tot
  dsimp only
  rw [hl]
  refine (Nat.cast_le (α:=ℝ) |>.mpr tot).trans ?_
  rw [Nat.cast_mul P]
  refine (mul_le_mul_of_nonneg_left (cost_power E m) (Nat.cast_nonneg P)).trans ?_
  have hu : g^m ≤ radix N U b*n := by
    unfold m g
    rw [pow_mul,←radix_eq]
    exact pad_le hn
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    (by positivity)
  exact_mod_cast hu

end HC4.Uniformity
end

end

/- Part: Executor -/
section

/-!
End-to-end executor over a ring. The label and all coefficients are fixed before n.
The proof fields only justify finite bounds; they do not drive any branches.
-/
namespace HCU
open Run Fintype HC4
open HC4.Uniformity (radix block length dimension)
variable {N H W b r U q rank ℓ d n a m D p : ℕ} {K R S : Type}
    [Field K] [CommRing R] [CommRing S]
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

lemma exec_eq (E : Engine K N H W b r U rank)
    (k : Core K (side N) W b U r rank) (h : law E.T k)
    (L : Label (Fin n) (Fin m → Words p D))
    (e : ((Fin m → Words p D) × (Fin m → Words p D)) ↪ Words (side N) (span U b ℓ))
    (v : Input n → K) : (exec H ℓ k L e v).val = result v := by
  simp only [exec,link,scatter_eq _ (L.α_inj e),scatter_eq _ (L.β_inj e),
    scatter_eq _ (L.γ_inj e),scatter_eq _ (L.δ_inj e),outer_eq E k h]
  exact (tetra_quad L e _ _ _ _).symm

lemma exec_map (a : R →+* S) (H ℓ : ℕ) (k : Core R q W b U r rank)
    (L : Label (Fin n) (Fin m → Words p D))
    (e : ((Fin m → Words p D) × (Fin m → Words p D)) ↪ Words q (span U b ℓ))
    (v : Input n → R) : (exec H ℓ (a ∘ k) L e (a ∘ v)).val = a ((exec H ℓ k L e v).val) := by
  have hv (i : Fin 4) : HC4.tab (a ∘ v) i = fun x y z => a (HC4.tab v i x y z) := rfl
  simp only [exec,link,hv,scatter_map a _ (L.α_inj e),scatter_map a _ (L.β_inj e),
    scatter_map a _ (L.γ_inj e),scatter_map a _ (L.δ_inj e)]
  exact outer_map a H k _ _ _ _

lemma exec_bound (H ℓ : ℕ) (k : Core R q W b U r rank)
    (L : Label (Fin n) (Fin m → Words p D))
    (e : ((Fin m → Words p D) × (Fin m → Words p D)) ↪ Words q (span U b ℓ))
    (v : Input n → R) (hr : 0 < rank)
    (h₁ : card (Source q b U) ≤ rank) (h₂ : card (Dest q b U r) ≤ rank) :
    (exec H ℓ k L e v).ticks ≤ ec W (span U b ℓ) ℓ rank := by
  let g := gridEq q (slab ℓ U b)
  unfold exec ec
  refine (link_bound (scatter_bound _ (L.α_inj e) _ g h₁) (fun A =>
    link_bound (scatter_bound _ (L.β_inj e) _ g h₁) (fun B =>
    link_bound (scatter_bound _ (L.γ_inj e) _ g h₁) (fun C =>
    link_bound (scatter_bound _ (L.δ_inj e) _ g h₁) (fun D' =>
    outer_bound H k A B C D' hr h₁ h₂))))).trans ?_
  exact le_of_eq (by ring)

theorem labelTable_exists (E : Engine K N H W b r U rank) :
    Nonempty (LabelTable N U b) :=
  label_exists N _ _ (Uniformity.block_large E) le_rfl

theorem program_eq (E : Engine K N H W b r U rank) (hg : admissible N U b)
    (L : LabelTable N U b) (k : Core K (side N) W b U r rank) (h : law E.T k)
    (v : Input n → K) : (program H hg L k v).val = result v :=
  exec_eq E k h _ _ v

theorem program_map (a : R →+* S) (H : ℕ) (hg : admissible N U b)
    (L : LabelTable N U b) (k : Core R (side N) W b U r rank)
    (v : Input n → R) : (program H hg L (a ∘ k) (a ∘ v)).val =
      a ((program H hg L k v).val) := exec_map a H _ k _ _ v

lemma program_bound (H : ℕ) (hg : admissible N U b)
    (L : LabelTable N U b) (k : Core R (side N) W b U r rank)
    (v : Input n → R) (hr : 0 < rank)
    (h₁ : card (Source (side N) b U) ≤ rank) (h₂ : card (Dest (side N) b U r) ≤ rank) :
    (program H hg L k v).ticks ≤ ec W (span U b (length N U b n)) (length N U b n) rank :=
  exec_bound H _ k _ _ v hr h₁ h₂

end HCU

end

/- Part: Certificate -/
section

/-!
A finite rational start-up certificate. Every predicate below is checked using
only finite quantification and exact rational/integer arithmetic; no real
logarithms, unknown rank oracle or input length enter the search.
-/
namespace HCU.Cert
open Fintype HC4 Lemmata.FockCircuits
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {N H W b r U rank q : ℕ}

abbrev Factors (q H W : ℕ) :=
  ∀ (j : Channel W) (e : Bool), Fin q → Fin q → Fin (stateCount (budget H j e)) → ℚ
abbrev Parts (q W : ℕ) := Channel W → Fin q → Fin q → Fin q → Fin q → ℚ
abbrev BaseLabel (N U b : ℕ) := Fin (Uniformity.radix N U b) → Words (3*N) (Uniformity.block N U b)

abbrev Payload (N H W b r U rank : ℕ) :=
  Parts (side N) W × Factors (side N) H W × Factors (side N) H W ×
  WiredSource ℚ (side N) W b r × Core ℚ (side N) W b U r rank ×
  BaseLabel N U b × BaseLabel N U b × BaseLabel N U b

def consistent (D : Parts q W) (A B : Factors q H W) : Prop :=
  (∀ a b c d, ∑ j, D j a b c d = (if a=c then 1 else 0) * (if b=d then 1 else 0)) ∧
  (∀ j e a b c d, D j a b c d =
    ∑ k, A j e a (if e then b else d) k * B j e c (if e then d else b) k)

def splitting (H : ℕ) (D : Parts q W) (T : WiredSource ℚ q W b r) : Prop :=
  ∀ (s : Block b W) (e : Bool), good H s e → ∀ a u c v : Words q b,
    (∏ i, D (s i) (a i) (u i) (c i) (v i)) =
      ∑ k, T (s,e,true) a (if e then u else v) k *
         T (s,e,false) c (if e then v else u) k

def forcing (x y z : BaseLabel N U b) : Prop :=
  ∀ a b c, x a = x b → y a = y c → z b = z c → a = b ∧ b = c

def numerical (N H W b r U rank : ℕ) : Prop :=
  2 ≤ N ∧ 4*H+2 ≤ b ∧ 0 < U ∧ 0 < rank ∧ W ≤ 2*H ∧
  card (Source (side N) b U) ≤ rank ∧ card (Dest (side N) b U r) ≤ rank ∧
  rank^10000 * channels W^(10000*U*b) ≤ seed N^(37308*U*b)

def finiteLayer (T : WiredSource ℚ q W b r) (s : Fin U → Tag b W)
    (x y : Source q b U) (z : Dest q b U r) : ℚ :=
    ∏ i, (T (s i) (x i).1 (y i).1 (z i).1 *
      if (y i).2.1 = (x i).2.1 ∧ (y i).2.2 = (z i).2.1 ∧ (z i).2.2 = (x i).2.2 then 1 else 0)
lemma finiteLayer_eq (T : WiredSource ℚ q W b r) (s : Fin U → Tag b W)
    (x y : Source q b U) (z : Dest q b U r) :
    layer T s x y z = finiteLayer T s x y z := by
  unfold layer finiteLayer
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold wired
  split_ifs <;> rfl

instance lawDec (T : WiredSource ℚ q W b r) (k : Core ℚ q W b U r rank) :
    Decidable (law T k) :=
  decidable_of_iff
    (∀ s x y z, finiteLayer T s x y z = ∑ i, k (s,Sum.inl x,i) *
      k (s,Sum.inr (Sum.inl y),i) * k (s,Sum.inr (Sum.inr z),i))
    (by simp only [law,finiteLayer_eq])

def Valid (P : Payload N H W b r U rank) : Prop :=
  let (D,A,B,T,k,x,y,z) := P
  numerical N H W b r U rank ∧ consistent D A B ∧ splitting H D T ∧ law T k ∧
    forcing (N:=N) (U:=U) (b:=b) x y z

instance validDec (P : Payload N H W b r U rank) : Decidable (Valid P) := by
  rcases P with ⟨D,A,B,T,k,x,y,z⟩
  unfold Valid numerical consistent splitting forcing good
  dsimp only
  infer_instance

theorem existence :
    ∃ N H W b r U rank, ∃ P : Payload N H W b r U rank, Valid P := by
  obtain ⟨N,H,W,b,r,U,rank,⟨E⟩⟩ := engine_exists ℚ
  obtain ⟨k,hk⟩ := code_exists E.fast
  obtain ⟨L⟩ := labelTable_exists E
  exact ⟨N,H,W,b,r,U,rank,⟨E.f.D,E.f.A,E.f.B,E.T,k,L.a,L.b,L.c⟩,
    ⟨E.hN,E.hb,E.hU,E.hR,E.f.small,E.fast.rin,E.fast.rout,Uniformity.save_nat E⟩,
    ⟨E.f.identity,E.f.factor⟩,E.valid,hk,L.force⟩

/-- Soundness. Computation only needs the label and k after start-up. -/
def recover (P : Payload N H W b r U rank) (hp : Valid P) :
    Σ E : Engine ℚ N H W b r U rank,
      LabelTable N U b × {k : Core ℚ (side N) W b U r rank // law E.T k} := by
  rcases P with ⟨D,A,B,T,k,x,y,z⟩
  obtain ⟨⟨hN,hb,hU,hr,hw,hin,hout,hs⟩,⟨hi,hf⟩,ht,hk,hl⟩ := hp
  let f : Cross ℚ (side N) H W := ⟨hw,D,A,B,hi,hf⟩
  have fast : Fast T U rank := by
    refine ⟨hin,hout,fun s => ?_⟩
    exact ⟨fun x i => k (s,Sum.inl x,i),fun y i => k (s,Sum.inr (Sum.inl y),i),
      fun z i => k (s,Sum.inr (Sum.inr z),i),hk s⟩
  exact ⟨⟨f,T,ht,fast,hN,hb,hU,hr,(Uniformity.save_iff hN hr).mpr hs⟩,
    ⟨x,y,z,hl⟩,k,hk⟩

local instance boolPi (π : Bool → Type) [∀ i, Encodable (π i)] : Encodable (∀ i, π i) :=
  Encodable.ofEquiv (π false × π true)
    ⟨fun f => (f false,f true),fun x i => match i with | false => x.1 | true => x.2,
    fun f => by funext i; cases i <;> rfl,fun x => rfl⟩

abbrev Tape := Σ N H W b r U rank : ℕ, Payload N H W b r U rank
def Accept (z : Tape) : Prop :=
  match z with | ⟨_,_,_,_,_,_,_,payload⟩ => Valid payload

instance acceptDec (z : Tape) : Decidable (Accept z) := by
  rcases z with ⟨N,H,W,b,r,U,rank,P⟩
  exact validDec P

instance tapeCode : Encodable Tape := by unfold Tape; infer_instance

def accepted {X : Type} [Encodable X] (P : X → Prop) [DecidablePred P] (i : ℕ) :
    Option {z : X // P z} :=
  match (Encodable.decode i : Option X) with
  | none => none
  | some z => if h : P z then some ⟨z,h⟩ else none

lemma witness {X : Type} [Encodable X] (P : X → Prop) [DecidablePred P] (z : X) (hz : P z) :
    ∃ i, (accepted P i).isSome = true := by
  refine ⟨Encodable.encode z,?_⟩
  simp only [accepted,Encodable.encodek,dif_pos hz,Option.isSome_some]

def read : ℕ → Option {z : Tape // Accept z} :=
  @accepted Tape tapeCode Accept acceptDec

theorem success : ∃ i, (read i).isSome = true := by
  obtain ⟨N,H,W,b,r,U,rank,P,h⟩ := existence
  exact @witness Tape tapeCode Accept acceptDec ⟨N,H,W,b,r,U,rank,P⟩ h

/-- Deterministic increasing search. Its stopping index is independent of n. -/
def first : ℕ := Nat.find success

theorem first_ok : (read first).isSome = true := Nat.find_spec success
theorem no_earlier {i : ℕ} (h : i < first) : (read i).isSome = false :=
  Bool.eq_false_iff.mpr (Nat.find_min success h)

def seedData : {z : Tape // Accept z} := (read first).get first_ok

end HCU.Cert

end

/- Part: Residue -/
section

/-!
Exact integer outputs with bounded residues. Fixed rational coefficients are
cleared once. There is no map from a characteristic-zero field to a residue
ring here: correctness is transported through an integral localization.
-/
namespace HCU
open HC4 HC4.Modular Run Fintype
variable {N H W b r U rank n p D : ℕ} {I R S : Type} [Fintype I]
   [CommRing R] [CommRing S]
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def denom (k : I → ℚ) := ∏ i, (k i).den
def numer (k : I → ℚ) (i : I) : ℤ := (k i).num * (denom k / (k i).den : ℕ)

lemma denom_pos (k : I → ℚ) : 0 < denom k :=
  Finset.prod_pos (fun i _ => (k i).den_pos)

lemma numer_eq (k : I → ℚ) (i : I) : (numer k i : ℚ) = k i * denom k := by
  have h : (k i).den ∣ denom k :=
    Finset.dvd_prod_of_mem (fun i => (k i).den) (Finset.mem_univ i)
  rw [numer,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_assoc,
    ← Nat.cast_mul,Nat.mul_div_cancel' h]

def specialize (c : I → ℤ) (t : R) : I → R := fun i => (c i:R) * t

lemma specialize_map (a : R →+* S) (c : I → ℤ) (t : R) :
    a ∘ specialize c t = specialize c (a t) := by
  funext i
  simp [specialize]

lemma inputs_map (a : R →+* S) (v : Input n → ℕ) :
    a ∘ inputs R v = inputs S v := by
  funext i
  simp [inputs]

lemma specialize_test (E : Engine ℚ N H W b r U rank) (hg : admissible N U b)
    (L : LabelTable N U b) (k : Core ℚ (side N) W b U r rank) (h : law E.T k)
    (c : Core ℤ (side N) W b U r rank) (hc : ∀ i, (c i:ℚ) = k i * D)
    (hd : 0 < D) (t : R) (ht : (D : R)*t = 1) (v : Input n → ℕ) :
    (program H hg L (specialize c t) (inputs R v)).val = result (inputs R v) := by
  obtain ⟨f,hf⟩ := into_rat hd
  have he : f ∘ specialize c (inv D) = k := by
    funext i
    have hi := congrArg f (inv_spec D)
    rw [map_mul,map_one,map_natCast] at hi
    simp only [Function.comp_apply,specialize,map_mul,map_intCast,hc,mul_assoc,hi,mul_one]
  have hz : (program H hg L (specialize c (inv D)) (inputs (Loc D) v)).val =
      result (inputs (Loc D) v) := by
    apply hf
    rw [←program_map,result_map,he,program_eq E hg L k h]
  have hx : IsUnit ((Int.castRingHom R) (D:ℤ)) := by
    rw [map_natCast]
    exact ⟨⟨D,t,ht,(mul_comm _ _).trans ht⟩,rfl⟩
  let a : Loc D →+* R := IsLocalization.Away.lift (D:ℤ) hx
  have hi := congrArg a (inv_spec D)
  rw [map_mul,map_one,map_natCast] at hi
  have hit : a (inv D) = t := by
    calc
      _ = ((D:R) * t) * a (inv D) := by rw [ht,one_mul]
      _ = t := by rw [mul_comm (D:R) t,mul_assoc,hi,mul_one]
  have z := congrArg a hz
  rw [←program_map,result_map,specialize_map,hit,inputs_map] at z
  exact z

theorem solve_eq (E : Engine ℚ N H W b r U rank) (hg : admissible N U b)
    (L : LabelTable N U b) (k : Core ℚ (side N) W b U r rank) (h : law E.T k)
    (v : Data p n) :
    (solve H hg L (denom k) (numer k) v).val = count (interpret v) := by
  let D := denom k
  let B := bound p n
  let Z := ZMod (modSize D p n)
  have hc : count (interpret v) ≤ B := count_le (interpret v) (n^p)
    (fun i => Nat.lt_succ_iff.mp (v (inputIndex n i)).isLt)
  have hm : count (interpret v) < modSize D p n :=
    Nat.lt_succ_of_le (hc.trans (Nat.le_mul_of_pos_left _ (denom_pos k)))
  have e : (program H hg L (specialize (numer k) (-(B : Z))) (inputs Z (interpret v))).val =
      result (inputs Z (interpret v)) :=
    specialize_test E hg L k h (numer k) (numer_eq k) (denom_pos k) _
      (inverse_mod D B) (interpret v)
  change ((program H hg L (specialize (numer k) (-(B : Z))) (inputs Z (interpret v))).val).val = _
  rw [e,result_eq]
  convert ZMod.val_natCast_of_lt hm using 2
  simp [count,inputs]

lemma solve_bound (E : Engine ℚ N H W b r U rank) (hg : admissible N U b)
    (L : LabelTable N U b) (D : ℕ) (c : Core ℤ (side N) W b U r rank) (v : Data p n) :
    (solve H hg L D c v).ticks ≤ total N W b U r rank n := by
  unfold solve total
  refine link_bound (tab_bound (n:=3) (fun i => le_refl 3)) (fun k =>
    link_bound (program_bound H hg L k _ E.hR E.fast.rin E.fast.rout) (fun _ => le_refl 1))

end HCU

end

/- Part: Price -/
section

/-!
From operational array events to the final exponent. No Big-O equalities
on discarded terms: the fixed polynomial overhead is absorbed by the
strict gap in the engine certificate.
-/
namespace HCU
open HC4 HC4.Uniformity
variable {N H W b r U rank ℓ d n p : ℕ}
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

lemma dims (hU : 0 < U) (hb : 0 < b) (ℓ : ℕ) : ℓ ≤ span U b ℓ :=
  (Nat.le_mul_of_pos_right _ hU).trans (Nat.le_mul_of_pos_right _ hb)

lemma count_event {K P T d ℓ rank : ℕ} (hℓ : ℓ ≤ d) (hP : 0 < P) (hT : 0 < T) :
    1 + K * 4 + (4*(1+4*T)+(1+P*(20*(d+1)^2+
      (2*(2*(1+T*2)+(3*((10*(rank+1)*ℓ+3)*T)+(1+T*4)))+(1+T*4))+1))+1)+1
      ≤ (200*(rank+1)+4*K) * ((d+1)^2*P*T) := by
  let X := (d+1)^2*T
  have hh : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ht : T ≤ X := Nat.le_mul_of_pos_left _ hh
  have h₁ : 1 ≤ X := le_trans hT ht
  have hx : (d+1)^2 ≤ X := Nat.le_mul_of_pos_right _ hT
  have h₂ : ℓ*T ≤ X :=
    Nat.mul_le_mul_right _ (hℓ.trans (by nlinarith : d ≤ (d+1)^2))
  have hw : 20*(d+1)^2 + (2*(2*(1+T*2)+(3*((10*(rank+1)*ℓ+3)*T)+(1+T*4)))+(1+T*4))+1 ≤
      (140+60*rank)*X := by
    linarith only [h₁,ht,hx,h₂,Nat.mul_le_mul_left rank h₂,Nat.zero_le X]
  have h₃ : X ≤ P*X := Nat.le_mul_of_pos_left _ hP
  have h₄ : 1 ≤ P*X := h₁.trans h₃
  rw [show (d+1)^2*P*T = P*X by unfold X; ring]
  linarith only [Nat.mul_le_mul_left P hw,h₁,ht,h₃,h₄,Nat.mul_le_mul_left K h₄,
    Nat.zero_le (P*rank*X)]

def coeff (N W b U r rank : ℕ) := 200*(rank+1)+4*constants N W b U r rank

lemma total_le (E : Engine ℚ N H W b r U rank) (n : ℕ) :
    let ℓ := Uniformity.length N U b n
    let d := span U b ℓ
    total N W b U r rank n + 1 ≤ coeff N W b U r rank * ((d+1)^2*channels W^d*rank^ℓ) := by
  have hW : 0 < channels W := by unfold channels; omega
  exact count_event (dims E.hU (by have := E.hb; omega : 0 < b) _)
    (pow_pos hW _) (pow_pos E.hR _)

theorem charged_bound (E : Engine ℚ N H W b r U rank) (X t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      let ℓ := Uniformity.length N U b n
      let d := span U b ℓ
      ((X*(d+1)^t * (total N W b U r rank n + 1) : ℕ) : ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) := by
  obtain ⟨C,hC,h⟩ := polynomial_overhead E (t+2)
  let K := coeff N W b U r rank
  have hK : 0 < K := by unfold K coeff; omega
  refine ⟨(((X+1)*K:ℕ):ℝ)*C,by positivity,fun n hn => ?_⟩
  let ℓ := Uniformity.length N U b n
  let d := span U b ℓ
  have hj : X*(d+1)^t*(total N W b U r rank n + 1) ≤
      (X+1)*K*((d+1)^(t+2)*channels W^d*rank^ℓ) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ X)) (total_le E n)).trans ?_
    apply le_of_eq
    change (X+1)*(d+1)^t*(K*((d+1)^2*channels W^d*rank^ℓ)) = _
    rw [pow_add]
    ring
  refine (Nat.cast_le (α:=ℝ) |>.mpr hj).trans ?_
  rw [Nat.cast_mul]
  conv_rhs => rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n hn) (by positivity)

end HCU

end

/- Part: Width -/
section

namespace HCU
open HC4
variable {N H W b r U rank ℓ d n p : ℕ}
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- All variable arrays use mixed-radix indices. For the addresses and
scalar temporaries we prove a common bit bound linear in d. -/
def Small (w f : ℕ → ℕ) := ∃ C : ℕ, ∀ n, f n ≤ C^(w n+1)

namespace Small
variable {w f g : ℕ → ℕ}

lemma const (w : ℕ → ℕ) (k : ℕ) : Small w (fun _ => k) :=
  ⟨k,fun _ => Nat.le_self_pow (Nat.succ_ne_zero _) k⟩

lemma time (w : ℕ → ℕ) : Small w (fun n => w n+1) :=
  ⟨2,fun _ => Nat.lt_two_pow_self.le⟩

lemma expon (a : ℕ) (h : ∀ n, f n ≤ w n) : Small w (fun n => a ^ f n) :=
  ⟨a+1,fun n => (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((h n).trans (Nat.le_succ _)))⟩

lemma mono (h : Small w f) (g : ℕ → ℕ) (e : ∀ i, g i ≤ f i) : Small w g := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun i => (e i).trans (hC i)⟩

lemma add (x : Small w f) (y : Small w g) : Small w (fun n => f n+g n) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  exact ⟨a+b,fun i => (Nat.add_le_add (ha i) (hb i)).trans
    (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (Nat.succ_ne_zero _))⟩

lemma mul (x : Small w f) (y : Small w g) : Small w (fun n => f n*g n) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  exact ⟨a*b,fun i => (Nat.mul_le_mul (ha i) (hb i)).trans (le_of_eq (mul_pow _ _ _).symm)⟩

lemma pow (x : Small w f) (u : ℕ) : Small w (fun n => f n ^ u) := by
  obtain ⟨a,ha⟩ := x
  refine ⟨a^u,fun i => (Nat.pow_le_pow_left (ha i) u).trans ?_⟩
  rw [← pow_mul,← pow_mul,mul_comm]

theorem bits (x : Small w f) : ∃ C : ℕ, 0 < C ∧ ∀ n, f n < 2^(C*(w n+1)) := by
  obtain ⟨a,ha⟩ := x
  refine ⟨a+1,Nat.succ_pos _,fun i => ?_⟩
  rw [pow_mul]
  exact (ha i).trans_lt (Nat.pow_lt_pow_left
    (Nat.lt_trans (Nat.lt_succ_self a) Nat.lt_two_pow_self) (Nat.succ_ne_zero _))
end Small

lemma len_le (E : Engine ℚ N H W b r U rank) (n : ℕ) :
    Uniformity.length N U b n ≤ depth N U b n :=
  dims E.hU (by have := E.hb; omega) _

lemma digs_le (E : Engine ℚ N H W b r U rank) (n : ℕ) :
    Uniformity.digits N U b n ≤ depth N U b n := by
  refine le_trans ?_ (len_le E n)
  exact Nat.le_mul_of_pos_left _ (by unfold Uniformity.width Uniformity.scale; positivity)

lemma depth_log (E : Engine ℚ N H W b r U rank) (n : ℕ) :
    depth N U b n + 1 ≤ (Uniformity.block N U b+1)*(Nat.log 2 n+1) := by
  rw [depth,Uniformity.dimension,Uniformity.digits]
  have hm := Nat.log_anti_left (by decide : 1 < 2) (Uniformity.radix_gt E) (n:=n)
  nlinarith

lemma small_total (E : Engine ℚ N H W b r U rank) :
    Small (depth N U b) (total N W b U r rank) := by
  have h1 := Small.expon (w:=depth N U b) (f:=depth N U b) (channels W) (fun n => le_rfl)
  have h2 := Small.expon (w:=depth N U b) rank (len_le E)
  have h3 := (Small.time (depth N U b)).pow 2
  have h4 := Small.const (depth N U b) (coeff N W b U r rank)
  exact (h4.mul ((h3.mul h1).mul h2)).mono _ (fun n =>
    (Nat.le_succ _).trans (total_le E n))

theorem envelope_bits (E : Engine ℚ N H W b r U rank) (p D J : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n, envelope N H W b U r rank p D J n < 2^(c*(depth N U b n+1)) := by
  let d := depth N U b
  have hcap := Small.expon (w:=d) (Uniformity.radix N U b) (digs_le E)
  have hn := hcap.mono (fun n => n) (Uniformity.pad E)
  have hm : Small d (modSize D p) :=
    ((Small.const d D).mul ((hn.pow 4).mul ((hn.pow p).pow 4))).add (Small.const d 1)
  have hs := (Small.const d J).add (small_total E)
  have ht := (hs.add ((Small.const d 4).mul (hn.pow 3))).add ((hn.pow p).add (Small.const d 1))
  have hu := (ht.add ((Small.const d 2).mul hm)).add hcap
  have hv := hu.add ((Small.const d (4*H+2*W+b+U+r+rank+10)).mul ((Small.time d).pow 2))
  have hx := hv.add (Small.expon (f:=d) (channels W) (fun _ => le_rfl))
  have hy := hx.add (Small.expon rank (len_le E))
  exact (hy.add (Small.expon (f:=d) (side N) (fun _ => le_rfl))).bits

def wordWidth (N U b c n : ℕ) := c*(depth N U b n+1)

lemma wordWidth_log (E : Engine ℚ N H W b r U rank) (c n : ℕ) :
    wordWidth N U b c n ≤ (c*(Uniformity.block N U b+1))*(Nat.log 2 n+1) := by
  rw [wordWidth,Nat.mul_assoc c]
  exact Nat.mul_le_mul_left _ (depth_log E n)

end HCU

end

/- Part: Model -/
section

/-!
An indexed-array RAM tariff. All instruction streams are the fixed loops
defined in this package. An array event allows reading/writing a bounded
tuple, addressing by a product index, and a residue addition/multiplication.
Charging padded address and bit costs from the outset avoids hiding logarithms
or appealing to unit-cost unbounded integer operations. The tariff is a
definition of a machine model, not a runtime assertion about Lean evaluation.
-/
namespace HCU
open HC4
variable {N H W b r U rank n p D J w d t c : ℕ}
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

lemma fits_width (v : ℕ) : v < 2^widthOf v := Nat.lt_pow_succ_log_self (by decide) _
lemma width_le {v w : ℕ} (hw : 0 < w) (h : v < 2^w) : widthOf v ≤ w :=
  Nat.log_lt_of_lt_pow' hw.ne' h

lemma covers_address (J d : ℕ) :
    1+d*(d+4) ≤ addressCost J d := by
  unfold addressCost
  have h : 256*(d+1)^3 ≤ 256*(J+1)*(d+1)^3 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos J))
  exact le_trans (by nlinarith [Nat.zero_le (d^3)]) h

lemma covers_arithmetic (w : ℕ) :
    (8*w+1)*(w+1) ≤ arithmeticCost w := by
  unfold arithmeticCost
  nlinarith

lemma covers_charge (start J : ℕ) (hw : w ≤ c*(d+1)) (ht : t ≤ n) :
    time start J d w t ≤
      (start + 256*(J+1)*64*(c+1)^2) * (d+1)^5 * (n+1) := by
  have hw' : w+1 ≤ (c+1)*(d+1) := by nlinarith
  have hs : start ≤ start * (d+1)^5 * (n+1) :=
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold time addressCost arithmeticCost
  refine (Nat.add_le_add hs (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hw' 2))) (Nat.add_le_add_right ht 1))).trans ?_
  exact le_of_eq (by ring)

lemma safe (h : envelope N H W b U r rank p D J n < 2^w) :
    Safe N H W b U r rank p D J n w := by
  unfold envelope at h
  dsimp only at h
  constructor <;> omega

lemma safe_mul (h : Safe N H W b U r rank p D J n w)
    (x y : ZMod (modSize D p n)) :
    (Bits.times (modSize D p n) w x.val y.val).val = (x*y).val ∧
    (Bits.times (modSize D p n) w x.val y.val).ticks * (w+1) ≤ arithmeticCost w ∧
    x.val+y.val < 2^w := by
  have hv := h.modular
  have e := Bits.kernels (w:=w) (by omega : modSize D p n ≤ 2^w) x y
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [e.2.2.2]
  exact ⟨e.2.1,covers_arithmetic _,by omega⟩

theorem schedule (E : Engine ℚ N H W b r U rank) (p D J start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      let w := widthAt N H W b U r rank p D J n
      Safe N H W b U r rank p D J n w ∧ w ≤ c*(Nat.log 2 n+1) ∧
      ∀ t : ℕ, t ≤ total N W b U r rank n →
        (time start J (depth N U b n) w t : ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) := by
  obtain ⟨c,hc,h⟩ := envelope_bits E p D J
  obtain ⟨C,hC,h'⟩ := charged_bound E (start+256*(J+1)*64*(c+1)^2) 5
  refine ⟨c*(Uniformity.block N U b+1),C,hC,fun n hn => ?_⟩
  have hw := width_le (Nat.mul_pos hc (Nat.succ_pos _)) (h n)
  exact ⟨safe (fits_width _),hw.trans (wordWidth_log E c n),fun t ht =>
    (Nat.cast_le (α:=ℝ) |>.mpr (covers_charge start J hw ht)).trans (h' n hn)⟩

end HCU

end

/- Part: Main -/
section

/-!
One deterministic solver for the full sequence n=1,2,... . The start-up
certificate is found before n is read, by unbounded but terminating search.
Preprocessing cost is allowed to be ANY finite constant. The address and
arithmetic tariff is defined in UniformModel, not a claim about the running
time of Lean, kernel checking, or tape-head movement.
-/
namespace HCU
open HC4
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSimpArgs false

structure Machine where
  N : ℕ
  H : ℕ
  W : ℕ
  b : ℕ
  r : ℕ
  U : ℕ
  rank : ℕ
  E : Engine ℚ N H W b r U rank
  L : LabelTable N U b
  k : Core ℚ (side N) W b U r rank
  law : HCU.law E.T k

def fromTape (z : {z : Cert.Tape // Cert.Accept z}) : Machine := by
  rcases z with ⟨⟨N,H,W,b,r,U,rank,P⟩,h⟩
  let F := Cert.recover P h
  exact ⟨N,H,W,b,r,U,rank,F.1,F.2.1,F.2.2.val,F.2.2.property⟩

def selected : Machine := fromTape Cert.seedData

namespace Machine
variable (M : Machine) {p n : ℕ}

def D := denom M.k
def c := numer M.k
def fixed (p : ℕ) :=
  1+p+M.D+M.N+M.H+M.W+M.b+M.U+M.r+M.rank+HC4.side M.N+
  3*Uniformity.radix M.N M.U M.b*Uniformity.block M.N M.U M.b+
  Uniformity.radix M.N M.U M.b + Uniformity.block M.N M.U M.b +
  constants M.N M.W M.b M.U M.r M.rank + ∑ i, (M.c i).natAbs

def run (v : Data p n) : Run ℕ :=
  solve M.H (Uniformity.radix_gt M.E) M.L M.D M.c v

def width (p n : ℕ) :=
  widthAt M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n

def cost (start : ℕ) (v : Data p n) : ℕ :=
  time start (M.fixed p) (depth M.N M.U M.b n) (M.width p n) (M.run v).ticks

theorem correct (v : Data p n) :
    (M.run v).val = Modular.count (interpret v) :=
  solve_eq M.E (Uniformity.radix_gt M.E) M.L M.k M.law v

theorem resources (p start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n (M.width p n) ∧
      M.width p n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n, (M.cost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) := by
  obtain ⟨c,C,hC,h⟩ := schedule M.E p M.D (M.fixed p) start
  refine ⟨c,C,hC,fun n hn => ?_⟩
  obtain ⟨hs,hw,ht⟩ := h n hn
  exact ⟨hs,hw,fun v => ht _ (solve_bound M.E (Uniformity.radix_gt M.E) M.L M.D M.c v)⟩

end Machine

/-- There is no n-dependent witness in this conclusion. In particular selected
is a closed term obtained from the least accepted certificate, not an abstract
existence assertion about a family of programs. The output is a natural number,
not a residue, a detection bit or a formal polynomial. -/
theorem uniform_weighted (p start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      selected.width p n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n,
        (selected.cost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (selected.run v).val =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (interpret v (0,i,j,k) * interpret v (1,i,j,l)) *
            (interpret v (2,i,k,l) * interpret v (3,j,k,l)) := by
  obtain ⟨c,C,hC,h⟩ := selected.resources p start
  exact ⟨c,C,hC,fun n hn => ⟨(h n hn).2.1,fun v =>
    ⟨(h n hn).2.2 v,selected.correct v⟩⟩⟩

theorem count_boolean {n : ℕ} (v : Data 0 n) :
    (selected.run v).val = (Finset.univ.filter (found v)).card := by
  have hb (i : Input n) : interpret v i = 0 ∨ interpret v i = 1 := by
    have h : interpret v i < 2 := by
      simpa [interpret] using (v (inputIndex n i)).isLt
    omega
  have e := Finset.sum_boole (R:=ℕ) (found v) Finset.univ
  rw [Nat.cast_id] at e
  rw [selected.correct,← e]
  unfold Modular.count
  simp only [Corners,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
  rcases hb (0,i,j,k) with h₀|h₀ <;> rcases hb (1,i,j,l) with h₁|h₁ <;>
    rcases hb (2,i,k,l) with h₂|h₂ <;> rcases hb (3,j,k,l) with h₃|h₃ <;>
    simp [found,h₀,h₁,h₂,h₃]

theorem uniform_hyperclique (start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      selected.width 0 n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data 0 n,
        (selected.cost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (selected.run v).val = (Finset.univ.filter (found v)).card := by
  obtain ⟨c,C,hC,h⟩ := selected.resources 0 start
  exact ⟨c,C,hC,fun n hn => ⟨(h n hn).2.1,fun v =>
    ⟨(h n hn).2.2 v,count_boolean v⟩⟩⟩

end HCU

end

/- Part: Quotients -/
section
/-!
For the index instructions, an explicit binary quotient/remainder and an exact
product with a two-word temporary. The local identities only require w-bit
operands, not a unit-cost shortcut for arbitrary precision.
-/
namespace HCU.Bits
open Run
variable {w x y a : ℕ}
set_option maxHeartbeats 600000

def nextQR (a bit : ℕ) (qr : ℕ × ℕ) : Run (ℕ × ℕ) :=
  let z := 2*qr.2+bit
  ⟨if z < a then (2*qr.1,z) else (2*qr.1+1,z-a),7⟩

def qr (a : ℕ) : ℕ → ℕ → Run (ℕ × ℕ)
  | 0, _ => fetch (0,0)
  | w+1,x => link (fetch (x/2)) fun v =>
      link (qr a w v) fun t => link (fetch (x%2)) fun b => nextQR a b t

theorem qr_ticks (w x a : ℕ) : (qr a w x).ticks = 9*w+1 := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    simp only [qr,link,fetch,nextQR,ih]
    omega

lemma nextQR_val (ha : 0 < a) (x : ℕ) :
    (nextQR a (x%2) (x/2/a,x/2%a)).val = (x/a,x%a) := by
  have h1 := Nat.mod_add_div (x/2) a
  have h2 := Nat.mod_add_div x 2
  have h3 := Nat.mod_lt (x/2) ha
  have h4 : x%2 < 2 := Nat.mod_lt x (by decide)
  simp only [nextQR]
  split
  · symm
    rw [Prod.mk.injEq,Nat.div_mod_unique ha]
    exact ⟨by linarith,by assumption⟩
  · rename_i h
    have he := Nat.sub_add_cancel (le_of_not_gt h)
    symm
    rw [Prod.mk.injEq,Nat.div_mod_unique ha]
    exact ⟨by linarith,by omega⟩

theorem qr_val (ha : 0 < a) (hx : x < 2^w) : (qr a w x).val = (x/a,x%a) := by
  induction w generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [qr,fetch,this]
  | succ w ih =>
    have h : x/2 < 2^w := by rw [pow_succ] at hx; omega
    simp only [qr,link,fetch,ih h,nextQR_val ha]

theorem qr_temp (h : a < 2^w) (ha : 0 < a) (x : ℕ) :
    2*(x/2%a)+(x%2) < 2^(w+1) := by
  have := Nat.mod_lt (x/2) ha
  rw [pow_succ]; omega

def full (w x y : ℕ) : Run ℕ := times (2^(w+w)) w x y

theorem full_val (hx : x < 2^w) (hy : y < 2^w) : (full w x y).val = x*y := by
  let a := 2^(w+w)
  have ha : 0 < a := by unfold a; positivity
  have : NeZero a := ⟨ha.ne'⟩
  have hx' : x < a := hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have ht : x*y < a := by unfold a; rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have h := times_eq (x:ZMod a) y hy
  rw [ZMod.val_natCast_of_lt hx',← Nat.cast_mul,ZMod.val_natCast_of_lt ht] at h
  exact h

theorem full_ticks (w x y : ℕ) : (full w x y).ticks = 8*w+1 :=
  times_ticks _ _ _ _

end HCU.Bits
end

/- Part: Casts -/
section
/-!
Explicit word operations used to cast input entries and signed coefficients.
-/
namespace HCU.Bits
open Run
variable {M w : ℕ} [NeZero M]
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

def minus (M x : ℕ) := if x = 0 then 0 else M-x

theorem minus_eq (x : ZMod M) : minus M x.val = (-x).val := by
  by_cases h : x=0
  · simp [minus,h]
  · have : NeZero x := ⟨h⟩
    rw [minus,if_neg (by simpa using h),ZMod.val_neg_of_ne_zero]

def castNat (M w x : ℕ) : Run ℕ := link (qr M w x) fun a => fetch a.2

theorem castNat_val {x : ℕ} (hx : x < 2^w) :
    (castNat M w x).val = (x:ZMod M).val := by
  have h : 0 < M := NeZero.pos _
  simp only [castNat,link,qr_val h hx,fetch,ZMod.val_natCast]

def castInt (M w : ℕ) (z : ℤ) : Run ℕ :=
  link (castNat M w z.natAbs) fun y =>
    ⟨if z < 0 then minus M y else y,3⟩

theorem castInt_val (z : ℤ) (h : z.natAbs < 2^w) :
    (castInt M w z).val = (z:ZMod M).val := by
  simp only [castInt,link,castNat_val h]
  split
  · rename_i he
    rw [minus_eq]
    have hn := Int.ofNat_natAbs_of_nonpos he.le
    rw [← Int.cast_natCast,hn,Int.cast_neg,neg_neg]
  · rename_i he
    have hn := Int.ofNat_natAbs_of_nonneg (le_of_not_gt he)
    rw [← Int.cast_natCast,hn]

theorem castInt_ticks (M w : ℕ) (z : ℤ) : (castInt M w z).ticks = 9*w+5 := by
  simp only [castInt,castNat,link,fetch,qr_ticks]

def constant (M w : ℕ) (z : ℤ) (L : ℕ) : Run ℕ :=
  link (castInt M w z) fun x =>
  link (castNat M w L) fun y =>
  link (addCost 1 (fetch (minus M y))) fun t =>
  times M w x t

theorem constant_val (z : ℤ) (L : ℕ) (hm : M ≤ 2^w) (hz : z.natAbs < 2^w)
    (hl : L < 2^w) : (constant M w z L).val = ((z:ZMod M) * (-L : ZMod M)).val := by
  simp only [constant,link,addCost,fetch,castInt_val _ hz,castNat_val hl,minus_eq]
  exact (kernels hm _ _).2.1

theorem constant_ticks (M w : ℕ) (z : ℤ) (L : ℕ) :
    (constant M w z L).ticks = 26*w+10 := by
  simp only [constant,link,castInt_ticks,castNat,qr_ticks,fetch,addCost,times_ticks]
  omega

theorem arithmetic (w x y a : ℕ) (z : ℤ) :
    (full w x y).ticks * (2*w+2) ≤ arithmeticCost w ∧
    (qr a w x).ticks * (w+2) ≤ arithmeticCost w ∧
    (constant a w z x).ticks * (w+2) ≤ arithmeticCost w := by
  rw [full_ticks,qr_ticks,constant_ticks,arithmeticCost]
  constructor
  · nlinarith
  exact ⟨by nlinarith,by nlinarith⟩
end HCU.Bits
end

/- Part: MachineBounds -/
section
/-! Component-level refinements of the index and coefficient operations. -/
namespace HCU.Machine
open HC4
variable (M : Machine) {n p w : ℕ}
set_option maxHeartbeats 700000

theorem numer_width (p : ℕ) (i : HCU.Keys (side M.N) M.W M.b M.U M.r M.rank) :
    (M.c i).natAbs ≤ M.fixed p := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (M.c j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact h.trans (Nat.le_add_left _ _)

theorem modulus_large (p n : ℕ) : bound p n < modSize M.D p n :=
  Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (denom_pos M.k))

theorem entry_lookup (v : Data p n)
    (h : Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n w)
    (i : Input n) :
    (Bits.castNat (modSize M.D p n) w (v (inputIndex n i)).val).val =
      (inputs (ZMod (modSize M.D p n)) (interpret v) i).val :=
  Bits.castNat_val ((v (inputIndex n i)).isLt.trans h.entry)

theorem constant_lookup (h : Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n w)
    (i : HCU.Keys (side M.N) M.W M.b M.U M.r M.rank) :
    (Bits.constant (modSize M.D p n) w (M.c i) (bound p n)).val =
      (specialize M.c (-(bound p n : ZMod (modSize M.D p n))) i).val ∧
    (Bits.constant (modSize M.D p n) w (M.c i) (bound p n)).ticks * (w+2) ≤ arithmeticCost w := by
  have ht : modSize M.D p n ≤ 2^w := by have := h.modular; omega
  exact ⟨Bits.constant_val _ _ ht ((M.numer_width p i).trans_lt h.fixed)
    ((M.modulus_large p n).trans_le ht),
    (Bits.arithmetic w (bound p n) 0 (modSize M.D p n) (M.c i)).2.2⟩

end HCU.Machine
end

/- Part: Book -/
section
/-! Explicit mixed-radix codebooks for every fixed alphabet in the evaluator. -/
namespace HCU.Address
open HC4
variable {q W b U r rank d a c : ℕ}
set_option maxHeartbeats 650000

def letters (q d : ℕ) : Words q d ≃ Fin (q^d) := word (Equiv.refl _) _

def src (q b U : ℕ) := (q^b*(q^b*q^b))^U
def dst (q b U r : ℕ) := (r*(q^b*q^b))^U
def tags (W b U : ℕ) := (channels W^b*(2*2))^U

def srcBook (q b U : ℕ) : Source q b U ≃ Fin (src q b U) :=
  word (prodIndex (letters q b) (prodIndex (letters q b) (letters q b))) U

def dstBook (q b U r : ℕ) : Dest q b U r ≃ Fin (dst q b U r) :=
  word (prodIndex (Equiv.refl _) (prodIndex (letters q b) (letters q b))) U

def tagBook (W b U : ℕ) : (Fin U → Tag b W) ≃ Fin (tags W b U) :=
  word (prodIndex (letters (channels W) b)
    (prodIndex finTwoEquiv.symm finTwoEquiv.symm)) U

def sumIndex {A B : Type} (e : A ≃ Fin a) (f : B ≃ Fin c) : A ⊕ B ≃ Fin (a+c) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv

def keyCount (q W b U r rank : ℕ) :=
  tags W b U * ((src q b U + (src q b U + dst q b U r)) * rank)

def keyBook (q W b U r rank : ℕ) :
    HCU.Keys q W b U r rank ≃ Fin (keyCount q W b U r rank) :=
  prodIndex (tagBook W b U) (prodIndex
    (sumIndex (srcBook q b U) (sumIndex (srcBook q b U) (dstBook q b U r))) (Equiv.refl _))

theorem src_card (q b U : ℕ) : Fintype.card (Source q b U) = src q b U :=
  (Fintype.card_congr (srcBook q b U)).trans (Fintype.card_fin _)

theorem dst_card (q b U r : ℕ) : Fintype.card (Dest q b U r) = dst q b U r :=
  (Fintype.card_congr (dstBook q b U r)).trans (Fintype.card_fin _)

theorem keys_card (q W b U r rank : ℕ) :
    Fintype.card (HCU.Keys q W b U r rank) = keyCount q W b U r rank :=
  (Fintype.card_congr (keyBook q W b U r rank)).trans (Fintype.card_fin _)

/-- Addresses for the dense scatter grid and the source cells in each sweep.
The permutation is constructed once per channel word. -/
def faceBook (q d : ℕ) : Face (Words q d) ≃ Fin (q^d*(q^d*q^d)) :=
  prodIndex (letters q d) (prodIndex (letters q d) (letters q d))

def storage {ℓ : ℕ} (q : ℕ) (p : Slab ℓ U b d) :
    Face (Words q d) ≃ Fin (src q b U ^ ℓ) :=
  (pack (gridEq q p) (gridEq q p)).trans (word (srcBook q b U) ℓ)

def outputs {ℓ : ℕ} (q r : ℕ) (p : Slab ℓ U b d) :
    YGrid ℓ U r × Words q d × Words q d ≃ Fin (dst q b U r ^ ℓ) :=
  (pack (gridEq q p) (Equiv.refl _)).trans (word (dstBook q b U r) ℓ)

theorem scatter_fit {ℓ : ℕ} (p : Slab ℓ U b d) (hr : Fintype.card (Source q b U) ≤ rank)
    (v : Face (Words q d)) : (faceBook q d v).val < rank^ℓ := by
  refine (faceBook q d v).isLt.trans_le ?_
  have h := Fintype.card_congr ((faceBook q d).symm.trans (storage q p))
  rw [Fintype.card_fin,Fintype.card_fin] at h
  rw [h,← src_card]
  exact Nat.pow_le_pow_left hr _

theorem out_fit {ℓ : ℕ} (p : Slab ℓ U b d) (hr : Fintype.card (Dest q b U r) ≤ rank)
    (v : YGrid ℓ U r × Words q d × Words q d) :
    (outputs q r p v).val < rank^ℓ := by
  refine (outputs q r p v).isLt.trans_le ?_
  rw [← dst_card]
  exact Nat.pow_le_pow_left hr _

end HCU.Address
end

/- Part: Physical -/
section
/-!
Refine the two array-address operations that are not direct product indexing:
the progression-free scatter and the permutation from sweep rows to grid cells.
-/
namespace HCU.Address
open HC4 Run
variable {q N ℓ U b r m n d a D J : ℕ}
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def digitAt (h : n ≤ a^m) (x : Fin n) (i : Fin m) : Run (Fin a) :=
  certify (Bits.readDigit a i.val x.val)
    (fun v hv => ⟨v,by rw [← hv,decode_pad h]; exact (HCU.digits h x i).isLt⟩)

theorem digitAt_val (h : n ≤ a^m) (x : Fin n) (i : Fin m) :
    (digitAt h x i).val = HCU.digits h x i := Fin.ext (decode_pad h x i)

abbrev Digits (a N D : ℕ) := Fin a → Words (3*N) D

/-- One column of a paired label. The two digit lookups are in fixed tables. -/
def column (h : n ≤ a^m) (hd : d = m*D) (f g : Digits a N D) (x y : Fin n) (i : Fin d) :
    Run (Fin (side N)) :=
  let j := finProdFinEquiv.symm (Fin.cast hd i)
  addCost 6 (link (digitAt h x j.1) fun u =>
    link (digitAt h y j.1) fun v =>
    fetch (basicPair N D (f u,g v) j.2))

theorem column_ticks (h : n ≤ a^m) (hd : d = m*D) (f g : Digits a N D)
    (x y : Fin n) (i : Fin d) :
    (column h hd f g x y i).ticks ≤ 2*d+13 := by
  let j := finProdFinEquiv.symm (Fin.cast hd i)
  have hD : 0 < D := Nat.zero_lt_of_lt j.2.isLt
  have hm : m ≤ d := hd.symm ▸ Nat.le_mul_of_pos_right m hD
  change 6 + ((Bits.readDigit a j.1.val x.val).ticks +
    ((Bits.readDigit a j.1.val y.val).ticks + 1)) ≤ _
  rw [(Bits.readDigit_eq _ _ _).2,(Bits.readDigit_eq _ _ _).2]
  omega

def pairTrace (h : n ≤ a^m) (hd : d = m*D) (f g : Digits a N D) (x y : Fin n) : Run ℕ :=
  link (Run.tab (column h hd f g x y)) (encode (Equiv.refl _))

theorem pairTrace_val (h : n ≤ a^m) (hd : d = m*D) (f g : Digits a N D)
    (x y : Fin n) :
    (pairTrace h hd f g x y).val =
      (letters (side N) d (blockPair (basicPair N D) hd
        ((fun j => f (HCU.digits h x j)),fun j => g (HCU.digits h y j)))).val := by
  simp only [pairTrace,link,encode_eq]
  have he : (Run.tab (column h hd f g x y)).val =
      blockPair (basicPair N D) hd
        ((fun j => f (HCU.digits h x j)),fun j => g (HCU.digits h y j)) := by
    funext i
    simp only [Run.tab,column,addCost,link,digitAt_val,fetch,blockPair,Function.Embedding.coeFn_mk] <;> rfl
  rw [he]; rfl

def piece (d : ℕ) := 1+d*(2*d+14)+(1+d*(d+4))

theorem pairTrace_ticks (h : n ≤ a^m) (hd : d = m*D) (f g : Digits a N D)
    (x y : Fin n) :
    (pairTrace h hd f g x y).ticks ≤ piece d := by
  refine link_bound ?_ (fun u => encode_ticks _ u)
  simpa only [Fintype.card_fin] using tab_bound (column_ticks h hd f g x y)

/-- A flattened address in the dense zero-filled destination. -/
def join3 (q d : ℕ) (x y z : Run ℕ) : Run ℕ :=
  link (Bits.power q d) fun p =>
  link x fun i => link y fun j => link z fun k =>
    addCost 4 (fetch (k + p*j + (p*p)*i))

lemma join3_val (q d : ℕ) (x y z : Run ℕ) :
    (join3 q d x y z).val = z.val + q^d*y.val + (q^d*q^d)*x.val := by
  simp only [join3,link,(Bits.power_eq _ _).1,addCost,fetch]

lemma join3_ticks (q d J : ℕ) (x y z : Run ℕ) (hx : x.ticks ≤ piece d)
    (hy : y.ticks ≤ piece d) (hz : z.ticks ≤ piece d) :
    (join3 q d x y z).ticks ≤ addressCost J d := by
  simp only [join3,link,(Bits.power_eq _ _).2,addCost,fetch]
  unfold addressCost
  unfold piece at *
  have h : 256*(d+1)^3 ≤ 256*(J+1)*(d+1)^3 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos J))
  refine le_trans ?_ h
  nlinarith [Nat.zero_le (d^3)]

/-- Use the same four roles as the tensor restriction, with all three
coordinate pairs built by the finite digit method. -/
def scatterTrace (L : Label (Fin a) (Words (3*N) D))
    (h : n ≤ a^m) (hd : d = m*D) (t : Fin 4) (v : Face (Fin n)) : Run ℕ :=
  let op := pairTrace (N:=N) h hd
  let j := join3 (side N) d
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  if t=0 then j (op L.b L.a x z) (op L.a L.a x y) (op L.b L.b y z)
  else if t=1 then j (op L.c L.b y z) (op L.a L.a x y) (op L.c L.a x z)
  else if t=2 then j (op L.b L.a x y) (op L.c L.c y z) (op L.c L.a x z)
  else j (op L.c L.b x z) (op L.c L.c y z) (op L.b L.b x y)

def scatterIdeal (L : Label (Fin a) (Words (3*N) D)) (h : n ≤ a^m) (hd : d = m*D)
    (t : Fin 4) (v : Face (Fin n)) : Face (Words (side N) d) :=
  let s := rep L h
  let e := blockPair (basicPair N D) hd
  if t=0 then s.α e v else if t=1 then s.β e v else if t=2 then s.γ e v else s.δ e v

theorem scatterTrace_val (L : Label (Fin a) (Words (3*N) D)) (h : n ≤ a^m)
    (hd : d = m*D) (t : Fin 4) (v : Face (Fin n)) :
    (scatterTrace L h hd t v).val = (faceBook (side N) d (scatterIdeal L h hd t v)).val := by
  rcases v with ⟨x,y,z⟩
  unfold scatterTrace scatterIdeal
  dsimp only
  split_ifs <;> simp only [join3_val,pairTrace_val] <;> rfl

theorem scatterTrace_ticks (L : Label (Fin a) (Words (3*N) D)) (h : n ≤ a^m)
    (hd : d = m*D) (t : Fin 4) (v : Face (Fin n)) :
    (scatterTrace L h hd t v).ticks ≤ addressCost J d := by
  unfold scatterTrace
  dsimp only
  split_ifs <;> exact join3_ticks _ _ J _ _ _ (pairTrace_ticks _ _ _ _ _ _)
    (pairTrace_ticks _ _ _ _ _ _) (pairTrace_ticks _ _ _ _ _ _)

end HCU.Address
end

/- Part: Permute -/
section
/-!
Explicit access to each plain tensor entry from a packed loop counter, and
the paired output address obtained by interchanging the two free edges.
-/
namespace HCU.Address
open HC4 Run Fintype
variable {q d ℓ b U J r : ℕ}
set_option maxHeartbeats 700000

/-- Fixed-letter inverse followed by a product-digit read. -/
def getLetter {A : Type} {a : ℕ} (e : A ≃ Fin a) (v : Fin (a^ℓ)) (m : Fin ℓ) :
    Run A :=
  link (digitAt (le_refl (a^ℓ)) v m) (fun i => fetch (e.symm i))

lemma getLetter_val {A : Type} {a : ℕ} (e : A ≃ Fin a) (v : Fin (a^ℓ)) (m : Fin ℓ) :
    (getLetter e v m).val = (word e ℓ).symm v m := by
  simp only [getLetter,link,digitAt_val,fetch]
  rfl

lemma getLetter_ticks {A : Type} {a : ℕ} (e : A ≃ Fin a) (v : Fin (a^ℓ)) (m : Fin ℓ) :
    (getLetter e v m).ticks = m.val+4 := by
  change (Bits.readDigit a m.val v.val).ticks + 1 = _
  rw [(Bits.readDigit_eq _ _ _).2]

def unpackTrace (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ))
    (π : Source q b U → Fin U → Words q b) : Run ℕ :=
  link (Run.tab fun i =>
    let j := p.symm i
    addCost 4 (link (getLetter (srcBook q b U) v j.1.1) fun t =>
      fetch (π t j.1.2 j.2))) (encode (Equiv.refl _))

lemma unpackTrace_val (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ))
    (π : Source q b U → Fin U → Words q b) :
    (unpackTrace p v π).val = (letters q d
      ((gridEq q p).symm (fun i => π ((word (srcBook q b U) ℓ).symm v i)))).val := by
  simp only [unpackTrace,link,Run.tab,addCost,fetch,getLetter_val,encode_eq]
  rfl

lemma unpackTrace_ticks (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ))
    (π : Source q b U → Fin U → Words q b) (h : ℓ ≤ d) :
    (unpackTrace p v π).ticks ≤ piece d := by
  refine link_bound ?_ (fun u => encode_ticks _ u)
  refine (tab_bound (n:=2*d+13) (fun i => ?_)).trans ?_
  · simp only [addCost,link,fetch,getLetter_ticks]
    omega
  rw [card_fin]

def fetchTrace (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ)) : Run ℕ :=
  join3 q d (unpackTrace (q:=q) p v (fun t i => (t i).1))
    (unpackTrace (q:=q) p v (fun t i => (t i).2.1))
    (unpackTrace (q:=q) p v (fun t i => (t i).2.2))

theorem fetchTrace_val (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ)) :
    (fetchTrace (q:=q) p v).val = (faceBook q d ((storage q p).symm v)).val := by
  simp only [fetchTrace,join3_val,unpackTrace_val]
  rfl

theorem fetchTrace_ticks (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ))
    (h : ℓ ≤ d) :
    (fetchTrace (q:=q) p v).ticks ≤ addressCost J d :=
  join3_ticks _ _ J _ _ _ (unpackTrace_ticks _ _ _ h)
    (unpackTrace_ticks _ _ _ h) (unpackTrace_ticks _ _ _ h)

def transposeTrace (q b U r ℓ : ℕ) (v : Fin (dst q b U r ^ ℓ)) : Run ℕ :=
  link (Run.tab fun i =>
    link (getLetter (dstBook q b U r) v i) fun t =>
      fetch (fun j => ((t j).1,(t j).2.2,(t j).2.1)))
    (encode (dstBook q b U r))

theorem transposeTrace_val (p : Slab ℓ U b d) (v : YGrid ℓ U r × Words q d × Words q d) :
    (transposeTrace q b U r ℓ (outputs q r p v)).val = (outputs q r p (twist v)).val := by
  simp only [transposeTrace,link,Run.tab,getLetter_val,fetch,encode_eq,outputs,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem transposeTrace_ticks (v : Fin (dst q b U r ^ ℓ)) (h : ℓ ≤ d) :
    (transposeTrace q b U r ℓ v).ticks ≤ addressCost J d := by
  have ht : 1+ℓ*(ℓ+6)+(1+ℓ*(ℓ+4)) ≤ addressCost J d := by
    refine le_trans ?_ (Nat.mul_le_mul_right ((d+1)^3)
      (Nat.le_mul_of_pos_right 256 (Nat.succ_pos J)))
    have hsq := Nat.pow_le_pow_left h 2
    nlinarith [Nat.zero_le (d^3)]
  refine le_trans (link_bound (n:=1+ℓ*(ℓ+6)) ?_ (fun u => encode_ticks _ u)) ht
  refine (tab_bound (n:=ℓ+5) (fun i => ?_)).trans ?_
  · simp only [link,getLetter_ticks,fetch]
    omega
  rw [card_fin]

end HCU.Address
end

/- Part: HeaderMachine -/
section
/-!
The finite per-input header is separately evaluated here, including the word
width itself. Apart from fixed formulas with additions and products, it has
just two repeated divisions and five variable-exponent power ladders.
-/
namespace HCU.Machine
open HC4 Run
variable (M : Machine) {n p : ℕ}
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-- The contents of the header assignments (all exponents here are constants). -/
def headerWord (p n d ℓ np cap S T q : ℕ) :=
  let K := constants M.N M.W M.b M.U M.r M.rank
  let B := n^4*np^4
  let μ := M.D * B + 1
  M.fixed p + stepTotal K M.rank ℓ d T S + 4*n^3 + (np+1) + 2*μ + cap +
    (4*M.H+2*M.W+M.b+M.U+M.r+M.rank+10)*(d+1)^2 + S + T + q

/-- The header computation reads the integer n, not a witness of admissibility.
The radix proof and the fixed data are part of the n-independent machine. -/
def boot (p n : ℕ) : Run Parameters :=
  let a := Uniformity.radix M.N M.U M.b
  link (Bits.size a n (Uniformity.radix_gt M.E)) fun m =>
  let ℓ := Uniformity.width M.N*m
  let d := span M.U M.b ℓ
  link (Bits.power n p) fun np =>
  link (Bits.power a m) fun cap =>
  link (Bits.power (channels M.W) d) fun S =>
  link (Bits.power M.rank ℓ) fun T =>
  link (Bits.power (side M.N) d) fun q =>
  link (addCost 128 (fetch (M.headerWord p n d ℓ np cap S T q))) fun z =>
  link (Bits.size 2 z (by decide)) fun w =>
  let bound := n^4*np^4
  addCost 16 (fetch ⟨m,ℓ,d,bound,M.D*bound+1,w⟩)

theorem boot_val (p n : ℕ) :
    (M.boot p n).val = ⟨Uniformity.digits M.N M.U M.b n,
      Uniformity.length M.N M.U M.b n,depth M.N M.U M.b n,bound p n,
      modSize M.D p n,M.width p n⟩ := by
  simp only [boot,link,fetch,addCost,(Bits.size_eq _ _ _).1,(Bits.power_eq _ _).1]
  rfl

theorem boot_ticks (p n : ℕ) :
    (M.boot p n).ticks ≤ 160+p+6*depth M.N M.U M.b n + 2*M.width p n := by
  let a := Uniformity.radix M.N M.U M.b
  let m := Uniformity.digits M.N M.U M.b n
  let ℓ := Uniformity.length M.N M.U M.b n
  let d := depth M.N M.U M.b n
  let z := envelope M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n
  have hm : m ≤ d := digs_le M.E n
  have hℓ : ℓ ≤ d := len_le M.E n
  have hn : Nat.log a n + 1 = m := rfl
  have hw : Nat.log 2 z + 1 = M.width p n := rfl
  simp only [boot,link,addCost,fetch,(Bits.size_eq _ _ _).1,(Bits.size_eq _ _ _).2,
    (Bits.power_eq _ _).1,(Bits.power_eq _ _).2]
  change 2*Nat.log a n+1 + (p+1 + (m+1 + (d+1 + (ℓ+1 + (d+1 +
    (128+1 + (2*Nat.log 2 z+1 + (16+1)))))))) ≤ 160+p+6*d+2*M.width p n
  omega

/-- Charge the variable header as well as the padded tariff. This deliberately
double-counts the reserve for a header event included in the latter. -/
def fullCost (start : ℕ) (v : Data p n) :=
  (M.boot p n).ticks * arithmeticCost (M.width p n) + M.cost start v

theorem fullResources (p start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n (M.width p n) ∧
      M.width p n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n, (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) := by
  obtain ⟨c,C,hC,h⟩ := M.resources p start
  obtain ⟨u,hu,hw⟩ := envelope_bits M.E p M.D (M.fixed p)
  let A := (166+p+2*u)*64*(u+1)^2
  obtain ⟨K,hK,hb⟩ := charged_bound M.E A 3
  refine ⟨c,K+C,add_pos hK hC,fun n hn => ?_⟩
  obtain ⟨hs,hc,hv⟩ := h n hn
  refine ⟨hs,hc,fun v => ?_⟩
  let d := depth M.N M.U M.b n
  have hw' : M.width p n ≤ u*(d+1) := width_le (Nat.mul_pos hu (Nat.succ_pos _)) (hw n)
  have h1 : (M.boot p n).ticks ≤ (166+p+2*u)*(d+1) :=
    (M.boot_ticks p n).trans (by change 160+p+6*d+2*M.width p n ≤ _; nlinarith)
  have h2 : M.width p n + 1 ≤ (u+1)*(d+1) := by nlinarith
  have h3 : (M.boot p n).ticks * arithmeticCost (M.width p n) ≤
      A*(d+1)^3*(total M.N M.W M.b M.U M.r M.rank n + 1) := by
    refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h2 2))).trans ?_
    exact (le_of_eq (by unfold A; ring : _ = A*(d+1)^3)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [fullCost,Nat.cast_add,add_mul]
  exact add_le_add ((Nat.cast_le (α:=ℝ) |>.mpr h3).trans (hb n hn)) (hv v)

end HCU.Machine

namespace HCU
/-- Fully charged deterministic algorithm with separate computation of
the length, modulus and word width. No variable advice or complexity
hypothesis; start can be any finite cost for the one-time search. -/
theorem deterministic_count (p start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (selected.boot p n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n,
        (selected.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (selected.run v).val =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (interpret v (0,i,j,k) * interpret v (1,i,j,l)) *
            (interpret v (2,i,k,l) * interpret v (3,j,k,l)) := by
  obtain ⟨c,C,hC,h⟩ := selected.fullResources p start
  refine ⟨c,C,hC,fun n hn => ?_⟩
  rw [selected.boot_val]
  exact ⟨(h n hn).2.1,fun v => ⟨(h n hn).2.2 v,selected.correct v⟩⟩

theorem deterministic_hyperclique (start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (selected.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data 0 n,
        (selected.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (selected.run v).val = (Finset.univ.filter (found v)).card := by
  obtain ⟨c,C,hC,h⟩ := selected.fullResources 0 start
  refine ⟨c,C,hC,fun n hn => ?_⟩
  rw [selected.boot_val]
  exact ⟨(h n hn).2.1,fun v => ⟨(h n hn).2.2 v,count_boolean v⟩⟩

end HCU
end

/- Part: Plain -/
section
/-!
The ordinary (uncoloured) hypergraph problem, with vertices 0,...,n−1.
Only the entries indexed by strictly increasing triples matter. The order
selects exactly one representation per clique, so no division is involved.
-/
namespace HCU.Plain
open HC4 Run Fintype
variable {n p : ℕ}
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem prepare_ticks (G : Hypergraph n) :
    (prepare G).ticks = 1+68*n^3 := by
  simp only [prepare,Run.tab,addCost,fetch,Finset.sum_const,Finset.card_univ,
    card_fin,smul_eq_mul]
  ring

lemma prepare_one (G : Hypergraph n) (a : Fin 4) (x y z : Fin n) :
    interpret (prepare G).val (a,x,y,z) = 1 ↔ x < y ∧ y < z ∧ edge G x y z := by
  simp only [interpret,prepare,Run.tab,addCost,fetch,Equiv.symm_apply_apply,load,edge]
  split_ifs <;> simp_all

theorem prepare_correct (G : Hypergraph n) (v : Corners (Fin n)) :
    found (prepare G).val v ↔ clique G v := by
  rcases v with ⟨i,j,k,l⟩
  simp only [found,prepare_one,clique]
  constructor
  · rintro ⟨⟨hij,hjk,a⟩,⟨_,_,b⟩,⟨_,hkl,c⟩,⟨_,_,d⟩⟩
    exact ⟨hij,hjk,hkl,a,b,c,d⟩
  · rintro ⟨hij,hjk,hkl,a,b,c,d⟩
    exact ⟨⟨hij,hjk,a⟩,⟨hij,hjk.trans hkl,b⟩,⟨hij.trans hjk,hkl,c⟩,⟨hjk,hkl,d⟩⟩

lemma reads (M : Machine) (v : Data p n) : n^3 ≤ (M.run v).ticks := by
  unfold Machine.run solve program exec
  simp only [link,scatter,faces_length]
  omega

def cost (start : ℕ) (G : Hypergraph n) :=
  (prepare G).ticks * arithmeticCost (selected.width 0 n) +
    selected.fullCost start (prepare G).val

lemma prepare_budget (M : Machine) (start : ℕ) (G : Hypergraph n) :
    (prepare G).ticks * arithmeticCost (M.width 0 n) ≤ M.fullCost start (prepare G).val := by
  let J := M.fixed 0
  let d := depth M.N M.U M.b n
  let t := (M.run (prepare G).val).ticks
  have ha : 256 ≤ addressCost J d :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos J)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos d) _))
  have h₁ : (prepare G).ticks ≤ addressCost J d * (t+1) := by
    rw [prepare_ticks]
    have h : n^3 ≤ t := reads M _
    exact le_trans (by omega) (Nat.mul_le_mul_right (t+1) ha)
  unfold Machine.fullCost Machine.cost time
  refine le_trans ?_ ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ h₁

def algorithm (G : Hypergraph n) : Run ℕ := link (prepare G) selected.run

theorem exact_count (G : Hypergraph n) :
    (algorithm G).val = (Finset.univ.filter (clique G)).card := by
  change (selected.run (prepare G).val).val = _
  rw [count_boolean]
  exact congrArg Finset.card (Finset.filter_congr (fun i _ => prepare_correct G i))

theorem deterministic (start : ℕ) :
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (selected.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ G : Hypergraph n,
        (cost start G:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (algorithm G).val = (Finset.univ.filter (clique G)).card := by
  obtain ⟨c,C,hC,h⟩ := deterministic_hyperclique start
  refine ⟨c,C+C,add_pos hC hC,fun n hn => ⟨(h n hn).1,fun G => ⟨?_,exact_count G⟩⟩⟩
  have hb := ((h n hn).2 (prepare G).val).1
  rw [cost,Nat.cast_add,add_mul]
  exact add_le_add ((Nat.cast_le (α:=ℝ) |>.mpr (prepare_budget selected start G)).trans hb) hb

end HCU.Plain
end

/- Part: Tags -/
section
/-! Variable tags are gathered by the computed permutation, not by
enumerating decompositions. The reversed orientation only interchanges
the last two input coordinates. -/
namespace HCU.Address
open Run HC4 Fintype
variable {ℓ b U W q d J : ℕ}
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

def tagTrace (p : Slab ℓ U b d) (s : Fin d → Channel W)
    (e side : Bool) (i : Fin ℓ) : Run ℕ :=
  link (Run.tab fun t : Fin U =>
    link (Run.tab fun j : Fin b => addCost 3 (fetch (s (p ((i,t),j))))) fun x =>
      fetch (x,e,side)) (encode (prodIndex (letters (channels W) b)
        (prodIndex finTwoEquiv.symm finTwoEquiv.symm)))

theorem tagTrace_val (p : Slab ℓ U b d) (s : Fin d → Channel W) (side : Bool) (i : Fin ℓ) :
    (tagTrace p s (Plan.orient s).val side i).val = (tagBook W b U (tile p s side i)).val := by
  simp only [tagTrace,link,Run.tab,addCost,fetch,encode_eq,Plan.orient_val]
  rfl

theorem tagTrace_ticks (p : Slab ℓ U b (span U b ℓ)) (s : Fin (span U b ℓ) → Channel W)
    (e side : Bool) (i : Fin ℓ) (hb : 0 < b) :
    (tagTrace p s e side i).ticks ≤ addressCost J (span U b ℓ) := by
  let d := span U b ℓ
  have h1 : U*b ≤ d := by
    change U*b ≤ ℓ*U*b
    exact Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left U (Nat.zero_lt_of_lt i.isLt))
  have h2 : U ≤ d := (Nat.le_mul_of_pos_right _ hb).trans h1
  have he : 1+U*(1+b*5+1+1)+(1+U*(U+4)) ≤ addressCost J d := by
    refine le_trans ?_ (Nat.mul_le_mul_right ((d+1)^3)
      (Nat.le_mul_of_pos_right 256 (Nat.succ_pos J)))
    have hsq := Nat.pow_le_pow_left h2 2
    nlinarith [Nat.zero_le (d^3)]
  refine le_trans (link_bound (n:=1+U*(1+b*5+1+1)) ?_ (fun u => encode_ticks _ u)) he
  simp only [Run.tab,link,addCost,fetch,Finset.sum_const,Finset.card_univ,card_fin,smul_eq_mul] <;> exact le_rfl

def flippedTrace (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ)) : Run ℕ :=
  join3 q d (unpackTrace (q:=q) p v (fun t i => (t i).1))
    (unpackTrace (q:=q) p v (fun t i => (t i).2.2))
    (unpackTrace (q:=q) p v (fun t i => (t i).2.1))

theorem flippedTrace_val (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ)) :
    (flippedTrace (q:=q) p v).val = (faceBook q d (twist ((storage q p).symm v))).val := by
  simp only [flippedTrace,join3_val,unpackTrace_val]
  rfl

theorem flippedTrace_ticks (p : Slab ℓ U b d) (v : Fin (src q b U ^ ℓ))
    (h : ℓ ≤ d) :
    (flippedTrace (q:=q) p v).ticks ≤ addressCost J d :=
  join3_ticks _ _ J _ _ _ (unpackTrace_ticks _ _ _ h)
    (unpackTrace_ticks _ _ _ h) (unpackTrace_ticks _ _ _ h)

end HCU.Address
end
