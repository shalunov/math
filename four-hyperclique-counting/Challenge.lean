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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! # Deterministic 4-hyperclique counting
The assertions are at the end. All indexing, loops, and cost definitions are
here to fix the model independently of the proof. In particular the existential
witness consists only of finite data and never takes the input size as a parameter.
The separate circuit statement uses binary gates; constants precede the input.
-/
@[expose] public section
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 1200000

noncomputable section
open Finset Fintype
open scoped Classical
namespace HC
/-- A syntactic division-free straight-line program. The variables in scope
after one gate include its result (`none`) and all previous registers (`some`). -/
inductive Circuit : Type → Type 1 where
  | ret {V : Type} (x : V) : Circuit V
  | add {V : Type} (x y : V) (p : Circuit (Option V)) : Circuit V
  | mul {V : Type} (x y : V) (p : Circuit (Option V)) : Circuit V

namespace Circuit
variable {V R S : Type} [CommRing R] [CommRing S]
/-- Binary gates before the return instruction. -/
def gates : {V : Type} → Circuit V → ℕ
  | _, .ret _ => 0
  | _, .add _ _ p | _, .mul _ _ p => p.gates+1

/-- Extend the registers with one gate result. -/
def env (z : R) (x : V → R) : Option V → R
  | none => z
  | some i => x i

/-- Run the straight-line program on its initial registers. -/
def eval : {V : Type} → Circuit V → (V → R) → R
  | _, .ret i, x => x i
  | _, .add i j p, x => p.eval (env (x i+x j) x)
  | _, .mul i j p, x => p.eval (env (x i*x j) x)
end Circuit
end HC

namespace HC4
section
variable {W H L q d : ℕ}
/-- One of 2W+2 coefficient channels. -/
abbrev Channel (W : ℕ) := Fin ((W+1)+(W+1))
/-- Signed channel index, from −W to W+1. -/
def offset {W : ℕ} (j : Channel W) : ℤ := (j.val : ℤ) - W
/-- Nonnegative cutoff in the chosen orientation. -/
def budget (H : ℕ) (j : Channel W) (b : Bool) : ℕ :=
  ((2:ℤ)*H+1 + if b then -offset j else offset j).toNat
/-- Use the first orientation if the signed offsets sum to a nonnegative integer. -/
def direct (js : Fin d → Channel W) : Bool :=
  decide ((0 : ℤ) ≤ ∑ i, offset (js i))
/-- Length-d strings on a q-letter alphabet. -/
abbrev Words (q d : ℕ) := Fin d → Fin q
/-- A b-letter channel block. -/
abbrev Block (b W : ℕ) := Fin b → Channel W
/-- Paired alphabet size in the six-index representation. -/
def side (N : ℕ) : ℕ := (3*N)^2
/-- Base used to count available labels. -/
def seed (N : ℕ) := N^2 / 2
/-- Number of channels per digit. -/
def channels (W : ℕ) := W+1+(W+1)
/-- A block, an orientation bit and the side of the contraction. -/
abbrev Tag (b W : ℕ) := Block b W × Bool × Bool
/-- A U-tuple of packed triples with first letter type X. -/
abbrev TripleWord (q b U : ℕ) (X : Type) :=
  Fin U → X × Words q b × Words q b
/-- Packed input alphabet of a block transform. -/
abbrev Source (q b U : ℕ) := TripleWord q b U (Words q b)
/-- Packed output alphabet with an r-letter leading symbol. -/
abbrev Dest (q b U r : ℕ) := TripleWord q b U (Fin r)
/-- Slab number and position inside a slab. -/
abbrev Bundle (ℓ U : ℕ) := Fin ℓ × Fin U
end

section
variable {A : Type} {d : ℕ}
/-- Prepend a prescribed letter to an index word. -/
def consA (a : A) (x : Fin d → A) : Fin (d+1) → A := Fin.cons (α:=fun _ => A) a x
end

section
variable {H W N b q r U rank d ℓ : ℕ} {R X Y : Type}
/-- An ℓ by U array of indices. -/
abbrev Grid (ℓ U : ℕ) (I : Type) := Fin ℓ → Fin U → I
/-- Grid of b-letter input words. -/
abbrev XGrid (ℓ U q b : ℕ) := Grid ℓ U (Words q b)
/-- Grid of output indices. -/
abbrev YGrid (ℓ U r : ℕ) := Grid ℓ U (Fin r)

/-- Group corresponding positions of three arrays into triples. -/
def pack {M : Type} (e : X ≃ XGrid ℓ U q b) (p : Y ≃ Grid ℓ U M) :
    (Y × X × X) ≃ (Fin ℓ → TripleWord q b U M) where
  toFun z := fun m t => (p z.1 m t, e z.2.1 m t, e z.2.2 m t)
  invFun w := (p.symm (fun m t => (w m t).1),e.symm (fun m t => (w m t).2.1),
      e.symm (fun m t => (w m t).2.2))
  left_inv := by intro z; simp
  right_inv := by intro w; ext u v <;> simp

/-- Read an input cell through the grouped index. -/
def packin (e : X ≃ XGrid ℓ U q b) (A : X → X → X → R)
    (x : Fin ℓ → Source q b U) : R :=
  let a := (pack e e).symm x
  A a.1 a.2.1 a.2.2
/-- A dense table in three indices. -/
abbrev Table (X R : Type) := X → X → X → R
/-- Exchange the last two arguments of a table. -/
def flipW (A : Table X R) : Table X R := fun a i j => A a j i
/-- Exchange the last two coordinates of a triple. -/
def twist (z : Y × X × X) : Y × X × X := (z.1,z.2.2,z.2.1)
/-- A bijection between grouped and original digit positions. -/
abbrev Slab (ℓ U b d : ℕ) := Bundle ℓ U × Fin b ≃ Fin d
/-- Reshape a word by a bijection of digit positions. -/
def gridEq (q : ℕ) (p : Slab ℓ U b d) : Words q d ≃ XGrid ℓ U q b where
  toFun x := fun m t j => x (p ((m,t),j))
  invFun a := fun i => a (p.symm i).1.1 (p.symm i).1.2 (p.symm i).2
  left_inv := by intro x; funext i; simp
  right_inv := by intro a; funext m t j; simp

/-- The block tags of a channel word in one contraction. -/
def tile (p : Slab ℓ U b d) (s : Fin d → Channel W) (δ : Bool) : Grid ℓ U (Tag b W) :=
  fun m t => ((fun j => s (p ((m,t),j))), direct s, δ)
/-- Total digit count in ℓ slabs of U blocks with b letters each. -/
def span (U b ℓ : ℕ) := ℓ*U*b
end

section
variable {J L X R : Type}
/-- Three label maps forcing coincident vertices under three pair matches. -/
structure Label (J L : Type) where
  a : J → L
  b : J → L
  c : J → L
  force : ∀ x y z, a x = a y → b x = b z → c y = c z → x = y ∧ y = z
/-- A vertex triple. -/
abbrev Face (X : Type) := X × X × X
/-- An ordered vertex quadruple. -/
abbrev Corners (X : Type) := X × X × X × X

namespace Label
variable (t : Label J L) (e : (L × L) ↪ X)

/-- Joint a,a label of vertices one and two. -/
def i₀ (u v : J) := e (t.a u,t.a v)
/-- Joint b,a label of vertices one and three. -/
def a₀ (u w : J) := e (t.b u,t.a w)
/-- Joint b,b label of vertices two and three. -/
def j₀ (v w : J) := e (t.b v,t.b w)
/-- Joint c,a label of vertices one and four. -/
def k₀ (u z : J) := e (t.c u,t.a z)
/-- Joint c,b label of vertices two and four. -/
def b₀ (v z : J) := e (t.c v,t.b z)
/-- Joint c,c label of vertices three and four. -/
def l₀ (w z : J) := e (t.c w,t.c z)

/-- Address of the face omitting vertex four. -/
def α : Face J → Face X
  | (u,v,w) => (t.a₀ e u w,t.i₀ e u v,t.j₀ e v w)
/-- Address of the face omitting vertex three. -/
def β : Face J → Face X
  | (u,v,z) => (t.b₀ e v z,t.i₀ e u v,t.k₀ e u z)
/-- Address of the face omitting vertex two. -/
def γ : Face J → Face X
  | (u,w,z) => (t.a₀ e u w,t.l₀ e w z,t.k₀ e u z)
/-- Address of the face omitting vertex one. -/
def δ : Face J → Face X
  | (v,w,z) => (t.b₀ e v z,t.l₀ e w z,t.j₀ e v w)
end Label
end

section
variable {n : ℕ} {R : Type}
/-- An input table number and a triple of indices. -/
abbrev Input (n : ℕ) := Fin 4 × Face (Fin n)
/-- Select one of the four input tables. -/
def tab (v : Input n → R) (i : Fin 4) : Table (Fin n) R := fun x y z => v (i,x,y,z)
end
namespace Modular
/-- One more than the denominator times an output bound. -/
def modulus (D L : ℕ) := D*L+1
end Modular
namespace Uniformity
/-- The label table is used repeatedly; the input is padded by less than a
factor `radix`. All these parameters, except `digits`, precede the input. -/
def scale (N : ℕ) := 2*N^2+3
/-- Fixed transform length per base digit. -/
def width (N : ℕ) := 10000 * scale N
/-- Paired coordinates represented by a base digit. -/
def block (N U b : ℕ) := span U b (width N)
/-- Number of seed labels represented by a base digit. -/
def radix (N U b : ℕ) := seed N ^ block N U b
/-- Number of base digits for the padded instance. -/
def digits (N U b n : ℕ) := Nat.log (radix N U b) n + 1
/-- Transform length for size n. -/
def length (N U b n : ℕ) := width N * digits N U b n
lemma dimension (N U b n : ℕ) :
    span U b (length N U b n) = digits N U b n * block N U b := by
  unfold span length block span; ring
end Uniformity
end HC4
end

/-! ## Strict finite arrays
Every tabulation materializes its entries, every fold reads all its inputs.
Array views permute indices. In particular, stored results are never recomputed. -/
namespace HCU
variable {A B C R : Type}
/-- Value paired with the number of strict array events used. -/
structure Run (A : Type) where
  val : A
  ticks : ℕ

namespace Run
/-- One primitive read or scalar event. -/
def fetch (x : A) : Run A := ⟨x,1⟩
/-- Sequence two computations summing their costs. -/
def link (x : Run A) (f : A → Run B) : Run B :=
  ⟨(f x.val).val,x.ticks+(f x.val).ticks⟩
/-- Allocate a finite array, charging every output write. -/
def tab [Fintype A] (f : A → Run B) : Run (A → B) :=
  ⟨fun i => (f i).val,1+∑ i, ((f i).ticks+1)⟩
/-- Allocate an accumulator and add one value per finite index. -/
def fold [Fintype A] [AddCommMonoid R] (f : A → Run R) : Run R :=
  ⟨∑ i, (f i).val,1+∑ i, ((f i).ticks+1)⟩
/-- Multiply two computed scalars including both costs. -/
def times [Mul R] (x y : Run R) : Run R := ⟨x.val*y.val,x.ticks+y.ticks+1⟩

/-- Add an explicit charge for auxiliary operations. -/
def addCost (n : ℕ) (x : Run A) : Run A := ⟨x.val,n+x.ticks⟩
end Run
end HCU

namespace HCU.Sort
variable {d m b ℓ U : ℕ}
/-- Stable sorting key: break ties by original position. -/
def key (w : Fin d → ℕ) (i : Fin d) := w i * d + i.val

lemma key_lt (w : Fin d → ℕ) {i j : Fin d} (h : w i < w j) :
    key w i < key w j := by
  have e := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at e
  unfold key
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.le_trans e (Nat.le_add_right _ _))

lemma key_inj (w : Fin d → ℕ) : Function.Injective (key w) := by
  intro i j h
  rcases lt_trichotomy (w i) (w j) with h'|h'|h'
  · exact (ne_of_lt (key_lt w h') h).elim
  · unfold key at h
    rw [h'] at h
    exact Fin.ext (Nat.add_left_cancel h)
  · exact (ne_of_lt (key_lt w h') h.symm).elim

/-- Positions strictly preceding an index in stable order. -/
def before (w : Fin d → ℕ) (i : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j => key w j < key w i

@[simp] lemma mem_before (w : Fin d → ℕ) (i j : Fin d) :
    j ∈ before w i ↔ key w j < key w i := by simp [before]

/-- Ordinal position under the stable ordering. -/
def pos (w : Fin d → ℕ) (i : Fin d) : Fin d :=
  ⟨(before w i).card, by
    have lt : before w i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,fun h => ?_⟩
      simpa using h (Finset.mem_univ i)
    simpa using Finset.card_lt_card lt⟩

lemma pos_lt (w : Fin d → ℕ) {i j : Fin d} (h : key w i < key w j) :
    pos w i < pos w j := by
  change (before w i).card < (before w j).card
  apply Finset.card_lt_card
  constructor
  · intro a ha
    exact (mem_before _ _ _).2 (lt_trans ((mem_before _ _ _).1 ha) h)
  · intro e
    have hi := e ((mem_before w j i).2 h)
    simp at hi

lemma pos_inj (w : Fin d → ℕ) : Function.Injective (pos w) := by
  intro i j h
  rcases lt_trichotomy (key w i) (key w j) with h'|h'|h'
  · exact (ne_of_lt (pos_lt w h') h).elim
  · exact key_inj w h'
  · exact (ne_of_lt (pos_lt w h') h.symm).elim

/-- Recover the original index from its position by a finite sum. -/
def select (w : Fin d → ℕ) (k : Fin d) : ℕ :=
  ∑ i, if pos w i = k then i.val else 0

lemma select_pos (w : Fin d → ℕ) (i : Fin d) :
    select w (pos w i) = i.val := by
  simp [select, (pos_inj w).eq_iff]

lemma select_lt (w : Fin d → ℕ) (k : Fin d) : select w k < d := by
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp (pos_inj w)) k
  rw [select_pos]
  exact i.isLt

/-- Permutation from sorted to original order, with its inverse. -/
def sorted (w : Fin d → ℕ) : Fin d ≃ Fin d where
  toFun k := ⟨select w k, select_lt w k⟩
  invFun := pos w
  left_inv k := by
    obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp (pos_inj w)) k
    exact congrArg (pos w) (Fin.ext (select_pos w i))
  right_inv i := Fin.ext (select_pos w i)

/-- Flatten a pair after exchanging its coordinates. -/
def transposed (m b : ℕ) : Fin m × Fin b ≃ Fin (m*b) :=
  (Equiv.prodComm (Fin m) (Fin b)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm b m)))
end HCU.Sort

namespace HCU.Bits
open Run
/-- Compute a power by repeated multiplication. -/
def power (a : ℕ) : ℕ → Run ℕ
  | 0 => fetch 1
  | i+1 => link (power a i) fun x => fetch (x*a)
/-- A length calculation by division. Input n≥1. -/
def size (a n : ℕ) (ha : 1 < a) : Run ℕ :=
  if e : n < a then fetch 1 else
    link (fetch (n/a)) fun _ =>
    link (size a (n/a) ha) fun j => fetch (j+1)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) ha
end HCU.Bits

namespace HCU
open Run Fintype HC4
variable {d b ℓ U W H : ℕ}
namespace Plan
/-- Cutoff vector for the chosen orientation. -/
def weights (H : ℕ) (s : Fin d → Channel W) (e : Bool) : Fin d → ℕ :=
  fun i => budget H (s i) e

/-- Sum offsets and determine orientation. -/
def orient (s : Fin d → Channel W) : Run Bool :=
  link (fold (fun i => fetch (offset (s i)))) (fun z => fetch (decide ((0 : ℤ) ≤ z)))
/-- Compute all stable sort keys. -/
def keys (w : Fin d → ℕ) := Run.tab (fun i => fetch (Sort.key w i))

/-- Count strictly smaller keys for every key. -/
def counts (v : Fin d → ℕ) :=
  Run.tab (fun i => fold (fun j => fetch (if v j < v i then 1 else 0 : ℕ)))

/-- Invert the computed position table by scanning all indices. -/
def reorder (v : Fin d → ℕ) :=
  Run.tab (fun k : Fin d => fold (fun i => fetch (if v i = k.val then i.val else 0 : ℕ)))

lemma counts_val (w : Fin d → ℕ) (i : Fin d) :
    (counts (keys w).val).val i = (Sort.pos w i).val := by
  change (∑ j, if Sort.key w j < Sort.key w i then 1 else 0 : ℕ) =
     (Finset.univ.filter fun j => Sort.key w j < Sort.key w i).card
  rw [← Finset.sum_filter]
  simp

lemma reorder_val (w : Fin d → ℕ) (k : Fin d) :
    (reorder (counts (keys w).val).val).val k = Sort.select w k := by
  change (∑ i, if (counts (keys w).val).val i = k.val then i.val else 0) =
    ∑ i, if Sort.pos w i = k then i.val else 0
  refine Finset.sum_congr rfl ?_
  intro i _
  exact ite_cond_congr ((congrArg (· = k.val) (counts_val w i)).trans (propext Fin.val_inj))

/-- Compute both directions of the sorting permutation. -/
def order (w : Fin d → ℕ) : Run (Fin d ≃ Fin d) :=
  let r := counts (keys w).val
  let s := reorder r.val
  let x : Fin d → Fin d := fun k => ⟨s.val k, by
    change (reorder (counts (keys w).val).val).val k < d
    rw [reorder_val]; exact Sort.select_lt _ _⟩
  let y : Fin d → Fin d := fun i => ⟨r.val i, by
    change (counts (keys w).val).val i < d
    rw [counts_val]; exact (Sort.pos w i).isLt⟩
  have hx : x = ⇑(Sort.sorted w) := funext fun k => Fin.ext (reorder_val w k)
  have hy : y = ⇑(Sort.sorted w).symm := funext fun i => Fin.ext (counts_val w i)
  ⟨⟨x,y,by rw [hx,hy]; exact (Sort.sorted w).left_inv,
          by rw [hx,hy]; exact (Sort.sorted w).right_inv⟩,
    (keys w).ticks+r.ticks+s.ticks⟩
/-- Group sorted digits into equal slabs using a transposed layout. -/
def layout (ℓ U b H : ℕ) (s : Fin (ℓ*U*b) → Channel W) :
    Run (Bool × Slab ℓ U b (ℓ*U*b)) :=
  link (orient s) fun e =>
  link (Run.tab (fun i => fetch (budget H (s i) e))) fun w =>
  link (order w) fun p =>
  fetch (e, (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    ((Sort.transposed (ℓ*U) b).trans p))
end Plan
end HCU

namespace HCU
open Fintype HC4
variable {n a p q m D d : ℕ} {I J R : Type}
/-- A base-a representation with exactly m digits, low order first. -/
def digits (h : n ≤ a^m) : Fin n ↪ Words a m :=
  (Fin.castLEEmb h).trans finFunctionFinEquiv.symm.toEmbedding

/-- Apply the fixed label maps independently to each digit. -/
def rep (L : Label (Fin a) (Words p D)) (h : n ≤ a^m) :
    Label (Fin n) (Fin m → Words p D) where
  a i j := L.a (digits h i j)
  b i j := L.b (digits h i j)
  c i j := L.c (digits h i j)
  force x y z e f g := by
    have hxyz (j : Fin m) := L.force (digits h x j) (digits h y j)
      (digits h z j) (congrFun e j) (congrFun f j) (congrFun g j)
    exact ⟨(digits h).injective (funext fun j => (hxyz j).1),
      (digits h).injective (funext fun j => (hxyz j).2)⟩

/-- Pack two sequences of equal blocks into one word. -/
def blockPair (base : Words p D × Words p D ↪ Words q D)
    (hd : d = m*D) : ((Fin m → Words p D) × (Fin m → Words p D)) ↪ Words q d where
  toFun w i :=
    let j : Fin m × Fin D := finProdFinEquiv.symm (Fin.cast hd i)
    base (w.1 j.1,w.2 j.1) j.2
  inj' := by
    intro x y h
    have he (j : Fin m) : (x.1 j,x.2 j) = (y.1 j,y.2 j) := by
      apply base.injective
      funext k
      simpa using congrFun h (Fin.cast hd.symm (finProdFinEquiv (j,k)))
    exact Prod.ext (funext fun j => (Prod.mk.inj (he j)).1)
      (funext fun j => (Prod.mk.inj (he j)).2)

/-- Combine two base-3N letters into a base-(3N)² letter. -/
def basicPair (N D : ℕ) : Words (3*N) D × Words (3*N) D ↪ Words (side N) D where
  toFun z i := Fin.cast (show 3*N*(3*N)=side N by rw [side,sq])
    (finProdFinEquiv (z.1 i,z.2 i))
  inj' := by
    intro x y e
    have h (i : Fin D) : (x.1 i,x.2 i) = (y.1 i,y.2 i) := by
      apply finProdFinEquiv.injective
      apply Fin.ext
      exact congrArg (Fin.val (n:=side N)) (congrFun e i)
    exact Prod.ext (funext fun i => (Prod.mk.inj (h i)).1)
      (funext fun i => (Prod.mk.inj (h i)).2)

/-- Explicit indices for each of the four dense input tensors. -/
def faceIndex (n : ℕ) : Face (Fin n) ≃ Fin (n*(n*n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- Flatten a table number and three indices, last coordinate fastest. -/
def inputIndex (n : ℕ) : Input n ≃ Fin (4*(n*(n*n))) :=
  (Equiv.prodCongr (Equiv.refl _) (faceIndex n)).trans finProdFinEquiv

/-- Enumerate all dense face addresses in lexicographic order. -/
def faces (n : ℕ) : List (Face (Fin n)) :=
  (List.finRange (n*(n*n))).map (faceIndex n).symm
section Writes
variable [DecidableEq J] (h : I → J) (v : I → R)

/-- Sequential overwrites. `Function.update` describes a single RAM store. -/
def writes (t : J → R) (xs : List I) :=
  xs.foldl (fun state i => Function.update state (h i) (v i)) t
end Writes
variable [CommRing R]
/-- Zero the target, then insert source cells at prescribed addresses. -/
def scatter (addr : Face (Fin n) → Face (Words q d)) (A : Table (Fin n) R) :
    Run (Table (Words q d) R) :=
  let cells := writes addr (fun i => A i.1 i.2.1 i.2.2) 0 (faces n)
  ⟨fun x y z => cells (x,y,z),1+card (Face (Words q d)) + (faces n).length*3⟩
end HCU

namespace HCU
open Run Fintype
open HC4
variable {A B C K R : Type} [CommRing R]
    [Fintype A] [Fintype B] [Fintype C] {r d : ℕ}
/-- Kronecker sweep. Source slices are regular-stride views indexed by a fixed
leading letter. The recursively computed rows are stored, not inline-expanded. -/
def sweep : {d : ℕ} → (Fin d → A → B → R) → ((Fin d → A) → R) → Run ((Fin d → B) → R)
  | 0, _, v => Run.tab (fun _ => fetch (v Fin.elim0))
  | d+1, W, v =>
    link (Run.tab (fun a : A => sweep (d:=d) (fun i => W i.succ)
      (fun x => v (consA a x)))) (fun rows =>
      Run.tab (fun y : Fin (d+1) → B => fold (fun a : A =>
        times (fetch (rows a (fun i => y i.succ))) (fetch (W 0 a (y 0))))))
/-- Upper bound for one recursive transform of rank r. -/
def sw (d r : ℕ) := (10*(r+1)*d+3)*r^d
/-- Transform two arrays, multiply pointwise, and transform back. -/
def pair (F G : Fin d → A → Fin r → R) (P : Fin d → Fin r → C → R)
    (v w : (Fin d → A) → R) : Run ((Fin d → C) → R) :=
  link (sweep F v) fun x =>
    link (sweep G w) fun y =>
      link (Run.tab (fun s => times (fetch (x s)) (fetch (y s)))) fun z => sweep P z
end HCU

namespace HCU
open Run Fintype HC4
variable {N H W b r U q rank ℓ d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
/-- Tag vector, map selector, letter, and rank index. -/
abbrev Keys (q W b U r rank : ℕ) :=
  (Fin U → Tag b W) ×
  ((Source q b U ⊕ Source q b U ⊕ Dest q b U r) × Fin rank)
/-- The finite coefficient table of the three local linear maps. -/
abbrev Core (R : Type) (q W b U r rank : ℕ) := Keys q W b U r rank → R
/-- A dense table on three words. -/
abbrev Arg (q d : ℕ) (R : Type) := Table (Words q d) R
/-- Packed output of a length-ℓ transform. -/
abbrev Out (ℓ U q b r : ℕ) := Fin ℓ → Dest q b U r

/-- Build the matrix triple from the per-slab digits, then apply the sweeps. -/
def multiply (k : Core R q W b U r rank) (p : Slab ℓ U b d)
    (t : Grid ℓ U (Tag b W)) (A B : Arg q d R) : Run (Out ℓ U q b r → R) :=
  let e := gridEq q p
  link (Run.tab (fun x => fetch (packin e A x))) fun v =>
  link (Run.tab (fun y => fetch (packin e B y))) fun w =>
  pair (fun i x j => k (t i,Sum.inl x,j))
    (fun i y j => k (t i,Sum.inr (Sum.inl y),j))
    (fun i j z => k (t i,Sum.inr (Sum.inr z),j)) v w
/-- Event bound for one packed multiplication. -/
def mc (ℓ rank : ℕ) := 2*(1+rank^ℓ*2) + (3*sw ℓ rank + (1 +rank^ℓ*4))
/-- The outer dot product can be performed in the common packed address space.
The second output is read with its last two factors interchanged. -/
def dot (k : Core R q W b U r rank) (p : Slab ℓ U b d) (s : Fin d → Channel W)
    (A B C D : Arg q d R) : Run R :=
  let e := pack (gridEq q p) (Equiv.refl (YGrid ℓ U r))
  link (multiply k p (tile p s true) A B) fun x =>
  link (multiply k p (tile p s false) C D) fun y =>
  fold (fun z => times (fetch (x (e z))) (fetch (y (e (twist z)))))
/-- Event bound for two multiplications and their contraction. -/
def dc (ℓ rank : ℕ) := 2*mc ℓ rank + (1+rank^ℓ*4)
/-- Evaluate the contribution of one channel word. -/
def word (H : ℕ) (k : Core R q W b U r rank) (s : Fin (span U b ℓ) → Channel W)
    (A B C D : Arg q (span U b ℓ) R) : Run R :=
  link (Plan.layout ℓ U b H s) fun ep =>
    if ep.1 then dot k ep.2 s A B C D
    else dot k ep.2 s (flipW A) (flipW D) (flipW C) (flipW B)
/-- Event bound including planning one word. -/
def wc (d ℓ rank : ℕ) := 20*(d+1)^2+dc ℓ rank
/-- Accumulate contributions over all channel words. -/
def outer (H ℓ : ℕ) (k : Core R q W b U r rank) (A B C D : Arg q (span U b ℓ) R) :
    Run R :=
  fold (fun s => word (ℓ:=ℓ) H k s A B C D)
/-- Event bound over all words, including accumulation. -/
def oc (W d ℓ rank : ℕ) := 1 + channels W ^ d * (wc d ℓ rank + 1)
end HCU

namespace HCU
open Run Fintype HC4
open HC4.Uniformity (radix block length dimension)
variable {N H W b r U q rank ℓ d n a m D p : ℕ} {K R S : Type}
    [Field K] [CommRing R] [CommRing S]
/-- Scatter the four input arrays, then contract them. -/
def exec (H ℓ : ℕ) (k : Core R q W b U r rank)
    (L : Label (Fin n) (Fin m → Words p D))
    (e : ((Fin m → Words p D) × (Fin m → Words p D)) ↪ Words q (span U b ℓ))
    (v : Input n → R) : Run R :=
  link (scatter (L.α e) (HC4.tab v 0)) fun A =>
  link (scatter (L.β e) (HC4.tab v 1)) fun B =>
  link (scatter (L.γ e) (HC4.tab v 2)) fun C =>
  link (scatter (L.δ e) (HC4.tab v 3)) fun D' =>
  outer H ℓ k A B C D'
/-- Event bound including all four scatter calls. -/
def ec (W d ℓ rank : ℕ) := 4*(1+4*rank^ℓ)+oc W d ℓ rank
/-- Fixed seed-label table, independent of input size. -/
abbrev LabelTable (N U b : ℕ) :=
  Label (Fin (radix N U b)) (Words (3*N) (block N U b))
/-- The bound on `n` is computed by logarithm, not supplied as advice. -/
def admissible (N U b : ℕ) := 1 < radix N U b

lemma fits (hg : admissible N U b) (n : ℕ) :
    n ≤ radix N U b ^ Uniformity.digits N U b n :=
  (Nat.lt_pow_succ_log_self hg n).le

/-- A fixed label, and fixed coefficient table p over the chosen evaluation
ring. No f, T, asymptotic choice function or tensor decomposition is used here. -/
def program (H : ℕ) (hg : admissible N U b) (L : LabelTable N U b)
    (k : Core R (side N) W b U r rank) (v : Input n → R) : Run R :=
  exec H (length N U b n) k (rep L (fits hg n))
    (blockPair (basicPair N (block N U b)) (dimension N U b n)) v
end HCU

namespace HCU
open HC4 HC4.Modular Run Fintype
variable {N H W b r U rank n p D : ℕ} {I R S : Type} [Fintype I]
   [CommRing R] [CommRing S]
/-- Cast the dense natural input to the evaluation ring. -/
def inputs (R : Type) [CommRing R] (v : Input n → ℕ) : Input n → R :=
  fun i => (v i:R)
/-- The physical input consists of 4 contiguous dense n×n×n arrays.
A p=0 cell is Boolean. The last coordinate varies fastest. -/
abbrev Data (p n : ℕ) := Fin (4*(n*(n*n))) → Fin (n^p+1)
/-- Read a weight by its four-dimensional index. -/
def interpret (v : Data p n) (i : Input n) : ℕ := (v (inputIndex n i)).val
/-- Largest sum of n⁴ products of four weights at most nᵖ. -/
def bound (p n : ℕ) := n^4*(n^p)^4
/-- Modulus for reconstructing a natural answer exactly. -/
def modSize (D p n : ℕ) := modulus D (bound p n)
/-- The recovery modulus is positive, so residues have a canonical value. -/
instance mod_nonzero : NeZero (modSize D p n) := ⟨Nat.succ_ne_zero _⟩

/-- Reduce coefficients, evaluate modulo D·bound+1 and read the residue. -/
def solve (H : ℕ) (hg : admissible N U b) (L : LabelTable N U b)
    (D : ℕ) (c : Core ℤ (side N) W b U r rank) (v : Data p n) : Run ℕ :=
  let Z := ZMod (modSize D p n)
  link (Run.tab (fun i => times (fetch (c i:Z)) (fetch (-(bound p n : Z))))) fun k =>
  link (program H hg L k (inputs Z (interpret v))) fun x =>
  fetch x.val
/-- Number of scalars in the finite coefficient table. -/
def constants (N W b U r rank : ℕ) := card (HCU.Keys (side N) W b U r rank)
/-- Event envelope including coefficient initialization and readout. -/
def total (N W b U r rank n : ℕ) :=
  let ℓ := Uniformity.length N U b n
  1+constants N W b U r rank * 4 + (ec W (span U b ℓ) ℓ rank+1)
/-- Number of channel digits for this input. -/
def depth (N U b n : ℕ) := span U b (Uniformity.length N U b n)

/-- A single address envelope. Besides total allocation/write events it covers
the inputs, fixed data, modular temporary sums, mixed-radix powers, sort keys,
all channel and transform loops and both signed and unsigned constants.
The fixed allowance J is chosen after the start-up search and before n. -/
def envelope (N H W b U r rank p D J n : ℕ) :=
  let ℓ := Uniformity.length N U b n
  let d := depth N U b n
  J + total N W b U r rank n + 4*n^3 + (n^p + 1) + 2*modSize D p n +
    Uniformity.radix N U b ^ Uniformity.digits N U b n +
    (4*H+2*W+b+U+r+rank+10)*(d+1)^2 + channels W^d + rank^ℓ +
    (side N)^d
/-- Linear bit length of addresses and residue words. +1 for carry/sign. -/
def widthOf (v : ℕ) := Nat.log 2 v + 1
/-- All per-event indexing operations, including the conversion of each of
d digits with a length-d power ladder, are charged at least this many steps.
Padded slots for fixed local tuple lookups, base changes and loop counters
are controlled by J. -/
def addressCost (J d : ℕ) := 256*(J+1)*(d+1)^3

/-- One comparison, shift, add/subtract or transfer of w bits costs w+1.
The model also charges this quadratic allowance for index products/quotients. -/
def arithmeticCost (w : ℕ) := 64*(w+1)^2

/-- Total bit-weighted indexed-array time. The additional event is the
header, including the size and modulus calculation; start is any finite
fixed preprocessing cost. -/
def time (start J d w t : ℕ) := start + addressCost J d * arithmeticCost w * (t+1)
/-- Common bit-width bounds on arrays, indices and arithmetic data. -/
structure Safe (N H W b U r rank p D J n w : ℕ) : Prop where
  fixed : J < 2^w
  memory : total N W b U r rank n < 2^w
  input : 4*n^3 < 2^w
  entry : n^p+1 < 2^w
  modular : 2*modSize D p n < 2^w
  padding : Uniformity.radix N U b ^ Uniformity.digits N U b n < 2^w
  sorting : (4*H+2*W+b+U+r+rank+10)*(depth N U b n+1)^2 < 2^w
  channels : HC4.channels W^depth N U b n < 2^w
  tensors : rank^Uniformity.length N U b n < 2^w
  coordinate : (side N)^depth N U b n < 2^w
/-- Width computed from the address and arithmetic envelope. -/
def widthAt (N H W b U r rank p D J n : ℕ) :=
  widthOf (envelope N H W b U r rank p D J n)
/-- Boolean version: a clique is a choice of one vertex per class for
which all four input bits are one. No permutation or factorial correction. -/
def found {n : ℕ} (v : Data 0 n) (x : Corners (Fin n)) : Prop :=
  interpret v (0,x.1,x.2.1,x.2.2.1) = 1 ∧ interpret v (1,x.1,x.2.1,x.2.2.2) = 1 ∧
  interpret v (2,x.1,x.2.2.1,x.2.2.2) = 1 ∧ interpret v (3,x.2.1,x.2.2.1,x.2.2.2) = 1

/-- Test the four bits of a candidate four-partite clique. -/
instance foundDec {n : ℕ} (v : Data 0 n) : DecidablePred (found v) :=
  fun _ => by unfold found; infer_instance
end HCU

namespace HCU.Machine
/-- Header of dimensions, answer bound, modulus and word width. -/
structure Parameters where
  m : ℕ
  ℓ : ℕ
  d : ℕ
  B : ℕ
  modulus : ℕ
  w : ℕ

/-- Closed event bound with the two powers already computed. -/
def stepTotal (K rank ℓ d T P : ℕ) :=
  1+K*4+(4*(1+4*T)+(1+P*(20*(d+1)^2+
    (2*(2*(1+T*2)+(3*((10*(rank+1)*ℓ+3)*T)+(1+T*4)))+(1+T*4))+1))+1)
end HCU.Machine

namespace HCU.Plain
open HC4 Run Fintype
variable {n p : ℕ}
/-- A Boolean array with n³ cells; only increasing triples matter. -/
abbrev Hypergraph (n : ℕ) := Fin (n*(n*n)) → Bool

/-- The indicated triple has its bit set. -/
def edge (G : Hypergraph n) (x y z : Fin n) := G (faceIndex n (x,y,z)) = true

/-- A strictly increasing quadruple whose four triples are edges. -/
def clique (G : Hypergraph n) (v : Corners (Fin n)) : Prop :=
  let i := v.1
  let j := v.2.1
  let k := v.2.2.1
  let l := v.2.2.2
  i < j ∧ j < k ∧ k < l ∧ edge G i j k ∧ edge G i j l ∧ edge G i k l ∧ edge G j k l

/-- Test vertex order and the four permitted triples. -/
instance cliqueDec (G : Hypergraph n) : DecidablePred (clique G) := by
  intro v
  unfold clique edge
  dsimp only
  infer_instance

/-- Read an increasing edge, setting every other bit to zero. -/
def load (G : Hypergraph n) (x : Face (Fin n)) : Fin (n^0+1) :=
  if x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ G (faceIndex n x) = true then
    ⟨1,by simp⟩ else ⟨0,by simp⟩

/-- Materialize the four tables needed for ordinary counting. -/
def prepare (G : Hypergraph n) : Run (Data 0 n) :=
  Run.tab fun j => addCost 15 (fetch (load G ((inputIndex n).symm j).2))
end HCU.Plain

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace FourHyperclique
open HCU HC4 HCU.Run HCU.Machine

/-- The only variable data of the machine are these finitely many constants
and two finite tables. There is no function of input size, output or cost. -/
structure Design where
  N : ℕ
  H : ℕ
  W : ℕ
  b : ℕ
  r : ℕ
  U : ℕ
  rank : ℕ
  D : ℕ
  hg : HCU.admissible N U b
  L : HCU.LabelTable N U b
  c : HCU.Core ℤ (HC4.side N) W b U r rank

namespace Design
variable (M : Design) {p n : ℕ}

/-- Fixed data allowance, including numerator magnitudes. -/
def fixed (p : ℕ) :=
  1+p+M.D+M.N+M.H+M.W+M.b+M.U+M.r+M.rank+HC4.side M.N+
  3*Uniformity.radix M.N M.U M.b*Uniformity.block M.N M.U M.b+
  Uniformity.radix M.N M.U M.b + Uniformity.block M.N M.U M.b +
  constants M.N M.W M.b M.U M.r M.rank + ∑ i, (M.c i).natAbs

/-- Execute the four-table algorithm on the given input. -/
def run (v : Data p n) : Run ℕ :=
  solve M.H M.hg M.L M.D M.c v

/-- Length in bits of the common address envelope. -/
def width (p n : ℕ) :=
  widthAt M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n

/-- Price all strict events with the fixed startup charge. -/
def cost (start : ℕ) (v : Data p n) : ℕ :=
  time start (M.fixed p) (depth M.N M.U M.b n) (M.width p n) (M.run v).ticks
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
  link (Bits.size a n M.hg) fun m =>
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
/-- Charge the variable header as well as the padded tariff. This deliberately
double-counts the reserve for a header event included in the latter. -/
def fullCost (start : ℕ) (v : Data p n) :=
  (M.boot p n).ticks * arithmeticCost (M.width p n) + M.cost start v
open HCU.Plain

/-- Charge table preparation as well as the four-table algorithm. -/
def ordinaryCost (start : ℕ) (G : Hypergraph n) :=
  (prepare G).ticks * arithmeticCost (M.width 0 n) +
    M.fullCost start (prepare G).val

/-- Prepare ordered edge tables and run the fixed design. -/
def ordinary (G : Hypergraph n) : Run ℕ := link (prepare G) M.run

end Design
open HCU.Plain

/-- One fixed machine, for every positive size. First the strictly increasing
ordinary count, then a partite count, then polynomially bounded natural weights.
The last clause covers the explicit address and arithmetic envelopes. -/
theorem counting : ∃ M : Design,
  (∀ start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ G : Hypergraph n,
        (M.ordinaryCost start G:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.ordinary G).val = (Finset.univ.filter (clique G)).card) ∧
  (∀ start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data 0 n,
        (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.run v).val = (Finset.univ.filter (found v)).card) ∧
  (∀ p start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot p n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n,
        (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.run v).val =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (interpret v (0,i,j,k) * interpret v (1,i,j,l)) *
            (interpret v (2,i,k,l) * interpret v (3,j,k,l))) ∧
  (∀ p start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n (M.width p n) ∧
      M.width p n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n, (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ)) := by
  sorry

open HC
/-- The separate arithmetic circuit statement permits constants from the base
field and any target commutative algebra; it makes no uniform running-time claim. -/
theorem circuit (K : Type) [Field K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ p : Circuit (K ⊕ Fin 4 × Fin n × Fin n × Fin n),
      (p.gates:ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) ∧
      ∀ (R : Type) [CommRing R] (a : K →+* R) (v : Fin 4 × Fin n × Fin n × Fin n → R),
        p.eval (Sum.elim a v) =
          ∑ i, ∑ j, ∑ k, ∑ l, (v (0,i,j,k) * v (1,i,j,l)) * (v (2,i,k,l) * v (3,j,k,l)) := by
  sorry

end FourHyperclique
