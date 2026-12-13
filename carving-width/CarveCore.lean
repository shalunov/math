module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Arithmetic circuit model. The definitions are adapted from OpenAI/math,
lean/OAI/LinearAlgebra/MatrixExponent/{Rectangle,Integral}/Model.lean.
No matrix multiplication theorem is assumed by the graph reductions. -/

noncomputable section
namespace Carve.Model.Rectangle

abbrev Pos (i j : ℕ) := Fin i × Fin j
abbrev Var (i j k : ℕ) := Pos i k ⊕ Pos k j
def side (n : ℕ) (a : ℝ) : ℕ := ⌈(n : ℝ) ^ a⌉₊
end Carve.Model.Rectangle
end
noncomputable section
namespace Carve.Model.Integral

abbrev Pos := Rectangle.Pos
abbrev Var := Rectangle.Var
abbrev Poly (F : Type*) [CommRing F] (i j k : ℕ) := MvPolynomial (Var i j k) F
abbrev side := Rectangle.side

abbrev input (F : Type*) [CommRing F] {i j k : ℕ} (x : Var i j k) : Poly F i j k :=
  MvPolynomial.X x
inductive Build {K : Type*} [CommRing K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)

def initial (F : Type*) [CommRing F] (i j k : ℕ) : Set (Poly F i j k) :=
  Set.range (algebraMap F (Poly F i j k)) ∪ Set.range (input F)
def output (F : Type*) [CommRing F] {i j k : ℕ} (p : Pos i j) : Poly F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

def Computes (F : Type*) [CommRing F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

def Admissible (F : Type*) [CommRing F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)
def exponent (F : Type*) [CommRing F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

end Carve.Model.Integral
end

/-! Closure of division-free set circuits under formal substitution.
Every statement here is uniform over arbitrary field extensions and input sets. -/

noncomputable section
namespace Carve
open Carve.Model Integral
open MvPolynomial

variable {R R' : Type*} [CommRing R] [CommRing R'] {n m : ℕ}

theorem retain {S T : Set R} (p : Build S n T) : S ⊆ T := by
  induction p with
  | nil => exact Set.Subset.rfl
  | add _ _ _ ih | sub _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert ..)

theorem concatenate {S T U : Set R} (p : Build S n T) (q : Build T m U) :
    Build S (n + m) U := by
  induction q with
  | nil => exact p
  | add _ a b ih => exact ih.add a b
  | sub _ a b ih => exact ih.sub a b
  | mul _ a b ih => exact ih.mul a b

theorem transport (f : R →+* R') {S T : Set R} (p : Build S n T) {U : Set R'}
    (h : ∀ x ∈ S, f x ∈ U) :
    ∃ V, Build U n V ∧ ∀ x ∈ T, f x ∈ V := by
  induction p with
  | nil => exact ⟨_, .nil, h⟩
  | add p a b ih =>
    obtain ⟨V, q, hv⟩ := ih
    refine ⟨_, q.add (hv _ a) (hv _ b), ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl (map_add f _ _)
    · exact Or.inr (hv x hx)
  | sub p a b ih =>
    obtain ⟨V, q, hv⟩ := ih
    refine ⟨_, q.sub (hv _ a) (hv _ b), ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl (map_sub f _ _)
    · exact Or.inr (hv x hx)
  | mul p a b ih =>
    obtain ⟨V, q, hv⟩ := ih
    refine ⟨_, q.mul (hv _ a) (hv _ b), ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl (map_mul f _ _)
    · exact Or.inr (hv x hx)

theorem replay {S T U : Set R} (p : Build S n T) (h : S ⊆ U) :
    ∃ V, Build U n V ∧ T ⊆ V := by
  obtain ⟨V, q, hv⟩ := transport (RingHom.id _) p (U := U) (fun _ hx => h hx)
  exact ⟨V, q, fun _ hx => hv _ hx⟩

theorem mm {F : Type*} [Field F] [Algebra F R]
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {S : Set R} (cs : ∀ c : F, algebraMap F R c ∈ S)
    (X : A → C → R) (Y : C → B → R)
    (hx : ∀ i j, X i j ∈ S) (hy : ∀ i j, Y i j ∈ S)
    (hp : Integral.Computes F (Fintype.card A) (Fintype.card B) (Fintype.card C) n) :
    ∃ T, Build S n T ∧ ∀ i j, (∑ k, X i k * Y k j) ∈ T := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  let c := Fintype.equivFin C
  let z : Var (Fintype.card A) (Fintype.card B) (Fintype.card C) → R :=
    Sum.elim (fun p => X (a.symm p.1) (c.symm p.2))
      (fun p => Y (c.symm p.1) (b.symm p.2))
  obtain ⟨T, p, ht⟩ := hp
  obtain ⟨V, q, hv⟩ := transport (aeval z : _ →ₐ[F] R).toRingHom p (U := S) (by
    rintro _ (⟨v,rfl⟩|⟨v,rfl⟩)
    · exact ((aeval z).commutes v).symm ▸ cs v
    · change aeval z (MvPolynomial.X v) ∈ S
      rw [aeval_X]
      cases v with
      | inl q => exact hx _ _
      | inr q => exact hy _ _)
  refine ⟨V, q, fun i j => ?_⟩
  have h := hv _ (ht (a i,b j))
  change aeval z (Integral.output F (k := Fintype.card C) (a i,b j)) ∈ V at h
  rw [Integral.output, map_sum, ← Equiv.sum_comp c] at h
  simpa [Integral.input, map_mul, z] using h

end Carve
end

/-! Edge-labelled loopless multigraphs. Each edge symbol is a distinct
unit-weight label; this permits parallel edges but not loops. -/
noncomputable section
namespace Carve
open Finset

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  sep : ∀ e, src e ≠ dst e

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

def Simple : Prop := ∀ i j, (G.src i = G.src j ∧ G.dst i = G.dst j) ∨
    (G.src i = G.dst j ∧ G.dst i = G.src j) → i = j

def inner (s : Finset V) : Finset E :=
  univ.filter fun i => G.src i ∈ s ∧ G.dst i ∈ s

def rim (s : Finset V) : Finset E :=
  univ.filter fun i => (G.src i ∈ s ∧ G.dst i ∉ s) ∨ (G.src i ∉ s ∧ G.dst i ∈ s)

def hit (s : Finset V) : Finset E :=
  univ.filter fun i => G.src i ∈ s ∨ G.dst i ∈ s

omit [DecidableEq E] in
@[simp] lemma mem_inner (s : Finset V) (i : E) : i ∈ G.inner s ↔ G.src i ∈ s ∧ G.dst i ∈ s := by
  simp [inner]

omit [DecidableEq E] in
@[simp] lemma mem_rim (s : Finset V) (i : E) : i ∈ G.rim s ↔
    (G.src i ∈ s ∧ G.dst i ∉ s) ∨ (G.src i ∉ s ∧ G.dst i ∈ s) := by
  simp [rim]

omit [DecidableEq E] in
@[simp] lemma mem_hit (s : Finset V) (i : E) : i ∈ G.hit s ↔ G.src i ∈ s ∨ G.dst i ∈ s := by
  simp [hit]

@[simp] lemma inner_empty : G.inner ∅ = ∅ := by ext; simp

@[simp] lemma inner_singleton (v : V) : G.inner {v} = ∅ := by
  ext i
  have := G.sep i
  simp
  grind

@[simp] lemma inner_all [Fintype V] : G.inner univ = univ := by ext; simp
@[simp] lemma rim_all [Fintype V] : G.rim univ = ∅ := by ext; simp

variable {s t : Finset V}

lemma disj_inner_hit (h : Disjoint s t) : Disjoint (G.inner s) (G.hit t) := by
  simp only [Finset.disjoint_left, mem_inner, mem_hit] at *
  grind

lemma disj_inner_rim : Disjoint (G.inner s) (G.rim s) := by
  simp only [Finset.disjoint_left, mem_inner, mem_rim]
  grind

lemma inner_subset_hit (s) : G.inner s ⊆ G.hit s := by
  intro e he
  exact (G.mem_hit s e).mpr (.inl ((G.mem_inner s e).mp he).1)

lemma inner_merge (h : Disjoint s t) :
    G.inner (s ∪ t) = (G.rim s ∩ G.rim t) ∪ (G.inner s ∪ G.inner t) := by
  ext i
  simp only [Finset.disjoint_left, mem_inner, mem_rim, mem_union, mem_inter] at *
  grind

lemma rim_merge (h : Disjoint s t) :
    G.rim (s ∪ t) = (G.rim s \ G.rim t) ∪ (G.rim t \ G.rim s) := by
  ext i
  simp only [Finset.disjoint_left, mem_rim, mem_union, mem_sdiff] at *
  grind

/- A rooted binary carving; the empty graph also has width zero. -/
inductive Carved (L : ℕ) : Finset V → Prop where
  | empty : Carved L ∅
  | leaf (v : V) (h : (G.rim {v}).card ≤ L) : Carved L {v}
  | join {s t : Finset V} (hd : Disjoint s t) (hs : Carved L s) (ht : Carved L t)
      (h : (G.rim (s ∪ t)).card ≤ L) : Carved L (s ∪ t)

omit [DecidableEq E] in
theorem width {L : ℕ} (p : G.Carved L s) : (G.rim s).card ≤ L := by
  cases p with
  | empty => simp [rim]
  | leaf _ h | join _ _ _ h => exact h

theorem splitter {L : ℕ} (hd : Disjoint s t) (hs : G.Carved L s) (ht : G.Carved L t)
    (h : (G.rim (s ∪ t)).card ≤ L) :
    let a := (G.rim s \ G.rim t).card
    let b := (G.rim t \ G.rim s).card
    let c := (G.rim s ∩ G.rim t).card
    a + c ≤ L ∧ b + c ≤ L ∧ a + b ≤ L := by
  dsimp only
  have h₁ := G.width hs
  have h₂ := G.width ht
  have e₁ := Finset.card_sdiff_add_card_inter (G.rim s) (G.rim t)
  have e₂ := Finset.card_sdiff_add_card_inter (G.rim t) (G.rim s)
  rw [inter_comm] at e₂
  have pd : Disjoint (G.rim s \ G.rim t) (G.rim t \ G.rim s) := by
    simp only [Finset.disjoint_left, mem_sdiff]
    grind
  rw [G.rim_merge hd, Finset.card_union_of_disjoint pd] at h
  omega

end Graph
end Carve
end

/-! Partial sums over disjoint sets of labels. -/
noncomputable section
namespace Carve
open Finset
variable {E : Type} [DecidableEq E] {R : Type*} [CommRing R] {n : ℕ}

abbrev Word (n : ℕ) (s : Finset E) := ↥s → Fin n

def read (s : Finset E) (x : E → Fin n) : Word n s := fun i => x i

def write (s : Finset E) (x : E → Fin n) (y : Word n s) : E → Fin n :=
  fun e => if h : e ∈ s then y ⟨e,h⟩ else x e

lemma write_in {s : Finset E} {i : E} (h : i ∈ s) (x : E → Fin n) (y : Word n s) :
    write s x y i = y ⟨i,h⟩ := dif_pos h

lemma write_out {s : Finset E} {i : E} (h : i ∉ s) (x : E → Fin n) (y : Word n s) :
    write s x y i = x i := dif_neg h

@[simp] lemma write_read (s : Finset E) (x : E → Fin n) :
    write s x (read s x) = x := by ext; simp [write, read]

def addOver (s : Finset E) (f : (E → Fin n) → R) (x : E → Fin n) :=
  ∑ w : Word n s, f (write s x w)

lemma addOver_empty (f : (E → Fin n) → R) (x : E → Fin n) :
    addOver ∅ f x = f x := by
  have he (w : Word n (∅ : Finset E)) : write ∅ x w = x := by ext; simp [write]
  simp [addOver, he]

def splitWord (n : ℕ) (s t : Finset E) (d : Disjoint s t) :
    Word n (s ∪ t) ≃ Word n s × Word n t where
  toFun w := (fun e => w ⟨e, mem_union_left _ e.2⟩, fun e => w ⟨e, mem_union_right _ e.2⟩)
  invFun p e := if h : (e : E) ∈ s then p.1 ⟨e,h⟩
    else p.2 ⟨e,(mem_union.mp e.2).resolve_left h⟩
  left_inv w := by
    ext e
    dsimp
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext e
      dsimp
      rw [dif_pos e.2]
    · funext e
      dsimp
      rw [dif_neg (Finset.disjoint_left.mp d.symm e.2)]

theorem addOver_disj {s t : Finset E} (d : Disjoint s t) (f : (E → Fin n) → R)
    (x : E → Fin n) : addOver (s ∪ t) f x = addOver s (addOver t f) x := by
  unfold addOver
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (splitWord n s t d)
  intro y
  congr 1
  funext e
  by_cases ht : e ∈ t
  · rw [write_in ht, write_in (mem_union_right s ht)]; rfl
  rw [write_out ht]
  by_cases hs : e ∈ s
  · rw [write_in hs, write_in (mem_union_left t hs)]; rfl
  rw [write_out hs, write_out (by simpa using And.intro hs ht : e ∉ s ∪ t)]

def On (s : Finset E) (f : (E → Fin n) → R) : Prop :=
  ∀ x y : E → Fin n, (∀ i ∈ s, x i = y i) → f x = f y

omit [CommRing R] in
theorem On.skip {s t : Finset E} {f : (E → Fin n) → R}
    (hf : On s f) (d : Disjoint s t) (x : E → Fin n) (w : Word n t) :
    f (write t x w) = f x :=
  hf _ _ fun _ hi => write_out (Finset.disjoint_left.mp d hi) _ _

theorem addOver_mul {s t a b : Finset E} (dst : Disjoint s t)
    (d₁ : Disjoint a t) (d₂ : Disjoint b s) {f g : (E → Fin n) → R}
    (hf : On a f) (hg : On b g) (x : E → Fin n) :
    addOver (s ∪ t) (fun q => f q * g q) x = addOver s f x * addOver t g x := by
  rw [addOver_disj dst]
  unfold addOver
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  dsimp only
  rw [hf.skip d₁]
  congr 1
  apply hg
  intro i hi
  by_cases h : i ∈ t
  · rw [write_in h, write_in h]
  rw [write_out h, write_out h, write_out (Finset.disjoint_left.mp d₂ hi)]

end Carve
end

noncomputable section
namespace Carve
open Carve.Model
theorem side_nat (n m : ℕ) : Integral.side n m = n^m := by
  simp only [Integral.side, Rectangle.side, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

end Carve
end

noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)
    {R : Type*} [CommRing R] {n : ℕ}

abbrev Inputs (n : ℕ) := Σ v : V, Word n (G.rim {v})

variable (X : G.Inputs n → R)

def raw (s : Finset V) (q : E → Fin n) : R :=
  ∏ v ∈ s, X ⟨v, read (G.rim {v}) q⟩

-- Keep the universe order R, F of the independently compiled Challenge.
variable (F : Type*) [Field F] in
def start (n : ℕ) : Set (MvPolynomial (G.Inputs n) F) :=
  Set.range (algebraMap F _) ∪ Set.range MvPolynomial.X

def table (s : Finset V) := addOver (G.inner s) (G.raw X s)

lemma raw_on (s : Finset V) : On (G.hit s) (G.raw X s) := by
  intro x y h
  apply prod_congr rfl
  intro v hv
  have hr : read (G.rim {v}) x = read (G.rim {v}) y := by
    funext e
    apply h
    have := e.2
    simp only [mem_rim, mem_hit, mem_singleton] at this ⊢
    grind
  rw [hr]

lemma table_on (s : Finset V) : On (G.rim s) (G.table X s) := by
  intro x y h
  apply sum_congr rfl
  intro u _
  apply G.raw_on X s
  intro i hi
  by_cases k : i ∈ G.inner s
  · rw [write_in k, write_in k]
  rw [write_out k, write_out k]
  apply h
  simp only [mem_hit, mem_inner, mem_rim] at *
  grind

lemma table_merge {s t : Finset V} (h : Disjoint s t) (q : E → Fin n) :
    G.table X (s ∪ t) q =
    ∑ w : Word n (G.rim s ∩ G.rim t),
      G.table X s (write (G.rim s ∩ G.rim t) q w) *
      G.table X t (write (G.rim s ∩ G.rim t) q w) := by
  have d : Disjoint (G.rim s ∩ G.rim t) (G.inner s ∪ G.inner t) :=
    disjoint_union_right.mpr ⟨G.disj_inner_rim.symm.mono_left inter_subset_left,
      G.disj_inner_rim.symm.mono_left inter_subset_right⟩
  have e : G.raw X (s ∪ t) = fun y => G.raw X s y * G.raw X t y := by
    funext y
    exact prod_union h
  rw [table, e, G.inner_merge h, addOver_disj d]
  refine sum_congr rfl fun w _ => ?_
  exact addOver_mul ((G.disj_inner_hit h).mono_right (G.inner_subset_hit t))
    (G.disj_inner_hit h.symm).symm (G.disj_inner_hit h).symm
    (G.raw_on X s) (G.raw_on X t) _

def block (s t : Finset V) (x : E → Fin n) (p : Word n (G.rim s \ G.rim t))
    (w : Word n (G.rim s ∩ G.rim t)) : R :=
  G.table X s (write _ (write _ x p) w)

lemma block_read (s t : Finset V) (x y : E → Fin n) (w : Word n (G.rim s ∩ G.rim t)) :
    G.block X s t x (read _ y) w = G.table X s (write _ y w) := by
  apply G.table_on X s
  intro i hi
  by_cases h : i ∈ G.rim s ∩ G.rim t
  · rw [write_in h, write_in h]
  have h' : i ∈ G.rim s \ G.rim t := by
    simp only [mem_sdiff, mem_inter] at *
    grind
  rw [write_out h, write_out h, write_in h']
  rfl

end Carve.Graph
end

/-! A uniform formal-polynomial circuit upper bound from a width-three carving. -/
noncomputable section
namespace Carve.Graph
open Finset Carve.Model Integral

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)
    {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R] {n : ℕ}

theorem sized (n : ℕ) (s : Finset E) :
    Fintype.card (Word n s) = Integral.side n s.card := by
  rw [side_nat]
  simp [Word]

theorem merge_cost (X : G.Inputs n → R) (x : E → Fin n) {s t : Finset V}
    (h : Disjoint s t) {S : Set R} (cs : ∀ c : F, algebraMap F R c ∈ S)
    (hs : ∀ p, G.table X s p ∈ S) (ht : ∀ p, G.table X t p ∈ S) {m : ℕ}
    (p : Computes F (side n (G.rim s \ G.rim t).card)
      (side n (G.rim t \ G.rim s).card) (side n (G.rim s ∩ G.rim t).card) m) :
    ∃ T, Build S m T ∧ ∀ q, G.table X (s ∪ t) q ∈ T := by
  rw [← sized, ← sized, ← sized] at p
  let B := G.rim s ∩ G.rim t
  let left := G.block X s t x
  let right := fun (w : Word n B) (r : Word n (G.rim t \ G.rim s)) =>
    G.table X t (write B (write _ x r) w)
  obtain ⟨T,u,hu⟩ := mm cs left right
    (fun _ _ => hs _) (fun _ _ => ht _) p
  refine ⟨T,u,fun q => ?_⟩
  rw [G.table_merge X h q]
  have eq : ∀ w, right w (read _ q) = G.table X t (write B q w) := by
    intro w
    apply G.table_on X t
    intro i hi
    by_cases hi' : i ∈ B
    · rw [write_in hi', write_in hi']
    have hi'' : i ∈ G.rim t \ G.rim s := by
      simp only [B, mem_sdiff, mem_inter] at *
      grind
    rw [write_out hi', write_out hi', write_in hi'']
    rfl
  have huq := hu (read _ q) (read _ q)
  simp only [left, eq, G.block_read X s t x q] at huq
  exact huq

variable (F) in
def Fast (s : Finset V) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m T, Build (G.start F n) m T ∧
      (∀ q, G.table (n := n) MvPolynomial.X s q ∈ T) ∧ (m : ℝ) ≤ C * (n : ℝ) ^ (r + ε)

variable [Fintype V]

def contraction (F : Type*) [Field F] (n : ℕ) : MvPolynomial (G.Inputs n) F :=
  ∑ q : E → Fin n, G.raw MvPolynomial.X univ q

def Admits (F : Type*) [Field F] (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m T, Build (G.start F n) m T ∧ G.contraction F n ∈ T ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (r + ε)

def tau (F : Type*) [Field F] : ℝ := sInf {r : ℝ | 0 ≤ r ∧ G.Admits F r}

theorem contraction_table (q : E → Fin n) :
    G.contraction F n = G.table MvPolynomial.X univ q := by
  rw [table, inner_all, addOver, contraction]
  let e : (E → Fin n) ≃ Word n (univ : Finset E) :=
    { toFun := read univ
      invFun := fun w i => w ⟨i,mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro p
  have eq : write univ q (e p) = p := by
    funext i
    rw [write_in (mem_univ i)]
    rfl
  rw [eq]

end Carve.Graph
end

/-! Reverse accumulation without any division, including in positive characteristic. -/

noncomputable section
namespace Carve.AD
open Carve.Model.Integral MvPolynomial Finsupp

variable {I F : Type*} [Field F]
local notation "P" => MvPolynomial I F

def form (i : I) : (P →₀ P) →ₗ[P] P :=
  Finsupp.linearCombination P (fun z => pderiv i z)

@[simp] theorem form_one (i : I) (x y : P) :
    form i (single x y) = y * pderiv i x := by
  exact linearCombination_single _ _ _

def inside (d : P →₀ P) (S : Set P) : Prop := ∀ p, d p ≠ 0 → p ∈ S

def visible (d : P →₀ P) (S : Set P) : Prop := ∀ p, d p ∈ S

lemma push {x y z l r : P} {T U : Set P} (d : P →₀ P)
    (hs : inside d (insert z T)) (hv : visible d U)
    (hx : x ∈ T) (hy : y ∈ T)
    (h0 : 0 ∈ U) (hl : l ∈ U) (hr : r ∈ U)
    (h : ∀ i : I, pderiv i z = l * pderiv i x + r * pderiv i y) :
    ∃ e V, Build U 4 V ∧ inside e T ∧ visible e V ∧ ∀ i, form i e = form i d := by
  classical
  let dx := d z * l
  let dy := d z * r
  let d0 := erase z d
  let d1 := d0 + single x dx
  let d2 := d1 + single y dy
  let U1 := insert dx U
  let U2 := insert dy U1
  let U3 := insert (d0 x + dx) U2
  let U4 := insert (d1 y + dy) U3
  have b1 : Build U 1 U1 := Build.nil.mul (hv z) hl
  have b2 : Build U 2 U2 := b1.mul (Or.inr (hv z)) (Or.inr hr)
  have v0 : visible d0 U := by
    intro p
    dsimp only [d0]
    rw [erase_apply]
    split <;> [exact h0; exact hv p]
  have b3 : Build U 3 U3 := b2.add (retain b2 (v0 x)) (Or.inr (Or.inl rfl))
  have v1 : visible d1 U3 := by
    intro p
    by_cases hx' : x = p
    · subst p
      rw [show d1 = d0 + single x dx from rfl, Finsupp.add_apply, single_eq_same]
      exact Or.inl rfl
    · rw [show d1 = d0 + single x dx from rfl, Finsupp.add_apply, single_apply, if_neg hx', add_zero]
      exact retain b3 (v0 p)
  have b4 : Build U 4 U4 := b3.add (v1 y) (Or.inr (Or.inl rfl))
  refine ⟨d2,U4,b4,?_,?_,?_⟩
  · intro p hp
    by_cases hx' : x = p
    · subst p; exact hx
    by_cases hy' : y = p
    · subst p; exact hy
    simp only [d2, d1, d0, Finsupp.add_apply, single_apply, if_neg hx', if_neg hy', add_zero,
      erase_apply] at hp
    split at hp
    · contradiction
    · rename_i hz
      exact (hs _ hp).resolve_left hz
  · intro p
    by_cases hy' : y = p
    · subst p
      rw [show d2 = d1 + single y dy from rfl, Finsupp.add_apply, single_eq_same]
      exact Or.inl rfl
    · rw [show d2 = d1 + single y dy from rfl, Finsupp.add_apply, single_apply, if_neg hy', add_zero]
      exact Or.inr (v1 p)
  · intro i
    have hz := congrArg (form i) (single_add_erase z d)
    rw [map_add,form_one,h] at hz
    dsimp only [d2,d1,d0,dx,dy]
    rw [map_add,map_add,form_one,form_one,← hz]
    ring

theorem sweep {S T : Set P} {m : ℕ} (b : Build S m T)
    (h0 : (0:P) ∈ S) (h1 : (1:P) ∈ S) (hn : (-1:P) ∈ S) :
    ∀ (d : P →₀ P) (U : Set P), T ⊆ U → inside d T → visible d U →
      ∃ e V, Build U (4 * m) V ∧ inside e S ∧ visible e V ∧ ∀ i, form i e = form i d := by
  induction b with
  | nil =>
    intro d U _ hs hv
    exact ⟨d,U,by rw [Nat.mul_zero]; exact .nil,hs,hv,fun _ => rfl⟩
  | @add m T x y b hx hy ih =>
    intro d U sub hs hv
    have lift : T ⊆ U := (Set.subset_insert ..).trans sub
    have init := (retain b).trans lift
    obtain ⟨e,V,p,he,ve,fe⟩ := push d hs hv hx hy (init h0) (init h1) (init h1)
      (fun i => by simp)
    obtain ⟨f,W,q,hf,vf,ff⟩ := ih e V (lift.trans (retain p)) he ve
    refine ⟨f,W,?_,hf,vf,fun i => (ff i).trans (fe i)⟩
    rw [Nat.mul_succ, Nat.add_comm]; exact concatenate p q
  | @sub m T x y b hx hy ih =>
    intro d U sub hs hv
    have lift : T ⊆ U := (Set.subset_insert ..).trans sub
    have init := (retain b).trans lift
    obtain ⟨e,V,p,he,ve,fe⟩ := push d hs hv hx hy (init h0) (init h1) (init hn)
      (fun i => by simp [sub_eq_add_neg])
    obtain ⟨f,W,q,hf,vf,ff⟩ := ih e V (lift.trans (retain p)) he ve
    refine ⟨f,W,?_,hf,vf,fun i => (ff i).trans (fe i)⟩
    rw [Nat.mul_succ, Nat.add_comm]; exact concatenate p q
  | @mul m T x y b hx hy ih =>
    intro d U sub hs hv
    have lift : T ⊆ U := (Set.subset_insert ..).trans sub
    have init := (retain b).trans lift
    obtain ⟨e,V,p,he,ve,fe⟩ := push d hs hv hx hy (init h0) (lift hy) (lift hx)
      (fun i => by rw [pderiv_mul, mul_comm (pderiv i x)])
    obtain ⟨f,W,q,hf,vf,ff⟩ := ih e V (lift.trans (retain p)) he ve
    refine ⟨f,W,?_,hf,vf,fun i => (ff i).trans (fe i)⟩
    rw [Nat.mul_succ, Nat.add_comm]; exact concatenate p q

def beginSet (I F : Type*) [Field F] : Set (MvPolynomial I F) :=
  Set.range (algebraMap F _) ∪ Set.range MvPolynomial.X

theorem initial_eval (i : I) {d : P →₀ P} (hd : inside d (beginSet I F)) :
    form i d = d (X i) := by
  rw [form, linearCombination_apply, Finsupp.sum, Finset.sum_eq_single (X i)]
  · simp
  · intro p hp hn
    rcases hd p (mem_support_iff.mp hp) with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · simp [algebraMap_eq]
    · have h : j ≠ i := fun e => hn (by rw [e])
      simp [pderiv_X_of_ne h]
  · intro h
    simp [notMem_support_iff.mp h]

theorem gradient {T : Set P} {m : ℕ} {z : P} (b : Build (beginSet I F) m T) (hz : z ∈ T) :
    ∃ V, Build (beginSet I F) (5*m) V ∧ ∀ i, pderiv i z ∈ V := by
  classical
  have h0 : (0 : P) ∈ beginSet I F := Or.inl ⟨0,map_zero _⟩
  have h1 : (1 : P) ∈ beginSet I F := Or.inl ⟨1,map_one _⟩
  have hn : (-1 : P) ∈ beginSet I F := Or.inl ⟨-1,by rw [map_neg,map_one]⟩
  have hi : inside (single z 1) T := by
    intro p h
    by_cases hp : z = p
    · rwa [← hp]
    simp [hp] at h
  have hv : visible (single z 1) T := by
    intro p
    rw [single_apply]
    split <;> [exact retain b h1; exact retain b h0]
  obtain ⟨d,V,p,hd,vd,fd⟩ := sweep b h0 h1 hn (single z 1) T Set.Subset.rfl hi hv
  refine ⟨V,by rw [show 5*m = m+4*m by omega]; exact concatenate b p,fun i => ?_⟩
  have hf := fd i
  rw [initial_eval i hd,form_one,one_mul] at hf
  rw [← hf]
  exact vd _
end Carve.AD
end

/-! Projecting a graph to a trace gives a lower bound against arbitrary
division-free circuits, not merely contraction trees. -/
noncomputable section
namespace Carve
open MvPolynomial Carve.Model.Integral AD

abbrev TestVar (a b c : ℕ) := Pos a b ⊕ Var a b c
def factor (F : Type*) [Field F] {a b c : ℕ} (p : Pos a b) :
    MvPolynomial (TestVar a b c) F :=
  ∑ k : Fin c, X (Sum.inr (Sum.inl (p.1,k))) * X (Sum.inr (Sum.inr (k,p.2)))
def trilinear (F : Type*) [Field F] (a b c : ℕ) :
    MvPolynomial (TestVar a b c) F :=
  ∑ p : Pos a b, X (Sum.inl p) * factor F (c := c) p

variable {F : Type*} [Field F] {a b c m : ℕ}

lemma trace_gradient (p : Pos a b) :
    pderiv (Sum.inl p) (trilinear F a b c) = factor F (c := c) p := by
  classical
  have df (q : Pos a b) : pderiv (Sum.inl p) (factor F (c := c) q) = 0 := by
    simp [factor, map_sum]
  rw [trilinear, map_sum, Finset.sum_eq_single p]
  · rw [pderiv_mul, pderiv_X_self, df, one_mul, mul_zero, add_zero]
  · intro q _ hq
    rw [pderiv_mul, df, pderiv_X_of_ne (by simpa using hq), zero_mul, mul_zero, add_zero]
  · simp

lemma trace_computes {T : Set (MvPolynomial (TestVar a b c) F)}
    (p : Build (beginSet _ F) m T) (h : trilinear F a b c ∈ T) : Computes F a b c (5*m) := by
  obtain ⟨V, pv, hv⟩ := gradient p h
  let z : TestVar a b c → Poly F a b c := Sum.elim (fun _ => 0) (input F)
  obtain ⟨S, ps, hs⟩ := transport (aeval z : _ →ₐ[F] _).toRingHom pv
    (U := initial F a b c) (by
      rintro _ (⟨v,rfl⟩|⟨v,rfl⟩)
      · exact Or.inl ⟨v, ((aeval z).commutes v).symm⟩
      · change aeval z (X v) ∈ initial F a b c
        rw [aeval_X]
        cases v with
        | inl q => exact Or.inl ⟨0,map_zero _⟩
        | inr q => exact Or.inr ⟨q,rfl⟩)
  refine ⟨S, ps, fun q => ?_⟩
  have H := hv (Sum.inl q)
  rw [trace_gradient] at H
  have HH := hs _ H
  change aeval z (factor F (c := c) q) ∈ S at HH
  simpa [factor, z, output] using HH

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] (G : Graph V E)

def Projects (F : Type*) [Field F] (n a b c : ℕ) : Prop :=
  ∃ f : G.Inputs n → MvPolynomial (TestVar a b c) F,
    (∀ i, f i ∈ beginSet _ F) ∧ aeval f (G.contraction F n) = trilinear F a b c

lemma computes_of_projects {n : ℕ} {T : Set (MvPolynomial (G.Inputs n) F)}
    (p : Build (G.start F n) m T) (h : G.contraction F n ∈ T) (pr : G.Projects F n a b c) :
    Computes F a b c (5*m) := by
  obtain ⟨f,inits,eq⟩ := pr
  obtain ⟨S, ps, hs⟩ := transport (aeval f : _ →ₐ[F] _).toRingHom p
    (U := beginSet _ F) (by
      rintro _ (⟨v,rfl⟩|⟨v,rfl⟩)
      · exact Or.inl ⟨v, ((aeval f).commutes v).symm⟩
      · change aeval f (X v) ∈ beginSet _ F
        rw [aeval_X]
        exact inits v)
  apply trace_computes ps
  rw [← eq]
  exact hs _ h

lemma admissible_of_projects {a b c d : ℕ} (hd : 0 < d)
    (pr : ∀ n : ℕ, 0 < n → G.Projects F (n ^ d) (n ^ a) (n ^ b) (n ^ c))
    {r : ℝ} (h : G.Admits F r) : Admissible F a b c (d * r) := by
  intro ε hε
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨C,hC,b⟩ := h (ε / d) (div_pos hε hd')
  refine ⟨5 * C,by positivity,fun n hn => ?_⟩
  rw [side_nat,side_nat,side_nat]
  obtain ⟨m,T,p,hp,hm⟩ := b (n ^ d) (by positivity)
  refine ⟨5*m, G.computes_of_projects p hp (pr n hn), ?_⟩
  push_cast at hm ⊢
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)), mul_add, mul_div_cancel₀ ε (ne_of_gt hd')] at hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Graph
end Carve
end

noncomputable section
namespace Carve
open Carve.Model.Integral Finset
variable {R A B : Type*} [CommRing R] [DecidableEq A] [DecidableEq B] {U : Set R}

theorem straight_prod (u : 1 ∈ U) (s : Finset A) {f : A → R} (h : ∀ i, f i ∈ U) :
    ∃ T, Build U s.card T ∧ ∏ i ∈ s, f i ∈ T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,by simpa using (Build.nil (S := U)), by simpa using u⟩
  | @insert i s hi ih =>
    obtain ⟨T,b,hb⟩ := ih
    rw [card_insert_of_notMem hi,prod_insert hi]
    exact ⟨_,b.mul (retain b (h i)) hb,Or.inl rfl⟩

theorem straight_sum (z : 0 ∈ U) (u : 1 ∈ U) (s : Finset A) (t : Finset B)
    {f : A → B → R} (h : ∀ i j, f i j ∈ U) :
    ∃ T, Build U (s.card * (t.card+1)) T ∧ ∑ i ∈ s, ∏ j ∈ t, f i j ∈ T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,by simpa using (Build.nil (S := U)), by simpa using z⟩
  | @insert i s hi ih =>
    obtain ⟨T,b,hb⟩ := ih
    obtain ⟨W,c,hc⟩ := straight_prod (retain b u) t (fun j => retain b (h i j))
    rw [card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc, sum_insert hi]
    exact ⟨_,(concatenate b c).add hc (retain c hb),Or.inl rfl⟩

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] (G : Graph V E)
    (F : Type*) [Field F]

theorem naive : G.Admits F (Fintype.card E) := by
  intro ε hε
  refine ⟨(Fintype.card V : ℝ)+1,by positivity,fun n hn => ?_⟩
  have h0 : (0 : MvPolynomial (G.Inputs n) F) ∈ G.start F n := Or.inl ⟨0,map_zero _⟩
  have h1 : (1 : MvPolynomial (G.Inputs n) F) ∈ G.start F n := Or.inl ⟨1,map_one _⟩
  let f : (E → Fin n) → V → MvPolynomial (G.Inputs n) F :=
      fun q v => MvPolynomial.X ⟨v, read (G.rim {v}) q⟩
  obtain ⟨T,b,p⟩ := straight_sum h0 h1 univ univ (f := f) (fun i j => Or.inr ⟨_,rfl⟩)
  refine ⟨_,T,b,p,?_⟩
  rw [card_univ,card_univ,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rw [mul_comm, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n:ℝ) by exact_mod_cast hn) (by linarith)) (by positivity)

theorem admissibles_nonempty : {r : ℝ | 0 ≤ r ∧ G.Admits F r}.Nonempty :=
  ⟨_, Nat.cast_nonneg _, G.naive F⟩

end Graph
end Carve
end

noncomputable section
namespace Carve
open MvPolynomial Carve.Model.Integral AD Finset

variable {I F : Type*} [Field F]

def uses (p : MvPolynomial I F) (s : Finset I) :=
  ∀ f g : I → F, (∀ i ∈ s, f i = g i) → aeval f p = aeval g p

lemma uses_mono {p : MvPolynomial I F} {s t : Finset I} (h : uses p s) (hs : s ⊆ t) :
    uses p t := fun f g e => h f g (fun i hi => e i (hs hi))

def bounded (T : Set (MvPolynomial I F)) (m : ℕ) :=
  ∃ s : Finset I, s.card ≤ 2*m ∧ ∀ x ∈ T, x ∈ beginSet I F ∨ uses x s

lemma one_more {x : MvPolynomial I F} {s : Finset I}
    (h : x ∈ beginSet I F ∨ uses x s) :
    ∃ t : Finset I, s ⊆ t ∧ t.card ≤ s.card + 1 ∧ uses x t := by
  classical
  rcases h with (⟨c,rfl⟩ | ⟨i,rfl⟩) | h
  · exact ⟨s,Subset.rfl,by omega,by intro f g _; rw [AlgHom.commutes,AlgHom.commutes]⟩
  · refine ⟨insert i s,subset_insert ..,card_insert_le ..,?_⟩
    intro f g he
    rw [aeval_X,aeval_X]
    exact he _ (mem_insert_self ..)
  · exact ⟨s,Subset.rfl,by omega,h⟩

theorem two_more {T : Set (MvPolynomial I F)} {m : ℕ} (h : bounded T m)
    {x y z : MvPolynomial I F} (hx : x ∈ T) (hy : y ∈ T)
    (hz : ∀ t, uses x t → uses y t → uses z t) :
    bounded (insert z T) (m+1) := by
  obtain ⟨s,hc,hs⟩ := h
  obtain ⟨t,ht,ct,hxt⟩ := one_more (hs x hx)
  obtain ⟨u,hu,cu,hyu⟩ := one_more (s:=t)
    ((hs y hy).imp_right (fun e => uses_mono e ht))
  refine ⟨u,by omega,fun p hp => ?_⟩
  rcases hp with rfl|hp
  · exact Or.inr (hz _ (uses_mono hxt hu) hyu)
  · exact (hs p hp).imp_right (fun e => uses_mono e (ht.trans hu))

theorem fanin {T : Set (MvPolynomial I F)} {m : ℕ} (b : Build (beginSet I F) m T) :
    bounded T m := by
  induction b with
  | nil => exact ⟨∅,by simp,fun x h => Or.inl h⟩
  | add _ a b ih =>
    apply two_more ih a b
    intro t x y f g e
    rw [map_add,map_add,x f g e,y f g e]
  | sub _ a b ih =>
    apply two_more ih a b
    intro t x y f g e
    rw [map_sub,map_sub,x f g e,y f g e]
  | mul _ a b ih =>
    apply two_more ih a b
    intro t x y f g e
    rw [map_mul,map_mul,x f g e,y f g e]

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] (G : Graph V E)

def spike (F : Type*) [Field F] {n : ℕ} (q : E → Fin n) (v : G.Inputs n) : F :=
  if v.2 = read (G.rim {v.1}) q then 1 else 0

theorem eval_spike (F : Type*) [Field F] {n : ℕ} (q : E → Fin n) :
    aeval (G.spike F q) (G.contraction F n) = 1 := by
  classical
  rw [contraction, map_sum, sum_eq_single q]
  · unfold raw
    simp [map_prod,spike]
  · intro r _ hr
    obtain ⟨e,hneq⟩ : ∃ e, r e ≠ q e := Function.ne_iff.mp hr
    rw [raw, map_prod]
    apply prod_eq_zero (mem_univ (G.src e))
    rw [aeval_X,spike]
    apply if_neg
    intro eq
    have eh : e ∈ G.rim {G.src e} := by simp [Ne.symm (G.sep e)]
    exact hneq (congrFun eq ⟨e,eh⟩)
  · simp

theorem essential {n : ℕ} (hn : 0 < n) {s : Finset (G.Inputs n)}
    (h : uses (G.contraction F n) s) (v : V) (w : Word n (G.rim {v})) : (⟨v,w⟩ : G.Inputs n) ∈ s := by
  classical
  by_contra hs
  let q : E → Fin n := write (G.rim {v}) (fun _ => ⟨0,hn⟩) w
  let f := G.spike F q
  let g := fun j : G.Inputs n => if j = ⟨v,w⟩ then (0:F) else f j
  have he : ∀ i ∈ s, f i = g i := by
    intro i hi
    dsimp [g]
    rw [if_neg (show i ≠ ⟨v,w⟩ by intro e; exact hs (e ▸ hi))]
  have hg : ∀ y : Word n (G.rim {v}), g ⟨v,y⟩ = 0 := by
    intro y
    have hw : read (G.rim {v}) q = w := by
      funext i; exact write_in i.2 (fun _ => (⟨0,hn⟩ : Fin n)) w
    by_cases e : y = w
    · subst y; simp [g]
    · simp [g,f,spike,hw,e]
  have hz : aeval g (G.contraction F n) = 0 := by
    rw [contraction,map_sum]
    apply sum_eq_zero
    intro p _
    rw [raw,map_prod]
    apply prod_eq_zero (mem_univ v)
    rw [aeval_X,hg]
  exact one_ne_zero ((G.eval_spike F q).symm.trans ((h f g he).trans hz))

theorem gate_count {n m : ℕ} (hn : 0 < n)
    {T : Set (MvPolynomial (G.Inputs n) F)}
    (b : Build (G.start F n) m T) (hp : G.contraction F n ∈ T) (v : V) :
    n ^ (G.rim {v}).card ≤ 2*m+1 := by
  classical
  obtain ⟨s,hc,hs⟩ := fanin (I:=G.Inputs n) b
  obtain ⟨t,_,ct,ht⟩ := one_more (hs _ hp)
  let e : Word n (G.rim {v}) ↪ ↥t :=
    ⟨fun w => ⟨⟨v,w⟩,G.essential hn ht v w⟩,by intro a b h; simpa using congrArg Subtype.val h⟩
  have bound := Fintype.card_le_of_embedding e
  rw [sized,side_nat,Fintype.card_coe] at bound
  omega

end Graph
end Carve
end

noncomputable section
namespace Carve.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] (G : Graph V E)
    (F : Type*) [Field F]
open Finset

theorem degree_le_tau (v : V) : ((G.rim {v}).card : ℝ) ≤ G.tau F := by
  refine le_csInf (G.admissibles_nonempty F) ?_
  rintro r ⟨hr,ha⟩
  let d : ℝ := (G.rim {v}).card
  change d ≤ _
  by_contra! h
  let ε := (d-r)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C,hC,hc⟩ := ha ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*C+1) ^ ε⁻¹)
  have hpos : (0:ℝ) < n := lt_trans (by positivity) hn
  have hnat : 0 < n := by exact_mod_cast hpos
  have hlt := Real.rpow_lt_rpow (by positivity) hn he
  rw [Real.rpow_inv_rpow (by positivity) he.ne'] at hlt
  obtain ⟨m,T,p,hp,hm⟩ := hc n hnat
  have hg := G.gate_count hnat p hp v
  have h1 : (n:ℝ) ^ d ≤ 2 * (m:ℝ) + 1 := by
    unfold d
    rw [Real.rpow_natCast]
    exact_mod_cast hg
  have he2 : d = ε + (r + ε) := by dsimp [ε]; ring
  rw [he2,Real.rpow_add hpos] at h1
  have h2 := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hpos (r + ε))
  have h3 := Real.one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hnat)
    (show 0 ≤ r + ε by linarith)
  linarith

def Subcubic : Prop := ∀ v, (G.rim {v}).card ≤ 3

theorem subcubic_of_lt (h : G.tau F < 27/8) : G.Subcubic := by
  intro v
  have hv := (G.degree_le_tau F v).trans_lt h
  have : ((G.rim {v}).card : ℝ) < 4 := by linarith
  have : (G.rim {v}).card < 4 := by exact_mod_cast this
  omega

def TetraTest : Prop :=
  ∀ q : ℕ, 0 < q → G.Projects F (q ^ 2) (q ^ 3) (q ^ 3) (q ^ 3)

def ThetaTest : Prop :=
  ∀ q : ℕ, 0 < q → G.Projects F q (q ^ 2) q q

end Carve.Graph
end

/-! Finite loopless multigraphs: obstructing a width-three carving. -/
noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

def Touch (x y : Finset V) : Prop :=
  ∃ e, (G.src e ∈ x ∧ G.dst e ∈ y) ∨ (G.src e ∈ y ∧ G.dst e ∈ x)

inductive Bond : Finset V → Prop where
  | leaf (v : V) : Bond {v}
  | join {s t : Finset V} (hd : Disjoint s t) (hs : Bond s) (ht : Bond t)
      (htouch : G.Touch s t) : Bond (s ∪ t)

end Carve.Graph
end

/-! A routing transfers lower bounds by formal substitution. Each label of H
has a disjoint bundle of edges of G, connected in G's line graph and reaching
the assigned poles. The bundle may branch, and distinct bundles can meet
at vertices. -/
noncomputable section
namespace Carve.Graph

open Finset MvPolynomial AD
open scoped Classical

variable {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
    [DecidableEq V'] [DecidableEq E'] [Fintype E'] [Fintype V']

structure Route (G : Graph V E) (H : Graph V' E') where
  pole : V' ↪ V
  label : E → Option E'
  reach : ∀ v e', e' ∈ H.rim {v} → ∃ e ∈ G.rim {pole v}, label e = some e'
  connected : ∀ e' a b, label a = some e' → label b = some e' →
    Relation.ReflTransGen (fun i j => label i = some e' ∧ label j = some e' ∧
      ∃ v, i ∈ G.rim {v} ∧ j ∈ G.rim {v}) a b

namespace Route
variable {G : Graph V E} {H : Graph V' E'} (R : G.Route H)
    {n : ℕ} (hn : 0 < n)

def expand (q : E' → Fin n) (e : E) : Fin n :=
  match R.label e with
  | some j => q j
  | none => ⟨0,hn⟩

lemma expand_eq {e : E} {j : E'} (he : R.label e = some j) (q : E' → Fin n) :
    R.expand hn q e = q j := by simp [expand, he]

lemma exists_edge (j : E') : ∃ e, R.label e = some j := by
  obtain ⟨e,_,he⟩ := R.reach (H.src j) j (by simp [Ne.symm (H.sep j)])
  exact ⟨e,he⟩

lemma inj : Function.Injective (R.expand hn) := by
  intro p q h
  funext j
  obtain ⟨e,he⟩ := R.exists_edge j
  exact (R.expand_eq hn he p).symm.trans ((congrFun h e).trans (R.expand_eq hn he q))

def Good (v : V) (w : Word n (G.rim {v})) : Prop :=
  ∃ q : E' → Fin n, read (G.rim {v}) (R.expand hn q) = w

lemma global_of_good (p : E → Fin n) (h : ∀ v, R.Good hn v (read _ p)) :
    p ∈ Set.range (R.expand hn) := by
  choose e he using R.exists_edge
  refine ⟨fun j => p (e j), ?_⟩
  funext i
  cases hh : R.label i with
  | none =>
    have hi : i ∈ G.rim {G.src i} := by simp [Ne.symm (G.sep i)]
    obtain ⟨q,hq⟩ := h (G.src i)
    change R.expand hn _ i = _
    have eq : R.expand hn q i = p i := congrFun hq ⟨i,hi⟩
    simpa [expand, hh] using eq
  | some j =>
    rw [R.expand_eq hn hh]
    have path := R.connected j (e j) i (he j) hh
    revert hh
    induction path with
    | refl => intro; rfl
    | @tail b c path step ih =>
      intro _
      obtain ⟨hb,hc,v,hbv,hcv⟩ := step
      obtain ⟨q,hq⟩ := h v
      have eq₁ : R.expand hn q b = p b := congrFun hq ⟨b,hbv⟩
      have eq₂ : R.expand hn q c = p c := congrFun hq ⟨c,hcv⟩
      rw [R.expand_eq hn hb] at eq₁
      rw [R.expand_eq hn hc] at eq₂
      exact (ih hb).trans (eq₁.symm.trans eq₂)

lemma decode (v : V') (p q : E' → Fin n)
    (h : read (G.rim {R.pole v}) (R.expand hn p) = read _ (R.expand hn q)) :
    read (H.rim {v}) p = read _ q := by
  funext j
  obtain ⟨e,he,hej⟩ := R.reach v j j.2
  exact (R.expand_eq hn hej p).symm.trans
    ((congrFun h ⟨e,he⟩).trans (R.expand_eq hn hej q))

variable {F : Type*} [Field F] {a b c : ℕ}
local notation "T" => MvPolynomial (TestVar a b c) F

def liftVar (z : H.Inputs n → T) (v : V) (w : Word n (G.rim {v})) : T :=
  if hv : R.Good hn v w then
    Function.extend R.pole (fun i => z ⟨i, read _ (Classical.choose hv)⟩) (fun _ => 1) v
  else 0

lemma liftVar_valid (z : H.Inputs n → T) (hz : ∀ i, z i ∈ beginSet _ F)
    (v : V) (w : Word n (G.rim {v})) : R.liftVar hn z v w ∈ beginSet _ F := by
  unfold liftVar
  split
  · by_cases h : v ∈ Set.range R.pole
    · obtain ⟨i,rfl⟩ := h
      rw [R.pole.injective.extend_apply]
      exact hz _
    · rw [Function.extend_apply' _ _ _ h]
      exact Or.inl ⟨1,map_one _⟩
  · exact Or.inl ⟨0,map_zero _⟩

lemma product_lifted (z : H.Inputs n → T) (q : E' → Fin n) :
    (∏ v, R.liftVar hn z v (read _ (R.expand hn q))) =
    ∏ v, z ⟨v, read _ q⟩ := by
  symm
  refine Fintype.prod_of_injective R.pole R.pole.injective _ _ ?_ ?_
  · intro v hv
    have e : R.Good hn v (read _ (R.expand hn q)) := ⟨q,rfl⟩
    rw [liftVar,dif_pos e,Function.extend_apply' _ _ _ hv]
  · intro i
    have e : R.Good hn (R.pole i) (read _ (R.expand hn q)) := ⟨q,rfl⟩
    rw [liftVar,dif_pos e,R.pole.injective.extend_apply]
    rw [R.decode hn i _ _ (Classical.choose_spec e)]

include R hn in
theorem projects (hp : H.Projects F n a b c) : G.Projects F n a b c := by
  obtain ⟨z,hz,eq⟩ := hp
  refine ⟨fun i => R.liftVar hn z i.1 i.2, fun i => R.liftVar_valid hn z hz _ _,?_⟩
  rw [← eq, contraction, contraction, map_sum, map_sum]
  simp only [raw,map_prod,aeval_X]
  symm
  refine Fintype.sum_of_injective (R.expand hn) (R.inj hn) _ _ ?_ ?_
  · intro p h
    have hex : ∃ v, ¬R.Good hn v (read _ p) := by
      by_contra! he
      exact h (R.global_of_good hn p he)
    obtain ⟨v,hv⟩ := hex
    apply prod_eq_zero (mem_univ v)
    exact dif_neg hv
  · intro q
    exact (R.product_lifted hn z q).symm

end Route
end Carve.Graph
end

/-! # Sharp witnesses at width three

The double-edge triangle (01, 01, 02, 12) has a q² wire on 01 and
two q wires. Subdividing its second 01 produces the simple diamond
(01, 02, 12, 03, 13), whose degree-two vertex 3 is specialized
to an identity in the projection. Both graphs have width at most
three and attain the same exponent, unconditionally. -/

noncomputable section
namespace Carve
open Finset MvPolynomial AD

-- Define the public witness before Theta.wires so its Fin 4 numerals use the
-- same generated NeZero certificate as the independently compiled Challenge.
def Diamond.graph : Graph (Fin 4) (Fin 5) :=
  ⟨![0,0,1,0,1], ![1,2,2,3,3], by decide⟩

namespace Theta

def graph : Graph (Fin 3) (Fin 4) :=
  ⟨![0,0,0,1], ![1,1,2,2], by decide⟩

theorem carved : graph.Carved 3 univ := by
  rw [show (univ : Finset (Fin 3)) = ({0} ∪ {1}) ∪ {2} by decide]
  exact .join (by decide)
    (.join (by decide) (.leaf 0 (by decide)) (.leaf 1 (by decide)) (by decide))
    (.leaf 2 (by decide)) (by decide)

variable {q : ℕ}
abbrev Triple (q : ℕ) := (Fin (q^2) × Fin q) × Fin q

def pair (q : ℕ) : (Fin q × Fin q) ≃ Fin (q^2) :=
  Fintype.equivFinOfCardEq (by simp [sq])

def wires (q : ℕ) : (Fin 4 → Fin q) ≃ Triple q where
  toFun w := ((pair q (w 0, w 1), w 2), w 3)
  invFun t := ![((pair q).symm t.1.1).1, ((pair q).symm t.1.1).2, t.1.2, t.2]
  left_inv := by
    intro w
    funext e
    fin_cases e <;> simp
  right_inv := by intro t; simp

variable (F : Type*) [Field F]

abbrev Ring (F : Type*) [Field F] (q : ℕ) := MvPolynomial (TestVar (q^2) q q) F

def localEntry : (v : Fin 3) → Word q (graph.rim {v}) → Ring F q
  | 0, w => X (.inl (pair q (w ⟨0,by decide⟩,w ⟨1,by decide⟩),w ⟨2,by decide⟩))
  | 1, w => X (.inr (.inl (pair q (w ⟨0,by decide⟩,w ⟨1,by decide⟩),w ⟨3,by decide⟩)))
  | 2, w => X (.inr (.inr (w ⟨3,by decide⟩,w ⟨2,by decide⟩)))

def project (i : graph.Inputs q) : Ring F q := localEntry F i.1 i.2

lemma free (i : graph.Inputs q) : project F i ∈ beginSet _ F := by
  rcases i with ⟨v,w⟩
  fin_cases v <;> exact Or.inr ⟨_,rfl⟩

def monomialAt (t : Triple q) : Ring F q :=
  X (.inl t.1) * (X (.inr (.inl (t.1.1,t.2))) * X (.inr (.inr (t.2,t.1.2))))

lemma trace_sum : ∑ t : Triple q, monomialAt F t = trilinear F (q^2) q q := by
  rw [trilinear, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [factor, Finset.mul_sum]
  rfl

theorem realizes : aeval (project F (q := q)) (graph.contraction F q) =
    trilinear F (q^2) q q := by
  rw [Graph.contraction, map_sum, ← trace_sum]
  refine Fintype.sum_equiv (wires q) _ _ (fun w => ?_)
  rw [Graph.raw,Fin.prod_univ_three]
  simp only [map_mul, aeval_X, mul_assoc]
  rfl

theorem thetaTest : graph.ThetaTest F := by
  intro q _
  exact ⟨project F, free F, realizes F⟩

end Theta

namespace Diamond

theorem simple : graph.Simple := by unfold Graph.Simple; decide

theorem carved : graph.Carved 3 univ := by
  rw [show (univ : Finset (Fin 4)) = ({0} ∪ {2}) ∪ ({1} ∪ {3}) by decide]
  exact .join (by decide)
    (.join (by decide) (.leaf 0 (by decide)) (.leaf 2 (by decide)) (by decide))
    (.join (by decide) (.leaf 1 (by decide)) (.leaf 3 (by decide)) (by decide))
    (by decide)

def pole : Fin 3 ↪ Fin 4 := ⟨![0,1,2],by unfold Function.Injective; decide⟩

def label : Fin 5 → Option (Fin 4) := ![some 0,some 2,some 3,some 1,some 1]

def route : graph.Route Theta.graph where
  pole := pole
  label := label
  reach := by decide
  connected := by
    intro j a b ha hb
    have h : ∀ (j : Fin 4) (a b : Fin 5), label a = some j → label b = some j →
        ∃ v, a ∈ graph.rim {v} ∧ b ∈ graph.rim {v} := by decide
    exact Relation.ReflTransGen.single ⟨ha,hb,h j a b ha hb⟩

variable (F : Type*) [Field F]

theorem thetaTest : graph.ThetaTest F :=
  fun q hq => route.projects hq (Theta.thetaTest F q hq)

end Diamond
end Carve
end

noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

def Cluster (S : Finset E) (i j : E) :=
  i ∈ S ∧ j ∈ S ∧ ∃ v, i ∈ G.rim {v} ∧ j ∈ G.rim {v}

def Ends (S : Finset E) (x : V) := ∃ i ∈ S, i ∈ G.rim {x}
structure Track (S : Finset E) (x y : V) : Prop where
  trivial : S = ∅ → x = y
  fromX : S ≠ ∅ → G.Ends S x
  toY : S ≠ ∅ → G.Ends S y
  chain : ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (G.Cluster S) i j

variable {G : Graph V E} {S T : Finset E} {x y z : V}

lemma Track.flip (h : G.Track S x y) : G.Track S y x :=
  ⟨fun e => (h.trivial e).symm,h.toY,h.fromX,h.chain⟩

lemma Track.nil (x : V) : G.Track ∅ x x :=
  ⟨fun _ => rfl,fun e => False.elim (e rfl),fun e => False.elim (e rfl),by simp⟩

lemma Track.edge {e : E} (hx : e ∈ G.rim {x}) (hy : e ∈ G.rim {y}) : G.Track {e} x y where
  trivial := by simp
  fromX := fun _ => ⟨e,mem_singleton_self _,hx⟩
  toY := fun _ => ⟨e,mem_singleton_self _,hy⟩
  chain := by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]

lemma Track.extend {U : Finset E} (h : G.Track S x y) (hs : S ⊆ U) (i : E) (hi : i ∈ S)
    (j : E) (hj : j ∈ S) : Relation.ReflTransGen (G.Cluster U) i j := by
  refine Relation.ReflTransGen.mono ?_ _ _ (h.chain i hi j hj)
  rintro a b ⟨ha,hb,hv⟩
  exact ⟨hs ha,hs hb,hv⟩

lemma Track.join (h : G.Track S x y) (k : G.Track T y z) :
    G.Track (S ∪ T) x z := by
  by_cases hs : S = ∅
  · rw [h.trivial hs,hs,empty_union]; exact k
  by_cases ht : T = ∅
  · rw [← k.trivial ht,ht,union_empty]; exact h
  obtain ⟨a,ha,ha'⟩ := h.fromX hs
  obtain ⟨b,hb,hb'⟩ := h.toY hs
  obtain ⟨c,hc,hc'⟩ := k.fromX ht
  obtain ⟨d,hd,hd'⟩ := k.toY ht
  refine ⟨by simp [hs],fun _ => ⟨a,mem_union_left _ ha,ha'⟩,
    fun _ => ⟨d,mem_union_right _ hd,hd'⟩,?_⟩
  have bc : G.Cluster (S ∪ T) b c := ⟨mem_union_left _ hb,mem_union_right _ hc,y,hb',hc'⟩
  have cb : G.Cluster (S ∪ T) c b := ⟨mem_union_right _ hc,mem_union_left _ hb,y,hc',hb'⟩
  intro i hi j hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact h.extend subset_union_left _ hi _ hj
  · exact ((h.extend subset_union_left _ hi _ hb).tail bc).trans
      (k.extend subset_union_right _ hc _ hj)
  · exact ((k.extend subset_union_right _ hi _ hc).tail cb).trans
      (h.extend subset_union_left _ hb _ hj)
  · exact k.extend subset_union_right _ hi _ hj

variable {V' E' : Type} [DecidableEq V'] [DecidableEq E'] [Fintype E'] {H : Graph V' E'}

theorem routable (p : V' ↪ V) (W : E' → Finset E)
    (walk : ∀ i, G.Track (W i) (p (H.src i)) (p (H.dst i)))
    (sep : ∀ i j, i ≠ j → Disjoint (W i) (W j)) : Nonempty (G.Route H) := by
  classical
  let L := fun e => if h : ∃ i, e ∈ W i then some h.choose else none
  have eq (e : E) (i : E') : L e = some i ↔ e ∈ W i := by
    by_cases hi : ∃ j, e ∈ W j
    · simp only [L, dif_pos hi, Option.some.injEq]
      constructor
      · rintro rfl; exact hi.choose_spec
      · intro he
        by_contra hn
        exact disjoint_left.mp (sep _ _ hn) hi.choose_spec he
    · simp only [L,dif_neg hi]
      simp only [reduceCtorEq,false_iff]
      exact fun he => hi ⟨i,he⟩
  refine ⟨p,L,?_,?_⟩
  · intro v i hi
    have nonempty : W i ≠ ∅ := fun h => H.sep i (p.injective ((walk i).trivial h))
    have h : G.Ends (W i) (p v) := by
      rw [mem_rim] at hi
      rcases hi with (⟨h,_⟩|⟨_,h⟩)
      · rw [← mem_singleton.mp h]; exact (walk i).fromX nonempty
      · rw [← mem_singleton.mp h]; exact (walk i).toY nonempty
    obtain ⟨e,he,hr⟩ := h
    exact ⟨e,hr,(eq e i).mpr he⟩
  · intro i a b ha hb
    refine Relation.ReflTransGen.mono ?_ _ _ ((walk i).chain _ ((eq _ _).mp ha) _ ((eq _ _).mp hb))
    rintro x y ⟨hx,hy,hv⟩
    exact ⟨(eq _ _).mpr hx,(eq _ _).mpr hy,hv⟩

end Carve.Graph
end

noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)
variable {s t : Finset V} {x y z : V}

def Leg (s : Finset V) (v a : V) (p : Finset E) := p ⊆ G.inner s ∧ G.Track p v a
def Fan (s : Finset V) (x y z : V) := ∃ v ∈ s, ∃ A B C,
    G.Leg s v x A ∧ G.Leg s v y B ∧ G.Leg s v z C ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
def Fans (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Fan s x y z

variable {G : Graph V E}
lemma inner_mono (h : s ⊆ t) : G.inner s ⊆ G.inner t := by
  intro i hi
  rw [mem_inner] at *
  exact ⟨h hi.1,h hi.2⟩

lemma Fan.rot (h : G.Fan s x y z) : G.Fan s y z x := by
  obtain ⟨v,hv,A,B,C,ha,hb,hc,ab,ac,bc⟩ := h
  exact ⟨v,hv,B,C,A,hb,hc,ha,bc,ab.symm,ac.symm⟩

lemma Leg.mono {v : V} {A : Finset E} (h : G.Leg s v x A) (e : s ⊆ t) :
    G.Leg t v x A := ⟨h.1.trans (inner_mono e), h.2⟩

lemma Fan.mono (h : G.Fan s x y z) (e : s ⊆ t) : G.Fan t x y z := by
  obtain ⟨v,hv,A,B,C,ha,hb,hc,ab,ac,bc⟩ := h
  exact ⟨v,e hv,A,B,C,ha.mono e,hb.mono e,hc.mono e,ab,ac,bc⟩

lemma Fans.leg (h : G.Fans s) (hx : x ∈ s) (hy : y ∈ s) : ∃ A, G.Leg s x y A := by
  obtain ⟨_,_,A,B,_,ha,hb,_⟩ := h x hx y hy y hy
  exact ⟨A ∪ B,union_subset ha.1 hb.1,ha.2.flip.join hb.2⟩

lemma touch_edge (h : G.Touch s t) : ∃ e u w, u ∈ s ∧ w ∈ t ∧
    ((G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)) := by
  obtain ⟨e,a|a⟩ := h
  · exact ⟨e,_,_,a.1,a.2,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨e,_,_,a.2,a.1,Or.inr ⟨rfl,rfl⟩⟩

lemma edge_case {e : E} {u w : V}
    (hh : (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)) :
    G.Track {e} u w := by
  have h := G.sep e
  apply Track.edge <;> simp only [mem_rim,mem_singleton] <;> grind

lemma fan_join (d : Disjoint s t) (hs : G.Fans s) (ht : G.Fans t)
    (h : G.Touch s t) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ t) :
    G.Fan (s ∪ t) x y z := by
  obtain ⟨e,u,w,hu,hw,he⟩ := touch_edge h
  obtain ⟨v,hv,A,B,C,ha,hb,hc,ab,ac,bc⟩ := hs x hx y hy u hu
  obtain ⟨Z,hz'⟩ := ht.leg hw hz
  have ee : e ∈ G.inner (s ∪ t) := by
    simp only [mem_inner,mem_union]; grind
  have ne : e ∉ G.inner s := by
    have := disjoint_right.mp d hw
    simp only [mem_inner]; grind
  have eT : Disjoint (G.inner s) Z :=
    (G.disj_inner_hit d).mono_right (hz'.1.trans (G.inner_subset_hit _))
  have ds (p : Finset E) (a : p ⊆ G.inner s) (b : Disjoint p C) :
      Disjoint p ((C ∪ {e}) ∪ Z) := by
    rw [disjoint_union_right,disjoint_union_right,disjoint_singleton_right]
    exact ⟨⟨b,fun he' => ne (a he')⟩,eT.mono_left a⟩
  refine ⟨v,mem_union_left _ hv,A,B,(C ∪ {e}) ∪ Z,ha.mono subset_union_left,
     hb.mono subset_union_left, ?_,ab,ds A ha.1 ac,ds B hb.1 bc⟩
  exact ⟨union_subset
      (union_subset (hc.1.trans (inner_mono subset_union_left)) (singleton_subset_iff.mpr ee))
      (hz'.1.trans (inner_mono subset_union_right)),
    (hc.2.join (edge_case he)).join hz'.2⟩

lemma bond_fans (h : G.Bond s) : G.Fans s := by
  induction h with
  | leaf v =>
    intro x hx y hy z hz
    rw [mem_singleton.mp hx, mem_singleton.mp hy, mem_singleton.mp hz]
    have L : G.Leg {v} v v ∅ := ⟨empty_subset _,Track.nil _⟩
    exact ⟨v,mem_singleton_self _,_,_,_,L,L,L,by simp⟩
  | @join s t d _ _ h hs ht =>
    intro x hx y hy z hz
    have h' : G.Touch t s := by
      obtain ⟨e,hs'⟩ := h
      exact ⟨e,hs'.symm⟩
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
      rcases mem_union.mp hz with hz|hz
    · exact (hs _ hx _ hy _ hz).mono subset_union_left
    · exact fan_join d hs ht h hx hy hz
    · exact (fan_join d hs ht h hz hx hy).rot
    · rw [union_comm]; exact (fan_join d.symm ht hs h' hy hz hx).rot.rot
    · exact (fan_join d hs ht h hy hz hx).rot.rot
    · rw [union_comm]; exact (fan_join d.symm ht hs h' hz hx hy).rot
    · rw [union_comm]; exact fan_join d.symm ht hs h' hx hy hz
    · exact (ht _ hx _ hy _ hz).mono subset_union_right

end Carve.Graph
end

/-! # A division-free projection from the tetrahedron to square multiplication

The edges of K₄, in order, are 01, 02, 12, 03, 13, 23. Each carries a
q²-valued label. At vertex 3 split the three incoming labels into pairs
of q-digits and require them to be (i,j), (i,k), (k,j). At each of
vertices 0, 1 and 2, attach one digit to the corresponding q² label
to realize three q³-valued wires. The equality of polynomials below
is by a bijection, with no averaging or characteristic restriction. -/

noncomputable section
namespace Carve.K4
open Finset MvPolynomial AD

def graph : Graph (Fin 4) (Fin 6) :=
  ⟨![0,0,1,0,1,2], ![1,2,2,3,3,3], by decide⟩

theorem simple : graph.Simple := by unfold Graph.Simple; decide

variable {q : ℕ}
abbrev EdgeLab (q : ℕ) := Fin (q ^ 2)
abbrev Wire (q : ℕ) := Fin (q ^ 3)
abbrev Labels (q : ℕ) := Fin 6 → EdgeLab q
abbrev Triple (q : ℕ) := (Wire q × Wire q) × Wire q

def pair (q : ℕ) : (Fin q × Fin q) ≃ EdgeLab q :=
  Fintype.equivFinOfCardEq (by simp [sq])

def triple (q : ℕ) : (EdgeLab q × Fin q) ≃ Wire q :=
  Fintype.equivFinOfCardEq (by simp [EdgeLab,pow_succ])

def ok (a b c : EdgeLab q) : Prop :=
  ((pair q).symm a).1 = ((pair q).symm b).1 ∧
  ((pair q).symm a).2 = ((pair q).symm c).2 ∧
  ((pair q).symm b).2 = ((pair q).symm c).1

def valid (w : Labels q) : Prop := ok (w 3) (w 4) (w 5)

def decode (w : Labels q) : Triple q :=
  ((triple q (w 0, ((pair q).symm (w 3)).1),
    triple q (w 1, ((pair q).symm (w 3)).2)),
    triple q (w 2, ((pair q).symm (w 4)).2))

def encode (t : Triple q) : Labels q :=
  let i := (triple q).symm t.1.1
  let j := (triple q).symm t.1.2
  let k := (triple q).symm t.2
  ![i.1, j.1, k.1, pair q (i.2,j.2), pair q (i.2,k.2), pair q (k.2,j.2)]

theorem encode_valid (t : Triple q) : valid (encode t) := by
  simp [encode, valid, ok]

theorem decode_encode (t : Triple q) : decode (encode t) = t := by
  simp [encode, decode]

theorem encode_decode (w : Labels q) (h : valid w) : encode (decode w) = w := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  funext e
  fin_cases e <;> simp [encode, decode]
  · simp [h₁]
  · simp [h₂,h₃]

variable (F : Type*) [Field F]

abbrev Ring (F : Type*) [Field F] (q : ℕ) := MvPolynomial (TestVar (q^3) (q^3) (q^3)) F

open scoped Classical in
def localEntry : (v : Fin 4) → Word (q^2) (graph.rim {v}) → Ring F q
  | 0, w => X (.inl (triple q (w ⟨0,by decide⟩,((pair q).symm (w ⟨3,by decide⟩)).1),
                      triple q (w ⟨1,by decide⟩,((pair q).symm (w ⟨3,by decide⟩)).2)))
  | 1, w => X (.inr (.inl (triple q (w ⟨0,by decide⟩,((pair q).symm (w ⟨4,by decide⟩)).1),
                            triple q (w ⟨2,by decide⟩,((pair q).symm (w ⟨4,by decide⟩)).2))))
  | 2, w => X (.inr (.inr (triple q (w ⟨2,by decide⟩,((pair q).symm (w ⟨5,by decide⟩)).1),
                            triple q (w ⟨1,by decide⟩,((pair q).symm (w ⟨5,by decide⟩)).2))))
  | 3, w => if ok (w ⟨3,by decide⟩) (w ⟨4,by decide⟩) (w ⟨5,by decide⟩) then 1 else 0

def project (i : graph.Inputs (q ^ 2)) : Ring F q := localEntry F i.1 i.2

lemma free (i : graph.Inputs (q ^ 2)) : project F i ∈ beginSet _ F := by
  classical
  rcases i with ⟨v,w⟩
  fin_cases v
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩
  · simp only [project, localEntry]
    split
    · exact Or.inl ⟨1, map_one _⟩
    · exact Or.inl ⟨0, map_zero _⟩

def monomialAt (t : Triple q) : Ring F q :=
  X (.inl t.1) * (X (.inr (.inl (t.1.1,t.2))) * X (.inr (.inr (t.2,t.1.2))))

open scoped Classical in
lemma term (w : Labels q) :
    aeval (project F (q := q)) (graph.raw (n := q^2) (X (R := F)) univ w) =
    if valid w then monomialAt F (decode w) else 0 := by
  classical
  rw [Graph.raw,Fin.prod_univ_four]
  simp only [map_mul, aeval_X]
  have h₃ : project F (q := q) ⟨3,read _ w⟩ = (if valid w then 1 else 0) := rfl
  rw [h₃]
  simp only [project, localEntry, read]
  by_cases h : valid w
  · rw [if_pos h,if_pos h]
    obtain ⟨h₁,h₂,h₃⟩ := h
    simp [monomialAt, decode, h₁, h₂, h₃, mul_assoc]
  · rw [if_neg h,if_neg h,mul_zero]

lemma trace_sum : ∑ t : Triple q, monomialAt F t = trilinear F (q^3) (q^3) (q^3) := by
  rw [trilinear, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [factor, Finset.mul_sum]
  rfl

theorem realizes : aeval (project F (q := q)) (graph.contraction F (q^2)) =
    trilinear F (q^3) (q^3) (q^3) := by
  classical
  rw [Graph.contraction, map_sum, ← trace_sum]
  simp only [term F, ← Finset.sum_filter]
  apply Finset.sum_bij' (fun w _ => decode w) (fun t _ => encode t)
  · intro w hw
    exact mem_univ _
  · intro t _
    exact mem_filter.mpr ⟨mem_univ _, encode_valid _⟩
  · intro w hw
    exact encode_decode w (mem_filter.mp hw).2
  · intro t _
    exact decode_encode _
  · intro w _
    rfl

theorem tetraTest : graph.TetraTest F := by
  intro q _
  exact ⟨project F, free F, realizes F⟩

end Carve.K4
end
