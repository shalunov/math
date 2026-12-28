module

public import BorelProof.Clusters
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
Rational polynomial expressions on a family of observables. Working
with functions lets us restrict variables to integer-valued traces and
to arbitrary subsets without any uniqueness hypothesis on coordinates.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set

variable {X Y Z : Type*}

abbrev Vars (X : Type*) := Set (X → ℚ)

inductive Form (V : Vars X) : (X → ℚ) → Prop
  | var {u} (h : u ∈ V) : Form V u
  | const (a : ℚ) : Form V (fun _ => a)
  | add {f g} (a : Form V f) (b : Form V g) : Form V fun x => f x + g x
  | mul {f g} (a : Form V f) (b : Form V g) : Form V fun x => f x * g x

def Integral (V : Vars X) (f : X → ℤ) := Form V (fun x => (f x : ℚ))

variable {V U : Vars X} {W : Vars Y} {f g : X → ℚ}
    {a b : X → ℤ} {s : Y → X}

namespace Form

theorem congr (h : Form V f) (e : ∀ x, f x = g x) : Form V g := (funext e : f = g) ▸ h

theorem subst (h : Form V f) (k : ∀ u ∈ V, Form W (fun y => u (s y))) :
    Form W (fun y => f (s y)) := by
  induction h with
  | var e => exact k _ e
  | const r => exact .const r
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem mono (h : Form V f) (k : ∀ u ∈ V, Form U u) : Form U f :=
  h.subst (s := id) k

theorem sub (h : Form V f) (k : Form V g) : Form V (fun x => f x - g x) :=
  (h.add ((const (-1)).mul k)).congr fun _ => by ring

theorem div (h : Form V f) (c : ℚ) : Form V (fun x => f x / c) :=
  (h.mul (const c⁻¹)).congr fun _ => by rw [div_eq_mul_inv]

theorem pow (h : Form V f) (k : ℕ) : Form V (fun x => f x ^ k) := by
  induction k with
  | zero => exact (const 1).congr fun _ => (pow_zero _).symm
  | succ _ ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem sum {I : Type*} {f : I → X → ℚ} (p : Finset I) (h : ∀ i ∈ p, Form V (f i)) :
    Form V (fun x => ∑ i ∈ p, f i x) := by
  induction p using Finset.induction_on with
  | empty => simpa using (const (V := V) 0)
  | @insert i p m ih =>
    simp only [Finset.sum_insert m]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

end Form

namespace Integral

theorem const (c : ℤ) : Integral V (fun _ => c) := Form.const _

theorem congr (h : Integral V a) (e : ∀ x, a x = b x) : Integral V b :=
  (funext e : a = b) ▸ h

theorem subst (h : Integral V a) (k : ∀ u ∈ V, Form W (fun y => u (s y))) :
    Integral W (fun y => a (s y)) := Form.subst (f := fun x => (a x : ℚ)) (s := s) h k

theorem mono (h : Integral V a) (k : ∀ u ∈ V, Form U u) : Integral U a :=
  h.subst (s := id) k

theorem add (h : Integral V a) (k : Integral V b) : Integral V (fun x => a x + b x) :=
  (Form.add h k).congr fun _ => (Int.cast_add _ _).symm

theorem sub (h : Integral V a) (k : Integral V b) : Integral V (fun x => a x - b x) :=
  (Form.sub h k).congr fun _ => (Int.cast_sub _ _).symm

theorem neg (h : Integral V a) : Integral V (fun x => -a x) :=
  ((const 0).sub h).congr fun _ => zero_sub _

theorem mul (h : Integral V a) (k : Integral V b) : Integral V (fun x => a x * b x) :=
  (Form.mul h k).congr fun _ => (Int.cast_mul _ _).symm

end Integral

def time (V : Vars X) : Vars (ℤ × X) :=
  insert (fun x => x.1) ((fun u x => u x.2) '' V)

theorem clock : Integral (time V) Prod.fst := .var (.inl rfl)

theorem Form.fixed (h : Form V f) : Form (time V) (fun x => f x.2) :=
  h.subst (s := Prod.snd) fun _ m => .var (.inr (mem_image_of_mem _ m))

theorem Integral.fixed (h : Integral V a) : Integral (time V) (fun x => a x.2) :=
  Form.fixed h

/-- A discrete primitive is normalized at zero. Its recurrence holds at
every integer, including when n is negative. -/
def Primitive (V : Vars X) (f : ℤ × X → ℚ) :=
  ∃ g : ℤ × X → ℚ, Form (time V) g ∧ (∀ x, g (0,x) = 0) ∧
    ∀ n x, g (n+1,x) - g (n,x) = f (n,x)

namespace Primitive

variable {a b : ℤ × X → ℚ}

theorem congr (h : Primitive V a) (e : ∀ x, a x = b x) : Primitive V b :=
  (funext e : a = b) ▸ h

theorem add (h : Primitive V a) (k : Primitive V b) : Primitive V fun x => a x + b x := by
  obtain ⟨f,p,r,u⟩ := h
  obtain ⟨g,q,s,v⟩ := k
  refine ⟨_,p.add q,fun x => by rw [r,s,zero_add],fun n x => ?_⟩
  dsimp only
  rw [← u,← v]
  ring

theorem scale (h : Primitive V a) (hf : Form V f) :
    Primitive V fun x => a x * f x.2 := by
  obtain ⟨g,p,r,u⟩ := h
  refine ⟨_,p.mul hf.fixed,fun x => by rw [r,zero_mul],fun n x => ?_⟩
  dsimp only
  rw [← u,_root_.sub_mul]

theorem sub (h : Primitive V a) (k : Primitive V b) : Primitive V fun x => a x - b x :=
  (h.add (k.scale (.const (-1)))).congr fun _ => by ring

theorem sum {I : Type*} {f : I → ℤ × X → ℚ} (p : Finset I) (h : ∀ i ∈ p, Primitive V (f i)) :
    Primitive V (fun x => ∑ i ∈ p, f i x) := by
  induction p using Finset.induction_on with
  | empty =>
    refine ⟨_,.const 0,fun _ => rfl,?_⟩
    simp
  | @insert i p m ih =>
    simp only [Finset.sum_insert m]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

theorem powers (k : ℕ) : Primitive V fun x => (x.1 : ℚ)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have p : Primitive V fun x => ((x.1 : ℚ)+1)^(k+1) - (x.1 : ℚ)^(k+1) := by
      refine ⟨_,Form.pow (clock (V := V)) (k+1),?_,?_⟩
      · intro x
        simp
      intro n x
      simp
    have q := Primitive.sum (f := fun i (x : ℤ × X) =>
      (x.1 : ℚ)^i * ((k+1).choose i : ℚ)) (Finset.range k)
        (fun i h => (ih i (Finset.mem_range.mp h)).scale (.const _))
    refine ((p.sub q).scale (.const ((k+1:ℚ)⁻¹))).congr fun x => ?_
    rw [add_pow,Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,Nat.choose_succ_self_right,
      Nat.cast_add]
    have pos : (k:ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

end Primitive

def Summable (V : Vars X) (f : ℤ × X → ℚ) :=
  ∀ k : ℕ, Primitive V (fun x => f x * (x.1 : ℚ)^k)

theorem Form.multSummable {f : ℤ × X → ℚ} (h : Form (time V) f) :
    ∀ g, Summable V g → Summable V (fun x => f x * g x) := by
  induction h with
  | var e =>
    rcases e with rfl|⟨u,m,rfl⟩
    · exact fun g hg k => (hg (k+1)).congr fun _ => by rw [pow_succ]; ring
    exact fun g hg k => ((hg k).scale (.var m)).congr fun _ => by ring
  | const r => exact fun g hg k => ((hg k).scale (.const r)).congr fun _ => by ring
  | add _ _ a b => exact fun g hg k => ((a _ hg k).add (b _ hg k)).congr fun _ => by ring
  | mul _ _ a b => exact fun g hg k => (a _ (b _ hg) k).congr fun _ => by ring

theorem Form.primitive {f : ℤ × X → ℚ} (h : Form (time V) f) : Primitive V f :=
  (h.multSummable (fun _ => 1)
    (fun k => (Primitive.powers k).congr fun _ => by rw [one_mul]) 0).congr fun _ => by simp

theorem Integral.primitive {f : ℤ × X → ℤ} (h : Integral (time V) f) :
    ∃ g : ℤ × X → ℤ, Integral (time V) g ∧ (∀ x, g (0,x) = 0) ∧
      ∀ n x, g (n+1,x) = g (n,x) + f (n,x) := by
  obtain ⟨g,p,r,w⟩ := Form.primitive h
  have integer (x : X) (n : ℤ) : ∃ k : ℤ, g (n,x) = k := by
    induction n using Int.induction_on with
    | zero => exact ⟨0,by rw [r,Int.cast_zero]⟩
    | succ n ih =>
      obtain ⟨k,e⟩ := ih
      exact ⟨k + f (n,x),by rw [Int.cast_add,← e]; exact sub_eq_iff_eq_add'.mp (w _ _)⟩
    | pred n ih =>
      obtain ⟨k,e⟩ := ih
      have a := w (-(n:ℤ)-1) x
      rw [sub_add_cancel,e] at a
      exact ⟨k - f (-(n:ℤ)-1,x),by rw [Int.cast_sub]; linarith⟩
  choose d e using integer
  refine ⟨fun x => d x.2 x.1,p.congr (fun _ => e _ _),?_,?_⟩
  · intro x
    apply Int.cast_injective (α := ℚ)
    rw [← e,r,Int.cast_zero]
  intro n x
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add,← e,← e]
  exact sub_eq_iff_eq_add'.mp (w _ _)

end Weiss.Box
