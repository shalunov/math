module

public import Coordinates

/-!
Polynomial bounds for the triangular formulas. A common exponent is
taken over finitely many indices and then kept fixed. Bounds at an
index never inspect entries at any later index.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {d e : ℕ} {X G : Type*} [Group G] {V : Vars X} {f : X → ℚ} {g : X → ℤ}
  {s t a b : ℕ} {i j : Fin d} {x y : Vec d} {m : Scheme G d}

theorem power_up (h : 2 ≤ a) (p : e ≤ t) : a^e ≤ a^t :=
  Nat.pow_le_pow_right (by omega) p

theorem self_power (h : 2 ≤ a) (p : 0 < e) : a ≤ a^e := by
  simpa only [pow_one] using power_up h (show 1 ≤ e from p)

theorem power_sum (h : 2 ≤ a) : a^s + a^t ≤ a^(max s t + 1) := by
  rw [pow_succ]
  exact (Nat.add_le_add (power_up h (le_max_left s t)) (power_up h (le_max_right s t))).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem Form.bound (p : Form V f) : ∃ e : ℕ, ∀ s : ℕ, 2 ≤ s →
    ∀ x : X, (∀ u ∈ V, |u x| ≤ s) → |f x| ≤ (↑(s^e) : ℚ) := by
  induction p with
  | var h => exact ⟨1,fun s _ x u => by rw [pow_one]; exact u _ h⟩
  | const r =>
    obtain ⟨k,b⟩ := exists_nat_ge |r|
    obtain ⟨e,u⟩ := Controlled.const k
    exact ⟨e,fun s h _ _ => b.trans (Nat.cast_le.mpr (u s h))⟩
  | add _ _ a b =>
    obtain ⟨j,u⟩ := a
    obtain ⟨k,v⟩ := b
    refine ⟨max j k+1,fun s hs x w => (abs_add_le _ _).trans ?_⟩
    refine (add_le_add (u s hs x w) (v s hs x w)).trans ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (power_sum hs)
  | mul _ _ a b =>
    obtain ⟨j,u⟩ := a
    obtain ⟨k,v⟩ := b
    refine ⟨j+k,fun s hs x w => ?_⟩
    rw [abs_mul,pow_add,Nat.cast_mul]
    exact mul_le_mul (u s hs x w) (v s hs x w) (abs_nonneg _) (Nat.cast_nonneg _)

theorem ratAbs (x : ℤ) : |(x : ℚ)| = (x.natAbs : ℚ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem Integral.bound (p : Integral V g) : ∃ e : ℕ, ∀ s : ℕ, 2 ≤ s →
    ∀ x : X, (∀ u ∈ V, |u x| ≤ s) → (g x).natAbs ≤ s^e := by
  obtain ⟨e,h⟩ := Form.bound p
  refine ⟨e,fun s hs x w => Nat.cast_le (α := ℚ) |>.mp ?_⟩
  rw [← ratAbs]
  exact h s hs x w

def Size (a : ℕ) (x : Vec d) := ∀ i, (x i).natAbs ≤ a
def PriorSize (a : ℕ) (i : Fin d) (x : Vec d) := ∀ j < i, (x j).natAbs ≤ a

theorem Size.mono (h : Size a x) (p : a ≤ b) : Size b x := fun i => (h i).trans p
theorem Size.prior (h : Size a x) (i : Fin d) : PriorSize a i x := fun j _ => h j
theorem Size.zero (a : ℕ) : Size a (0 : Vec d) := fun _ => Nat.zero_le _

theorem PriorSize.mono (h : PriorSize a i x) (p : a ≤ b) : PriorSize b i x :=
  fun j e => (h j e).trans p
theorem PriorSize.prev (h : PriorSize a i x) (p : j ≤ i) : PriorSize a j x :=
  fun k u => h k (u.trans_le p)
theorem PriorSize.zero (a : ℕ) (i : Fin d) : PriorSize a i (0 : Vec d) :=
  (Size.zero _).prior _

theorem Regular.bound {r : Vec d → Vec e} (p : Regular (Box.axes d) r) :
    ∃ k : ℕ, ∀ s : ℕ, 2 ≤ s → ∀ x, Size s x → Size (s^k) (r x) := by
  choose k b using fun i => (p i).bound
  obtain ⟨m,h⟩ := (finite_range k).bddAbove
  refine ⟨m,fun s hs x hx i => le_trans (b i s hs x ?_) (power_up hs (h (mem_range_self i)))⟩
  rintro _ ⟨j,rfl⟩
  dsimp only
  rw [ratAbs]
  exact Nat.cast_le.mpr (hx j)

structure Estimate (m : Scheme G d) (e : ℕ) : Prop where
  pos : 0 < e
  mult : ∀ {a}, 2 ≤ a → ∀ {i x y}, PriorSize a i x → PriorSize a i y →
    (m.mult x y i - x i - y i).natAbs ≤ a^e
  power : ∀ {a}, 2 ≤ a → ∀ {i x} {n : ℤ}, PriorSize a i x → n.natAbs ≤ a →
    (m.power n x i - n*x i).natAbs ≤ a^e

theorem estimate (m : Scheme G d) : ∃ e, Estimate m e := by
  choose p u using fun i => (m.law i).bound
  choose q v using fun i => (m.lawPower i).bound
  obtain ⟨k,h⟩ := (finite_range p).bddAbove
  obtain ⟨l,w⟩ := (finite_range q).bddAbove
  refine ⟨k+l+1,⟨Nat.succ_pos _,?_,?_⟩⟩
  · intro a ha i x y hx hy
    have b : p i ≤ k := h (mem_range_self i)
    refine (u i a ha (x,y) ?_).trans (power_up ha (by omega))
    rintro _ (⟨j,s,rfl⟩|⟨j,s,rfl⟩)
    · dsimp only
      rw [ratAbs]
      exact Nat.cast_le.mpr (hx j s)
    dsimp only
    rw [ratAbs]
    exact Nat.cast_le.mpr (hy j s)
  intro a ha i x n hx hn
  have b : q i ≤ l := w (mem_range_self i)
  refine (v i a ha (n,x) ?_).trans (power_up ha (by omega))
  rintro _ (rfl|⟨_,⟨j,s,rfl⟩,rfl⟩)
  · dsimp only
    rw [ratAbs]
    exact Nat.cast_le.mpr hn
  dsimp only
  rw [ratAbs]
  exact Nat.cast_le.mpr (hx j s)

def ball (m : Scheme G d) (s : ℕ) := m.eval '' {x | Size s x}

theorem ball_mono (le : a ≤ b) : ball m a ⊆ ball m b := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,Size.mono h le,rfl⟩

theorem Scheme.ball_of_fin {T : Set G} (m : Scheme G d) (f : T.Finite)
    (h : T ⊆ (m.image : Set G)) : ∃ s, T ⊆ ball m s := by
  induction T,f using Set.Finite.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert g T _ _ ih =>
    obtain ⟨s,u⟩ := ih ((subset_insert _ _).trans h)
    obtain ⟨x,rfl⟩ := h (mem_insert _ _)
    obtain ⟨k,b⟩ := (finite_range fun i => (x i).natAbs).bddAbove
    exact ⟨max s k,insert_subset ⟨x,fun i => (show (x i).natAbs ≤ k from b
      (mem_range_self i)).trans (le_max_right _ _),rfl⟩ (u.trans (ball_mono (le_max_left _ _)))⟩

inductive Built (m : Scheme G d) (s : ℕ) : ℕ → Vec d → Prop
  | zero : Built m s 0 0
  | next {n : ℕ} {x y : Vec d} (u : Built m s n x) (p : Size s y) :
      Built m s (n+1) (m.mult x y)

theorem liftWord {n : ℕ} {g : G} (v : g ∈ (ball m s)^n) :
    ∃ x, Built m s n x ∧ m.eval x = g := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero] at v
    exact ⟨0,.zero,m.unit.trans (mem_one.mp v).symm⟩
  | succ n ih =>
    rw [pow_succ] at v
    obtain ⟨u,h,w,⟨y,b,rfl⟩,rfl⟩ := mem_mul.mp v
    obtain ⟨x,r,rfl⟩ := ih h
    exact ⟨_,r.next b,m.product x y⟩

namespace Estimate
variable (h : Estimate m e) {n : ℕ}
include h

theorem absMult (ha : 2 ≤ a) (p : PriorSize a i x) (r : PriorSize a i y) :
    (m.mult x y i).natAbs ≤ (x i).natAbs + (y i).natAbs + a^e := by
  have v := h.mult ha p r
  omega

theorem absPower {n : ℤ} (ha : 2 ≤ a) (p : PriorSize a i x) (r : n.natAbs ≤ a) :
    (m.power n x i).natAbs ≤ n.natAbs * (x i).natAbs + a^e := by
  rw [← Int.natAbs_mul]
  have v := h.power ha p r
  omega

theorem prefixBound (k : ℕ) : ∃ l : ℕ, 0 < l ∧ ∀ {s}, 2 ≤ s →
    ∀ {n}, n ≤ s → ∀ {x}, Built m s n x → ∀ i : Fin d, i.val < k → (x i).natAbs ≤ s^l := by
  induction k with
  | zero => exact ⟨1,by decide,fun {_} _ {_} _ {_} _ _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ k ih =>
    obtain ⟨l,p,b⟩ := ih
    obtain ⟨j,t⟩ := Controlled.id.mul (Controlled.id.add ((Controlled.id.power l).power e))
    refine ⟨j+1,Nat.succ_pos _,?_⟩
    intro s hs n hn x v i hi
    have sl := self_power hs p
    refine le_trans (b := n * (s+(s^l)^e)) ?_ ((Nat.mul_le_mul_right _ hn).trans
      ((t s hs).trans (power_up hs (Nat.le_succ _))))
    induction v with
    | zero => simp
    | @next n x y u r ih =>
      have nn : n ≤ s := by omega
      have a := h.absMult (hs.trans sl) (i := i) (x := x) (y := y)
        (fun j pj => b hs nn u j (lt_of_lt_of_le pj (Nat.le_of_lt_succ hi)))
        ((r.mono sl).prior _)
      rw [Nat.succ_mul]
      exact a.trans (by have := ih nn; have := r i; omega)

theorem wordRate : ∃ k : ℕ, ∀ {s}, 2 ≤ s → ∀ {n}, n ≤ s → (ball m s)^n ⊆ ball m (s^k) := by
  obtain ⟨k,_,v⟩ := h.prefixBound d
  refine ⟨k,?_⟩
  intro s hs n hn g hg
  obtain ⟨x,b,rfl⟩ := liftWord hg
  exact ⟨x,fun i => v hs hn b i i.isLt,rfl⟩

theorem multRate (ha : 2 ≤ a) (p : PriorSize a i x) (q : PriorSize a i y) :
    PriorSize (a+a+a^e) i (m.mult x y) := fun j l =>
  (h.absMult ha (p.prev l.le) (q.prev l.le)).trans
    (Nat.add_le_add_right (Nat.add_le_add (p j l) (q j l)) _)

theorem powerRate {n : ℤ} (ha : 2 ≤ a) (p : PriorSize a i x) (q : n.natAbs ≤ a) :
    PriorSize (a*a+a^e) i (m.power n x) := fun j l =>
  (h.absPower ha (p.prev l.le) q).trans
    (Nat.add_le_add_right (Nat.mul_le_mul q (p j l)) _)

end Estimate
end Weiss.Box
