module

public import Dynamics

/-!
Surjective triangular coordinates. The set of coordinate words has
polynomial multiplication and powering, with exact evaluation in G.
Different vectors may evaluate to the same element. No freeness of
the action or ambient torsion-free hypothesis is needed.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d e : ℕ} {G X : Type*} [Group G] {a b : G} {V : Vars X}
  {x y : Vec d} {z w : X → Vec d} {i j : Fin d}

structure Scheme (G : Type*) [Group G] (d : ℕ) where
  eval : Vec d → G
  unit : eval 0 = 1
  mult : Vec d → Vec d → Vec d
  left : ∀ x, mult 0 x = x
  right : ∀ x, mult x 0 = x
  product : ∀ x y, eval (mult x y) = eval x * eval y
  law : ∀ i, Integral (paired i) (fun p => mult p.1 p.2 i - p.1 i - p.2 i)

def UpperMap (f : Vec d → Vec d) :=
  (f 0 = 0) ∧ ∀ i, Integral (lower i) (fun x => f x i - x i)

namespace UpperMap
variable {f : Vec d → Vec d}

theorem leading (u : UpperMap f) (p : Before i x 0) : f x i = x i := by
  have a := (u.2 i).earlier p
  rw [u.1,sub_self] at a
  exact sub_eq_zero.mp a

theorem inj (u : UpperMap f) : Function.Injective f := by
  intro x y eq
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := (u.2 i).earlier (x := x) (y := y) ih
    rw [eq] at h
    omega

theorem regular (u : UpperMap f) (h : Regular V z) : Regular V (fun x => f (z x)) :=
  fun i => (((u.2 i).onLower (z := z) (fun j _ => h j)).add (h i)).congr fun _ => sub_add_cancel _ _

theorem iterate (u : UpperMap f) :
    ∃ w : ℤ → Vec d → Vec d, (∀ n, w n 0 = 0) ∧
    (∀ i, Integral (time (lower i)) (fun p => w p.1 p.2 i - p.2 i)) ∧
    (∀ x, w 0 x = x) ∧ ∀ n x, w (n+1) x = f (w n x) := by
  obtain ⟨w,p,b,h⟩ := Box.iterate (d := d) id (fun _ => 0) (fun _ y => f y)
    (fun _ _ v => Integral.coord v) (fun _ _ _ => .const 0)
    (fun i => ((u.2 i).onLower (z := Prod.snd)
      (fun _ h => Integral.pairRight h)).congr fun _ => (sub_zero _).symm)
  refine ⟨w,?_,fun i => (p i).congr fun _ => by simp,b,h⟩
  intro n
  induction n using Int.induction_on with
  | zero => exact b _
  | succ n ih => rw [h,ih,u.1]
  | pred n ih =>
    apply u.inj
    rw [← h,sub_add_cancel,ih,u.1]

end UpperMap

namespace Scheme
variable (m : Scheme G d)

def Conjugates (a : G) := ∃ f, UpperMap f ∧ ∀ x, m.eval (f x) = conjBy (m.eval x) a

theorem lead (p : Before i y 0) : m.mult x y i = x i + y i := by
  have t := (m.law i).samePair (x := x) (y := x) (fun _ _ => rfl) p
  rw [m.right] at t
  simp only [Pi.zero_apply] at t
  omega

theorem mulReg (p : Regular V z) (q : Regular V w) :
    Regular V (fun x => m.mult (z x) (w x)) := by
  intro i
  have a := (m.law i).onPair (z := z) (u := w) (fun j _ => p j) (fun j _ => q j)
  exact ((a.add (q i)).add (p i)).congr fun _ => by dsimp only; ring

theorem powerExists :
    ∃ p : ℤ → Vec d → Vec d, (∀ i, Integral (time (lower i))
      (fun v => p v.1 v.2 i - v.1*v.2 i)) ∧ (∀ n, p n 0 = 0) ∧
      (∀ n x, m.eval (p n x) = m.eval x ^ n) ∧ ∀ x, p 0 x = 0 := by
  obtain ⟨w,p,b,h⟩ := Box.iterate (d := d) (fun _ => 0) id m.mult
    (fun _ _ _ => .const 0) (fun _ _ v => Integral.coord v)
    (fun i => (m.law i).congr fun _ => by dsimp; ring)
  refine ⟨w,fun i => (p i).congr fun _ => by simp,?_,?_,b⟩
  · intro n
    induction n using Int.induction_on with
    | zero => exact b _
    | succ n ih => rw [h,ih,m.left]
    | pred n ih => simpa only [h,m.left] using (show w (-(n:ℤ)-1+1) 0 = 0 by rwa [sub_add_cancel])
  intro n x
  induction n using Int.induction_on with
  | zero => rw [b,m.unit,zpow_zero]
  | succ n ih => rw [h,m.product,ih,zpow_add,zpow_one]; exact (Commute.self_zpow _ _).eq
  | pred n ih =>
    apply mul_left_cancel (a := m.eval x)
    rw [← m.product,← h,sub_add_cancel,ih]
    exact (congrArg (fun j : ℤ => m.eval x ^ j)
      (show -(n:ℤ) = 1 + (-(n:ℤ)-1) by omega)).trans (by rw [zpow_add,zpow_one])

def power := m.powerExists.choose

theorem lawPower (i : Fin d) :
    Integral (time (lower i)) (fun v => m.power v.1 v.2 i - v.1*v.2 i) :=
  m.powerExists.choose_spec.1 i

theorem zeroPower (n : ℤ) : m.power n 0 = 0 := m.powerExists.choose_spec.2.1 n

theorem powers (n : ℤ) (x : Vec d) : m.eval (m.power n x) = m.eval x ^ n :=
  m.powerExists.choose_spec.2.2.1 n x

theorem powZero (x : Vec d) : m.power 0 x = 0 := m.powerExists.choose_spec.2.2.2 x

theorem powLead (p : Before i x 0) (n : ℤ) : m.power n x i = n*x i := by
  have a := (m.lawPower i).sameTime p n
  rw [m.zeroPower] at a
  simp only [Pi.zero_apply,mul_zero,sub_zero] at a
  exact sub_eq_zero.mp a

theorem powReg {n : X → ℤ} (p : Integral V n) (q : Regular V z) :
    Regular V (fun x => m.power (n x) (z x)) := by
  intro i
  have a := (m.lawPower i).onTime (z := z) p (fun j _ => q j)
  exact (a.add (p.mul (q i))).congr fun _ => sub_add_cancel _ _

def image : Subgroup G where
  carrier := range m.eval
  one_mem' := ⟨_,m.unit⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,m.product x y⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(m.powers (-1) x).trans (zpow_neg_one _)⟩

theorem evalMem (x : Vec d) : m.eval x ∈ m.image := ⟨x,rfl⟩

end Scheme
end Weiss.Box
