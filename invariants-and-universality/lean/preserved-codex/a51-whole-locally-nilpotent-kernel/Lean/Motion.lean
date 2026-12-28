module

public import Represent

/-!
Discretization inside a single patch. Short steps of an assigned
representative can be compared against *any* reduced representative
of the new point of bounded total size. Conversely nearby sites of
two assigned representatives give a short group displacement.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {d s b k e a t n : ℕ} {m : Scheme G d} {r : Table d}
  {A R : Width d} {x y : Vec d} {i : Fin d} {o : X}

def scale (A : Width d) (n : ℕ) : Width d := fun i => (A i)^n

theorem Window.positive (v : Window s t A R) (n) (i) : 0 < scale A n i :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (v.pos i)) _

theorem Estimate.sizeMult (h : Estimate m e) (ha : 2 ≤ a) (p : Size a x) (q : Size a y) :
    Size (a+a+a^e) (m.mult x y) := fun i =>
  (h.absMult ha (p.prior i) (q.prior i)).trans
    (Nat.add_le_add_right (Nat.add_le_add (p i) (q i)) _)

theorem Scheme.motion (m : Scheme G d) (X : Type*) [MulAction G X] (e k : ℕ) :
    ∃ n u : ℕ, e ≤ u ∧ ∀ {s t A R}, Window s t A R →
      ∀ {o : X} {b r g}, Comparison m o s b k r → t^u ≤ b → Reps m o r A R t e g →
      ∀ x ∈ Patch (rect m R) o, ∀ y, Size b y → Reduced r y →
        Step (rect m A ^ 11) x (m.eval y • o) →
        Near 1 (site (scale A n) (g x)) (site (scale A n) y) := by
  obtain ⟨l,pl,f⟩ := m.light 11
  obtain ⟨h,w⟩ := estimate m
  let j := max l e
  have lj : l ≤ j := le_max_left _ _
  have ej : e ≤ j := le_max_right _ _
  let N (a : ℕ) := a^j+a^j+(a^j)^h
  have rate : Controlled N :=
    ((Controlled.id.power j).add (Controlled.id.power j)).add ((Controlled.id.power j).power h)
  obtain ⟨u,hu⟩ := (show Controlled N from rate)
  obtain ⟨n,hn⟩ := rate.add (rate.power k)
  refine ⟨n,max e u,le_max_left _ _,?_⟩
  intro s t A R v o b r g c ub p x hx y hy ry step
  obtain ⟨z,hz,eq⟩ := step
  obtain ⟨z,rfl,q⟩ := f _ _ hz
  have eq' : m.eval (m.mult z (g x)) • o = m.eval y • o := by
    rw [m.product,mul_smul,p.val x hx,eq]
  have two (a : ℕ) (ha : 2 ≤ a) := ha.trans (self_power ha (pl.trans_le lj))
  have sz := (q.global v.top (fun i => (v.wide i).trans (v.high i))).mono (power_up v.top lj)
  have sg := (p.size x hx).mono (power_up v.top ej)
  have sm := (w.sizeMult (two t v.top) sz sg).mono
    ((hu t v.top).trans ((power_up v.top (le_max_right _ _)).trans ub))
  apply nearSite (v.positive _)
  intro i
  have vp := v.pos i
  have sq := v.low i
  have up : N (A i)+(N (A i))^k ≤ scale A n i := hn _ vp
  have base := two _ vp
  have low := self_power vp (pl.trans_le lj)
  by_cases aux : r i i = 0
  · have vz := (q.prior vp (v.current i).past).mono (power_up vp lj)
    have vg := (p.prior x hx i).mono (power_up vp ej)
    have a₁ := w.mult base vz vg
    have a₂ := (q i _ vp (v.current i)).trans (power_up vp lj)
    have a₃ := c.compare _ _ sm hy eq' ry i aux (N (A i))
      (by unfold N; omega) (by unfold N; omega) (w.multRate base vz vg)
    unfold N at up a₃
    omega
  have a₁ := (ry i aux).trans (c.short i i)
  have a₂ := (p.red x hx i aux).trans (c.short i i)
  unfold N at up
  omega

theorem reverseSum {x y r p : ℤ} {a b c : ℕ}
    (h : (x-y).natAbs ≤ a) (j : (r- -x).natAbs ≤ b)
    (k : (p-y-r).natAbs ≤ c) : p.natAbs ≤ a + (b+c) := by omega

theorem Scheme.returnStep (m : Scheme G d) (X : Type*) [MulAction G X] (e n c : ℕ) :
    ∃ l : ℕ, ∀ {s t A R}, Window s t A R →
      ∀ {o : X} {r g}, Reps m o r A R t e g → ∀ U : Width d, scale A l ≤ U →
      ∀ x ∈ Patch (rect m R) o, ∀ y ∈ Patch (rect m R) o,
        Near (s*s^(c+2)) (site (scale A n) (g x)) (site (scale A n) (g y)) →
        Step (rect m U) x y := by
  obtain ⟨h,w⟩ := estimate m
  let P (a : ℕ) := a+a^e
  let M (a : ℕ) := P a*P a + (P a)^h
  have p : Controlled P := Controlled.id.add (Controlled.id.power _)
  have r : Controlled M := (p.mul p).add (p.power h)
  obtain ⟨l,b⟩ := (((Controlled.id.mul (Controlled.id.power (c+2))).add (.const 1)).mul
    (Controlled.id.power n)).add ((p.power h).add (r.power h))
  refine ⟨l,?_⟩
  intro s t A R v o R' g a U su x hx y hy close
  let z := m.mult (g y) (m.power (-1) (g x))
  refine ⟨m.eval z,fitMem m ?_,?_⟩
  · intro i
    apply le_trans _ (su i)
    have two := v.pos i
    have lo := v.low i
    have pt : 2 ≤ P (A i) := by unfold P; omega
    have high : P (A i) ≤ M (A i) := by
      unfold M
      exact le_add_right (Nat.le_mul_of_pos_right _ (by omega))
    have l₁ := (a.prior x hx i).mono (Nat.le_add_left _ (A i))
    have l₂ := (a.prior y hy i).mono (Nat.le_add_left _ (A i))
    have neg : (-1:ℤ).natAbs ≤ P (A i) := by omega
    have e₁ := w.power pt l₁ neg
    rw [neg_one_mul] at e₁
    have e₂ := w.mult (pt.trans high) (l₂.mono high) (w.powerRate pt l₁ neg)
    have near := fromSite (v.positive n i) (close i)
    have cmp := near.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul lo (Nat.pow_le_pow_left lo _)) _))
    have up : (A i * (A i)^(c+2)+1)*scale A n i +
        ((P (A i))^h+(M (A i))^h) ≤ scale A l i := b _ two
    exact (reverseSum cmp e₁ e₂).trans up
  · unfold z
    rw [m.product,m.powers,zpow_neg_one,mul_smul,inv_smul_eq_iff.mpr (a.val x hx).symm,a.val y hy]

end Weiss.Box
