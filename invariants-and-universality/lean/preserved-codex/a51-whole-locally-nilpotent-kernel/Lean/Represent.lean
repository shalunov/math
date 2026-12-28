module

public import Packing

/-!
A chart at a center satisfying the finite stabilizer test. It is enough
to use an arbitrary reduced representative for each point, with a
uniform prefix bound and a separate total bound.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {d s b k e a t : ℕ} {m : Scheme G d} {r : Table d}
  {A R : Width d} {x y : Vec d} {i : Fin d} {o : X}

structure Window (s t : ℕ) (A R : Width d) : Prop where
  two : 2 ≤ s
  le : s ≤ t
  low : ∀ i, s ≤ A i
  wide : A ≤ R
  high : ∀ i, R i ≤ t
  current : ∀ i, Through A i (A i)
  earlier : ∀ i, Past R i (A i)

theorem Window.pos (v : Window s t A R) (i) : 2 ≤ A i := v.two.trans (v.low i)
theorem Window.top (v : Window s t A R) : 2 ≤ t := v.two.trans v.le

structure Comparison (m : Scheme G d) (o : X) (s b k : ℕ) (r : Table d) : Prop where
  starts : Starts r
  short : Short s r
  fixes : ∀ j, m.eval (r j) ∈ MulAction.stabilizer G o
  compare : ∀ x y : Vec d, Size b x → Size b y → m.eval x • o = m.eval y • o → Reduced r y →
    ∀ i, r i i = 0 → ∀ a : ℕ, 2 ≤ a → s ≤ a → PriorSize a i x →
      (y i - x i).natAbs ≤ a^k

theorem Scheme.compare (m : Scheme G d) (X : Type*) [MulAction G X] :
    ∃ k : ℕ, 0 < k ∧ ∀ (o : X) (s b : ℕ), 2 ≤ b → s ≤ b →
      o ∈ good m s (b^k) → ∃ r, Comparison m o s b k r := by
  obtain ⟨_,h⟩ := estimate m
  obtain ⟨k,p,v⟩ := h.comparison
  refine ⟨k,p,?_⟩
  intro o s b hb sb g
  obtain ⟨r,w⟩ := Gap.basis g
  refine ⟨r,w.starts,w.short,w.fixes,?_⟩
  intro x y sx sy eq
  have fix : m.eval (diff m x y) ∈ MulAction.stabilizer G o := by
    rw [MulAction.mem_stabilizer_iff,diff_eval,mul_smul,← eq,inv_smul_smul]
  exact v _ hb _ _ _ sb w x y sx sy fix

def Prior (A : Width d) (e : ℕ) (x : Vec d) :=
  ∀ i, PriorSize ((A i)^e) i x

structure Reps (m : Scheme G d) (o : X) (r : Table d) (A R : Width d)
    (t e : ℕ) (g : X → Vec d) : Prop where
  val : ∀ x ∈ Patch (rect m R) o, m.eval (g x) • o = x
  red : ∀ x ∈ Patch (rect m R) o, Reduced r (g x)
  size : ∀ x ∈ Patch (rect m R) o, Size (t^e) (g x)
  prior : ∀ x ∈ Patch (rect m R) o, Prior A e (g x)

theorem Estimate.trimEarlier (h : Estimate m e) :
    ∃ k : ℕ, 0 < k ∧ ∀ a : ℕ, 2 ≤ a → ∀ r : Table d, Short a r → Starts r →
      ∀ x : Vec d, (Size a x → Size (a^k) (trim m r x)) ∧
        ∀ i, PriorSize a i x → PriorSize (a^k) i (trim m r x) := by
  obtain ⟨k,p,w⟩ := h.trimCost
  refine ⟨k+1,Nat.succ_pos _,fun a ha r hr h₀ x => ?_⟩
  obtain ⟨u,v⟩ := w _ ha _ hr h₀ x
  have l := self_power ha p
  have b : a^k + a^k ≤ a^(k+1) := by simpa only [max_self] using power_sum (s := k) (t := k) ha
  refine ⟨fun t => (u t).mono (by omega),?_⟩
  intro i lo j e
  by_cases z : r j j = 0
  · have a₁ := v j (lo.prev e.le) z
    have a₂ := lo j e
    omega
  exact ((reduced m h₀ x _ z).trans (hr _ _)).trans (by omega)

theorem Scheme.reps (m : Scheme G d) (X : Type*) [MulAction G X] :
    ∃ e : ℕ, 0 < e ∧ ∀ {s t A R}, Window s t A R →
      ∀ {o : X} {b k : ℕ} {r}, Comparison m o s b k r → ∃ g, Reps m o r A R t e g := by
  obtain ⟨l,hl,w⟩ := m.light 2
  obtain ⟨_,h⟩ := estimate m
  obtain ⟨j,hj,u⟩ := h.trimEarlier
  refine ⟨l*j,Nat.mul_pos hl hj,?_⟩
  intro s t A R v o b k r c
  have each (x : X) (hx : x ∈ Patch (rect m R) o) :
      ∃ z : Vec d, m.eval z • o = x ∧ Reduced r z ∧ Size (t^(l*j)) z ∧ Prior A (l*j) z := by
    obtain ⟨g,hg,rfl⟩ := hx
    obtain ⟨x,rfl,q⟩ := w _ _ hg
    have up := self_power v.top hl
    have high := u _ (v.top.trans up) r (fun i => (c.short i).mono (v.le.trans up)) c.starts x
    refine ⟨trim m r x,trim_eq c.fixes _,reduced _ c.starts _,?_,?_⟩
    · rw [pow_mul]
      exact high.1 (q.global v.top v.high)
    intro i
    have low := self_power (v.pos i) hl
    rw [pow_mul]
    exact (u _ ((v.pos i).trans low) r (fun j => (c.short j).mono ((v.low i).trans low))
      c.starts x).2 i (q.prior (v.pos i) (v.earlier i))
  choose! g a p u r using each
  exact ⟨g,a,p,u,r⟩
