module

public import Pivots

/-!
A scale with no new leading indices. Cancellation at the smaller pivots
forces a comparison of bounded representatives, using only earlier
coordinates in the comparison bound. The second representative needs
to have small pivot residues. There is no global choice of normal form.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set

variable {d e : ℕ} {G X : Type*} [Group G] {i j : Fin d}
  {m : Scheme G d} {x y : Vec d} {s a b t : ℕ} {K : Subgroup G} {r : Table d}

def Flag (m : Scheme G d) (K : Subgroup G) (b : ℕ) (i : Fin d) :=
  ∃ x : Vec d, Size b x ∧ Before i x 0 ∧ m.eval x ∈ K ∧ x i ≠ 0

def Gap (m : Scheme G d) (K : Subgroup G) (s b : ℕ) :=
  ∀ i, Flag m K b i → Flag m K s i

structure Basis (m : Scheme G d) (K : Subgroup G) (s b : ℕ) (r : Table d) : Prop where
  starts : Starts r
  fixes : ∀ j, m.eval (r j) ∈ K
  short : Short s r
  detect : ∀ j, Flag m K b j → r j j ≠ 0

theorem Flag.weaken (p : Flag m K a i) (h : a ≤ b) : Flag m K b i := by
  obtain ⟨x,u,v,w,q⟩ := p
  exact ⟨x,u.mono h,v,w,q⟩

theorem Gap.basis (g : Gap m K s b) : ∃ r, Basis m K s b r := by
  have ex (i) : ∃ x : Vec d, Size s x ∧ Before i x 0 ∧ m.eval x ∈ K ∧
      (Flag m K b i → x i ≠ 0) := by
    by_cases u : Flag m K b i
    · obtain ⟨x,v,w,p,n⟩ := g _ u
      exact ⟨x,v,w,p,fun _ => n⟩
    exact ⟨0,.zero _,fun _ _ => rfl,by rw [m.unit]; exact K.one_mem,fun e => (u e).elim⟩
  choose r h p u v using ex
  exact ⟨r,p,u,h,v⟩

theorem Basis.restrict (p : Basis m K s b r) (st : s ≤ t) (ab : a ≤ b) :
    Basis m K t a r :=
  ⟨p.starts,p.fixes,fun j => (p.short j).mono st,fun j f => p.detect j (f.weaken ab)⟩

theorem killed (p : Basis m K s b r) (hx : m.eval x ∈ K)
    (sz : ∀ k ≤ d, Size b (run m r true x k)) (n : ℕ) (l : n ≤ d) :
    ∀ j : Fin d, j.val < n → run m r true x n j = 0 := by
  induction n with
  | zero => exact fun _ v => (Nat.not_lt_zero _ v).elim
  | succ n ih =>
    let i : Fin d := ⟨n,l⟩
    have h : Before i (run m r true x n) 0 := fun j e => ih (by omega) j e
    have v (u : r i i = 0) : run m r true x n i = 0 := by
      by_contra fail
      exact p.detect i ⟨_,sz n (by omega),h,run_mem p.fixes hx n,fail⟩ u
    intro j e
    rw [show n+1 = i.val+1 from rfl,run_next]
    exact atKill p.starts h v _ (Nat.le_of_lt_succ e)

namespace Estimate

variable (h : Estimate m e)
include h

theorem fixedBound : ∃ k : ℕ, 0 < k ∧ ∀ b : ℕ, 2 ≤ b →
    ∀ (K : Subgroup G) (r : Table d) (s : ℕ), s ≤ b → Basis m K s (b^k) r →
    ∀ x : Vec d, Size b x → m.eval x ∈ K → ∀ i, r i i = 0 →
      ∀ a : ℕ, 2 ≤ a → s ≤ a → PriorSize a i x → (x i).natAbs ≤ a^k := by
  obtain ⟨k,hk,v⟩ := h.runCost d
  refine ⟨k,hk,?_⟩
  intro b hb K r s sb p x sz fx i nil a ha sa lo
  have w (l : ℕ) (u : l ≤ d) : Size (b^k) (run m r true x l) :=
    (v b hb r (fun j => (p.short j).mono sb) true x l u).1 sz
  have z : run m r true x i.val i = 0 := by
    by_contra fail
    exact p.detect i ⟨_,w _ i.isLt.le,killed p fx w _ i.isLt.le,
      run_mem p.fixes fx _,fail⟩ nil
  have t := ((v a ha r (fun j => (p.short j).mono sa) true x i.val i.isLt.le).2
    i le_rfl lo).2.compare
  rwa [z,Int.natAbs_zero,zero_add] at t

end Estimate

def diff (m : Scheme G d) (x y : Vec d) := m.mult (m.power (-1) x) y

theorem diff_eval (m : Scheme G d) (x y : Vec d) :
    m.eval (diff m x y) = (m.eval x)⁻¹ * m.eval y := by
  rw [diff,m.product,m.powers,zpow_neg_one]

namespace Estimate

variable (h : Estimate m e)
include h

theorem diffBound : ∃ k : ℕ, 0 < k ∧ ∀ a : ℕ, 2 ≤ a →
    ∀ (x y : Vec d) (i : Fin d), PriorSize a i x → PriorSize a i y →
      (diff m x y i - (y i - x i)).natAbs ≤ a^k ∧
      ((x i).natAbs ≤ a → (y i).natAbs ≤ a → (diff m x y i).natAbs ≤ a^k) := by
  have p := Controlled.id.power e
  obtain ⟨k,w⟩ := (((Controlled.id.add .id).add p).add ((Controlled.id.add p).power e))
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro a ha x y i u v
  have t : a+a+a^e+(a+a^e)^e ≤ a^(k+1) := (w a ha).trans (power_up ha (Nat.le_succ _))
  have le : (-1:ℤ).natAbs ≤ a := by omega
  have z : PriorSize (a+a^e) i (m.power (-1) x) := by
    intro j ji
    have g := h.absPower ha (u.prev ji.le) le
    rw [Int.natAbs_neg,Int.natAbs_one,one_mul] at g
    exact g.trans (Nat.add_le_add_right (u j ji) _)
  have e₁ := h.power ha u le
  rw [neg_one_mul] at e₁
  have e₂ := h.mult (ha.trans (Nat.le_add_right _ _)) z (v.mono (Nat.le_add_right _ _))
  unfold diff
  constructor
  · omega
  intro _ _
  omega

theorem compareBoth : ∃ k : ℕ, 0 < k ∧ ∀ b : ℕ, 2 ≤ b →
    ∀ (K : Subgroup G) (r : Table d) (s : ℕ), s ≤ b → Basis m K s (b^k) r →
    ∀ x y : Vec d, Size b x → Size b y → m.eval (diff m x y) ∈ K →
    ∀ i, r i i = 0 → ∀ a : ℕ, 2 ≤ a → s ≤ a → PriorSize a i x → PriorSize a i y →
      (y i - x i).natAbs ≤ a^k := by
  obtain ⟨l,hl,f⟩ := h.fixedBound
  obtain ⟨j,hj,g⟩ := h.diffBound
  let k := max (j*l) j + 1
  refine ⟨k,Nat.succ_pos _,?_⟩
  intro b hb K r s sb p x y sx sy mem i nil a ha sa px py
  have size (t) (ht : 2 ≤ t) (u v : Vec d) (i : Fin d) (su : PriorSize t i u)
      (sv : PriorSize t i v) : PriorSize (t^j) i (diff m u v) :=
    fun l e => (g _ ht _ _ _ (su.prev e.le) (sv.prev e.le)).2 (su l e) (sv l e)
  have d₁ : Size (b^j) (diff m x y) :=
    fun i => (g _ hb _ _ _ (sx.prior _) (sy.prior _)).2 (sx i) (sy i)
  have ba := self_power hb hj
  have aa := self_power ha hj
  have sub : (b^j)^l ≤ b^k := by
    rw [← pow_mul]
    exact power_up hb ((le_max_left _ _).trans (Nat.le_succ _))
  have u := f _ (hb.trans ba) K r s (sb.trans ba) (p.restrict le_rfl sub) _ d₁ mem i nil
    _ (ha.trans aa) (sa.trans aa) (size _ ha x y i px py)
  rw [← pow_mul] at u
  have v := (g _ ha x y i px py).1
  have e : a^(j*l) + a^j ≤ a^k := power_sum ha
  omega

theorem comparison : ∃ k : ℕ, 0 < k ∧ ∀ b : ℕ, 2 ≤ b →
    ∀ (K : Subgroup G) (r : Table d) (s : ℕ), s ≤ b → Basis m K s (b^k) r →
    ∀ x y : Vec d, Size b x → Size b y → m.eval (diff m x y) ∈ K → Reduced r y →
    ∀ i, r i i = 0 → ∀ a : ℕ, 2 ≤ a → s ≤ a → PriorSize a i x →
      (y i - x i).natAbs ≤ a^k := by
  obtain ⟨c,hc,w⟩ := h.compareBoth
  have ex (n : ℕ) : ∃ l : ℕ, 0 < l ∧ ∀ b : ℕ, 2 ≤ b →
      ∀ (K : Subgroup G) (r : Table d) (s : ℕ), s ≤ b → Basis m K s (b^c) r →
      ∀ x y : Vec d, Size b x → Size b y → m.eval (diff m x y) ∈ K → Reduced r y →
      ∀ a : ℕ, 2 ≤ a → s ≤ a → ∀ i : Fin d, i.val ≤ n → PriorSize a i x →
        PriorSize (a^l) i y := by
    induction n with
    | zero =>
      exact ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj => by omega⟩
    | succ n ih =>
      obtain ⟨l,hl,v⟩ := ih
      obtain ⟨j,u⟩ := Controlled.id.add ((Controlled.id.power l).power c)
      refine ⟨j+1,Nat.succ_pos _,?_⟩
      intro b hb K r s sb p x y sx sy mem red a ha sa i ino px t ti
      have le : a + (a^l)^c ≤ a^(j+1) := (u a ha).trans (power_up ha (Nat.le_succ _))
      by_cases z : r t t = 0
      · have atn : t.val ≤ n := by omega
        have a₁ := self_power ha hl
        have a₂ := px.prev ti.le
        have f := v b hb K r s sb p x y sx sy mem red a ha sa t atn a₂
        have q := w b hb K r s sb p x y sx sy mem t z _ (ha.trans a₁) (sa.trans a₁)
          (a₂.mono a₁) f
        have r₁ := px t ti
        omega
      have q := (red t z).trans (p.short t t)
      omega
  obtain ⟨l,hl,v⟩ := ex d
  refine ⟨max c (l*c),lt_of_lt_of_le hc (le_max_left _ _),?_⟩
  intro b hb K r s sb p x y sx sy mem red i nil a ha sa px
  have p' := p.restrict le_rfl (power_up hb (le_max_left c (l*c)))
  have py := v b hb K r s sb p' x y sx sy mem red a ha sa i i.isLt.le px
  have a₁ := self_power ha hl
  have q := w b hb K r s sb p' x y sx sy mem i nil _ (ha.trans a₁) (sa.trans a₁)
    (px.mono a₁) py
  rw [← pow_mul] at q
  exact q.trans (power_up ha (le_max_right _ _))

end Estimate
end Weiss.Box
