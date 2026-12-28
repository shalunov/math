module

public import Growth

/-!
Two finite row operations. Division on the right leaves small residues.
For a stabilizer word we may instead take a nonzero power of the word
and kill the leading coordinate. Neither operation asks for a basis of
a stabilizer or for a torsion-free group.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d e : ℕ} {G : Type*} [Group G] {i j : Fin d}
  {m : Scheme G d} {x y : Vec d} {s a b : ℕ} {K : Subgroup G}

abbrev Table (d : ℕ) := Fin d → Vec d

def Starts (r : Table d) := ∀ j, Before j (r j) 0
def Short (s : ℕ) (r : Table d) := ∀ j, Size s (r j)
def Reduced (r : Table d) (x : Vec d) :=
  ∀ j, r j j ≠ 0 → (x j).natAbs ≤ (r j j).natAbs

def factor (v : ℤ) : ℤ := if v = 0 then 1 else v

def op (m : Scheme G d) (r : Table d) (kill : Bool) (j : Fin d) (x : Vec d) : Vec d :=
  if kill then
    m.mult (m.power (factor (r j j)) x) (m.power (-(x j)) (r j))
  else
    m.mult x (m.power (-(x j / r j j)) (r j))

def run (m : Scheme G d) (r : Table d) (kill : Bool) (x : Vec d) : ℕ → Vec d
  | 0 => x
  | k+1 => if h : k < d then op m r kill ⟨k,h⟩ (run m r kill x k) else run m r kill x k

def trim (m : Scheme G d) (r : Table d) (x : Vec d) := run m r false x d

variable {r : Table d} {kill : Bool} {k : ℕ}

theorem run_next (m : Scheme G d) (r : Table d) (kill : Bool) (x : Vec d) (j : Fin d) :
    run m r kill x (j.val+1) = op m r kill j (run m r kill x j.val) := by
  rw [run,dite_eq_left j.isLt]

theorem Before.nested (p : Before i x y) (h : j ≤ i) : Before j x y :=
  fun k e => p k (e.trans_le h)

theorem Before.power (p : Before i x 0) (m : Scheme G d) (n : ℤ) :
    Before i (m.power n x) 0 := by
  intro j e
  rw [m.powLead (p.nested e.le),p _ e,Pi.zero_apply,mul_zero]

theorem beforeOp (p : Starts r) (x : Vec d) (e : i ≤ j) :
    op m r false j x i =
      x i + (-(x j / r j j)) * r j i := by
  simp only [op,Bool.false_eq_true,ite_false]
  rw [m.lead (((p j).nested e).power m _),m.powLead ((p j).nested e)]

theorem atOp (p : Starts r) (x : Vec d) (j : Fin d) :
    op m r false j x j = x j % r j j := by
  rw [beforeOp p x le_rfl,Int.emod_def]
  ring

theorem atKill (p : Starts r) (l : Before j x 0) (h : r j j = 0 → x j = 0) :
    ∀ i ≤ j, op m r true j x i = 0 := by
  intro i e
  simp only [op,ite_true]
  rw [m.lead (((p j).nested e).power m _),m.powLead (l.nested e),m.powLead ((p j).nested e)]
  rcases e.eq_or_lt with t|t
  · subst i
    by_cases u : r j j = 0
    · rw [h u,mul_zero,neg_zero,zero_mul,add_zero]
    rw [factor,ite_eq_right u]
    ring
  rw [l _ t,p j _ t,Pi.zero_apply,mul_zero,mul_zero,add_zero]

theorem run_after (p : Starts r) (h : j.val < k) (x : Vec d) :
    run m r false x k j = run m r false x j.val j % r j j := by
  induction k,h using Nat.le_induction with
  | base => rw [run_next,atOp p]
  | succ l v ih =>
    rw [run]
    split
    · rename_i t
      have a : j < (⟨l,t⟩ : Fin d) := v
      rw [beforeOp p _ a.le,p _ _ a,Pi.zero_apply,mul_zero,add_zero,ih]
    exact ih

theorem reduced (m : Scheme G d) (p : Starts r) (x : Vec d) : Reduced r (trim m r x) := by
  intro j h
  rw [trim,run_after p j.isLt]
  have u := Int.emod_nonneg (run m r false x j.val j) h
  have v := Int.emod_lt (run m r false x j.val j) h
  omega

theorem op_mem (p : ∀ j, m.eval (r j) ∈ K) (h : m.eval x ∈ K) :
    m.eval (op m r true j x) ∈ K := by
  simp only [op,ite_true,m.product,m.powers]
  exact K.mul_mem (K.zpow_mem h _) (K.zpow_mem (p j) _)

theorem run_mem (p : ∀ j, m.eval (r j) ∈ K) (h : m.eval x ∈ K) (k : ℕ) :
    m.eval (run m r true x k) ∈ K := by
  induction k with
  | zero => exact h
  | succ _ ih =>
    rw [run]
    split
    · exact op_mem p ih
    exact ih

theorem trim_eq {X : Type*} [MulAction G X] {z : X}
    (p : ∀ j, m.eval (r j) ∈ MulAction.stabilizer G z) (x : Vec d) :
    m.eval (trim m r x) • z = m.eval x • z := by
  suffices ∀ k, m.eval (run m r false x k) • z = m.eval x • z from this d
  intro k
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [run]
    split
    · simp only [op,Bool.false_eq_true,ite_false,m.product,m.powers,mul_smul]
      rwa [MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G z).zpow_mem (p _) _)]
    exact ih

/-- The same exponent controls both modes. In the second mode only the
inequality in the direction needed to pull back the terminal zero is
asserted. -/
structure Move (a c : ℕ) (z w : Vec d) (i : Fin d) (kill : Bool) : Prop where
  compare : (z i).natAbs ≤ (w i).natAbs + c
  change : kill = false → (w i - z i).natAbs ≤ c
  small : (z i).natAbs ≤ a → (w i).natAbs ≤ c

namespace Estimate
variable (h : Estimate m e)
include h

theorem opCost : ∃ l : ℕ, 0 < l ∧ ∀ (a : ℕ), 2 ≤ a → ∀ (r : Table d), Short a r →
    ∀ (kill : Bool) (j : Fin d) (x : Vec d), (x j).natAbs ≤ a →
    ∀ i : Fin d, PriorSize a i x → Move a (a^l) x (op m r kill j x) i kill := by
  let f (t : ℕ) := t*t+t^e
  have hc : Controlled f := (Controlled.id.mul .id).add (Controlled.id.power e)
  obtain ⟨l,v⟩ := (hc.add hc).add (hc.power e)
  refine ⟨l+1,Nat.succ_pos _,?_⟩
  intro a ha r hr mode j x b i p
  have cap : f a + f a + f a ^ e ≤ a^(l+1) := (v _ ha).trans (power_up ha (Nat.le_succ _))
  have t : a^e ≤ f a := Nat.le_add_left _ _
  have af := (self_power ha h.pos).trans t
  have two := ha.trans af
  have sz (n : ℤ) (hn : n.natAbs ≤ a) : Size (f a) (m.power n (r j)) := by
    intro k
    exact (h.absPower ha ((hr j).prior k) hn).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hn (hr _ _)) _)
  cases mode with
  | false =>
    simp only [op,Bool.false_eq_true,ite_false]
    have sy := sz (-(x j / r j j)) (by rw [Int.natAbs_neg]; exact
      (Int.natAbs_ediv_le_natAbs _ _).trans b)
    have yn := sy i
    have a₁ := h.mult two (p.mono af) (sy.prior i)
    constructor
    · omega
    · intro _
      omega
    intro _
    omega
  | true =>
    simp only [op,ite_true]
    have ba : (factor (r j j)).natAbs ≤ a := by
      unfold factor
      split
      · omega
      exact hr _ _
    have pos : 0 < (factor (r j j)).natAbs := Int.natAbs_pos.mpr (by
      unfold factor
      split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true])
    have xp : PriorSize (f a) i (m.power (factor (r j j)) x) := h.powerRate ha p ba
    have sy := sz (-(x j)) (by rwa [Int.natAbs_neg])
    have yn := sy i
    have a₁ := h.mult two xp (sy.prior i)
    have a₂ := h.power ha p ba
    have a₃ := Nat.le_mul_of_pos_left (x i).natAbs pos
    rw [← Int.natAbs_mul] at a₃
    constructor
    · omega
    · simp
    intro w
    have a₄ : (m.power (factor (r j j)) x i).natAbs ≤ f a :=
      (h.absPower ha p ba).trans (Nat.add_le_add_right (Nat.mul_le_mul ba w) _)
    omega

theorem runCost (n : ℕ) : ∃ l : ℕ, 0 < l ∧ ∀ (a : ℕ), 2 ≤ a →
    ∀ (r : Table d), Short a r → ∀ (kill : Bool) (x : Vec d) (k : ℕ), k ≤ n →
    (Size a x → Size (a^l) (run m r kill x k)) ∧
    ∀ i : Fin d, k ≤ i.val → PriorSize a i x →
      PriorSize (a^l) i (run m r kill x k) ∧ Move a (a^l) x (run m r kill x k) i kill := by
  induction n with
  | zero =>
    refine ⟨1,by decide,fun a _ _ _ _ _ k hk => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [pow_one,run]
    exact ⟨id,fun i _ p => ⟨p,⟨Nat.le_add_right _ _,fun _ => by simp,id⟩⟩⟩
  | succ n ih =>
    obtain ⟨c,hc,v⟩ := ih
    obtain ⟨b,hb,u⟩ := h.opCost
    obtain ⟨l,t⟩ := (Controlled.id.power c).add ((Controlled.id.power c).power b)
    refine ⟨l+1,Nat.succ_pos _,?_⟩
    intro a ha r hr mode x k hk
    have cost : a^c+(a^c)^b ≤ a^(l+1) := (t _ ha).trans (power_up ha (Nat.le_succ _))
    have low : a^c ≤ a^(l+1) := by omega
    have last : (a^c)^b ≤ a^(l+1) := by omega
    have ac := self_power ha hc
    have big := u _ (ha.trans ac) r (fun j => (hr j).mono ac) mode
    cases k with
    | zero =>
      rw [run]
      exact ⟨fun p => p.mono (ac.trans low),fun _ _ p =>
        ⟨p.mono (ac.trans low),⟨Nat.le_add_right _ _,fun _ => by simp,fun b => b.trans (ac.trans low)⟩⟩⟩
    | succ k =>
      obtain ⟨sz,w⟩ := v a ha r hr mode x k (by omega)
      constructor
      · intro bound
        rw [run]
        split
        · rename_i d'
          have q := sz bound
          exact fun i => ((big ⟨k,d'⟩ _ (q _) i (q.prior i)).small (q i)).trans last
        exact (sz bound).mono low
      intro i ki p
      let j : Fin d := ⟨k,by omega⟩
      have ji : j < i := ki
      obtain ⟨q,cmp⟩ := w i (Nat.le_of_succ_le ki) p
      have step := big j _ (q j ji)
      rw [show k+1 = j.val+1 from rfl,run_next,show j.val = k from rfl]
      refine ⟨fun t e => ((step t (q.prev e.le)).small (q t e)).trans last,?_⟩
      have c₁ := step i q
      constructor
      · have := cmp.compare
        have := c₁.compare
        omega
      · intro z
        have := cmp.change z
        have := c₁.change z
        omega
      exact fun b => (c₁.small (cmp.small b)).trans last

theorem trimCost : ∃ l : ℕ, 0 < l ∧ ∀ (a : ℕ), 2 ≤ a →
    ∀ (r : Table d), Short a r → Starts r → ∀ x : Vec d,
      (Size a x → Size (a^l) (trim m r x)) ∧
      ∀ i, PriorSize a i x → r i i = 0 → (trim m r x i - x i).natAbs ≤ a^l := by
  obtain ⟨l,p,v⟩ := h.runCost d
  refine ⟨l,p,fun a ha r hr z x => ⟨(v a ha r hr false x d le_rfl).1,?_⟩⟩
  intro i b u
  rw [trim,run_after z i.isLt,u,Int.emod_zero]
  exact ((v a ha r hr false x i.val i.isLt.le).2 i le_rfl b).2.change rfl

end Estimate
end Weiss.Box
