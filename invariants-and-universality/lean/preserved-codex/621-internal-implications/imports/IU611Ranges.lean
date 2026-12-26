import IU611Race

/-! Binary characteristic functions of the ranges of the two columns. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}

def Hit (M : Sets.{u}) (x n : M.obj) := ∃ i, M.mem i M.omega ∧ get M x i = n

def Codes (M : Sets.{u}) (x t : M.obj) := ∀ n, M.mem n M.omega →
  (Hit M x n ∧ get M t n = M.one) ∨ (¬ Hit M x n ∧ get M t n = M.empty)

def hitF (x n ω : Nat) := ex (conj (.mem 0 (ω+1))
  (T.eq (.app (.var (x+1)) 0) (.var (n+1))))

def codesF (x t ω one nullIdx : Nat) : Formula :=
  .all (.imp (.mem 0 (ω+1)) (disj
    (conj (hitF (x+1) 0 (ω+1)) (T.eq (.app (.var (t+1)) 0) (.var (one+1))))
    (conj (neg (hitF (x+1) 0 (ω+1))) (T.eq (.app (.var (t+1)) 0) (.var (nullIdx+1))))))

theorem rangeCode {c : M.obj} (hc : Cantor M c) (x : M.obj) :
    ∃ t, M.mem t c ∧ Codes M x t := by
  let P := fun n v => (Hit M x n ∧ v = M.one) ∨ (¬ Hit M x n ∧ v = M.empty)
  have dp : DefRel M P := by
    refine ⟨disj (conj (hitF 2 1 3) (.eq 0 4)) (conj (neg (hitF 2 1 3)) (.eq 0 5)),
      push x (push M.omega (push M.one (env M.empty))),fun n v => ?_⟩
    simp [hitF,P,Hit,push,env,eval]
  have ht (n) (_ : M.mem n M.omega) : ∃ v, M.mem v M.two ∧ P n v := by
    by_cases h : Hit M x n
    · exact ⟨_,succMem.mpr (Or.inr rfl),Or.inl ⟨h,rfl⟩⟩
    exact ⟨_,succMem.mpr (Or.inl (succMem.mpr (Or.inr rfl))),Or.inr ⟨h,rfl⟩⟩
  have hu (n) (_ : M.mem n M.omega) (v w) (_ : M.mem v M.two) (_ : M.mem w M.two)
      (h : P n v) (k : P n w) : v = w := by
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl
  obtain ⟨t,ht',h⟩ := makeGraph dp ht hu
  exact ⟨_,(hc _).mpr ht',fun n hn => by rw [getMap ht' hn]; exact h n hn⟩

theorem rangeAgreement {a b : M.obj} (ha : Codes M x a) (hb : Codes M y b)
    (hc : M.Map a M.omega M.two) (hd : M.Map b M.omega M.two)
    (he : ∀ n, M.mem n M.omega → n ≠ x ◃ M.empty → n ≠ y ◃ M.empty →
      (Hit M x n ↔ Hit M y n)) (hx : Baire M x) (hy : Baire M y) : E0 M a b := by
  have l := getVal hx z.infinity.1.1
  have r := getVal hy z.infinity.1.1
  have h : ∃ k, M.mem k M.omega ∧ M.mem (x ◃ M.empty) k ∧ M.mem (y ◃ M.empty) k := by
    rcases (omegaOrdinal M).2.2 _ _ l r with e|e|e
    · exact ⟨_,z.infinity.1.2 _ r,succMem.mpr (.inr e),succMem.mpr (.inr rfl)⟩
    · exact ⟨_,z.infinity.1.2 _ r,succMem.mpr (.inl e),succMem.mpr (.inr rfl)⟩
    exact ⟨_,z.infinity.1.2 _ l,succMem.mpr (.inr rfl),succMem.mpr (.inl e)⟩
  obtain ⟨k,hk,h₁,h₂⟩ := h
  refine ⟨k,hk,fun n hn h' => ?_⟩
  have eq := he n hn (fun e => h' (e.symm ▸ h₁)) (fun e => h' (e.symm ▸ h₂))
  rw [← getMap hc hn,← getMap hd hn]
  rcases ha _ hn with ⟨p,u⟩ | ⟨p,u⟩ <;> rcases hb _ hn with ⟨q,v⟩ | ⟨q,v⟩
  · exact u.trans v.symm
  · exact (q (eq.mp p)).elim
  · exact (p (eq.mpr q)).elim
  exact u.trans v.symm

theorem tailHit {n : M.obj} (hne : n ≠ x ◃ M.empty) :
    Hit M x n ↔ ∃ i, M.mem i M.omega ∧ x ◃ (M.succ i) = n := by
  constructor
  · rintro ⟨j,hj,e⟩
    rcases pred hj with rfl | ⟨i,hi,rfl⟩
    · exact (hne e.symm).elim
    exact ⟨_,hi,e⟩
  rintro ⟨i,hi,e⟩
  exact ⟨_,z.infinity.1.2 _ hi,e⟩

theorem disjointRanges (hx : Baire M x) (l : Legal M x y) :
    ∀ n, M.mem n M.omega →
      (∀ i, M.mem i n → M.mem (y ◃ i) (x ◃ n)) ∧ M.sub n (x ◃ n) := by
  have dp : DefPred M (fun n =>
      (∀ i, M.mem i n → M.mem (y ◃ i) (x ◃ n)) ∧ M.sub n (x ◃ n)) := by
    refine ⟨conj (.all (.imp (.mem 0 1) (T.mem (.app 2 0) (.app 3 1))))
      (.all (.imp (.mem 0 1) (T.mem 0 (.app 3 1)))),push y (env x),fun n => ?_⟩
    simp [eval,push,env,Sets.sub]
  refine induct dp ⟨fun _ h => (z.empty_spec _ h).elim,fun _ h => (z.empty_spec _ h).elim⟩ ?_
  rintro n hn ⟨ih,sub⟩
  obtain ⟨left,right⟩ := l n hn
  have tr := (natOrdinal (getVal hx (z.infinity.1.2 _ hn))).1
  have step : M.mem (x ◃ n) (x ◃ (M.succ n)) := tr _ right _ left
  constructor
  · intro i hi
    rcases succMem.mp hi with h | rfl
    · exact tr _ step _ (ih i h)
    exact right
  intro i hi
  rcases succMem.mp hi with h | rfl
  · exact tr _ step _ (sub i h)
  rcases ordinalSub (natOrdinal hn).1 (natOrdinal (getVal hx hn)) sub with e|k
  · exact (congrArg (fun r => M.mem r (x ◃ (M.succ i))) e).mpr step
  exact tr _ step _ k

theorem rangeApart {a b : M.obj} (hx : Baire M x) (l : Legal M x y)
    (ha : Codes M x a) (hb : Codes M y b)
    (hc : M.Map a M.omega M.two) (hd : M.Map b M.omega M.two) : ¬ E0 M a b := by
  rintro ⟨n,hn,eq⟩
  have h := disjointRanges hx l
  have ht := getVal hx hn
  have hne : ¬ M.mem (x ◃ n) n := fun he => irreflexive _ ((h n hn).2 _ he)
  have hny : ¬ Hit M y (x ◃ n) := by
    rintro ⟨j,hj,e⟩
    rcases (omegaOrdinal M).2.2 _ _ hn hj with rfl|k|k
    · have t : M.mem (x ◃ n) (y ◃ n) := (l _ hn).1
      rw [e] at t
      exact irreflexive _ t
    · have t : M.mem (x ◃ n) (x ◃ j) :=
        (natOrdinal (getVal hx hj)).1 _ ((h _ hj).1 _ k) _ (l _ hn).1
      have t' : M.mem (x ◃ j) (x ◃ n) := e ▸ (show M.mem (x ◃ j) (y ◃ j) from (l _ hj).1)
      exact irreflexive _ ((natOrdinal ht).1 _ t' _ t)
    have k' := (h _ hn).1 _ k
    rw [e] at k'
    exact irreflexive _ k'
  have hv : a ◃ (x ◃ n) = M.one := (ha _ ht).elim And.right
    (fun s => (s.1 ⟨_,hn,rfl⟩).elim)
  have hw : b ◃ (x ◃ n) = M.empty := (hb _ ht).elim
    (fun s => (hny s.1).elim) And.right
  rw [getMap hc ht,eq _ ht hne,← getMap hd ht,hw] at hv
  exact nonzero M.empty hv.symm

end IU611
