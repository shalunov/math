import IU611Quotient

/-! Definitional extensions for writing instances of Separation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

open Classical in
noncomputable def get (M : Sets.{u}) (f x : M.obj) :=
  if ∃ y, M.atPair f x y ∧ ∀ t, M.atPair f x t → t = y then M.app f x else M.empty

theorem getMap {f a b x : M.obj} (h : M.Map f a b) (hx : M.mem x a) :
    get M f x = M.app f x :=
  ite_eq_left ⟨_,(h.2 _ hx).2,fun _ ht => (val (graph h) ht).2⟩

namespace F
def blank (x : Nat) : Formula := .all (neg (.mem 0 (x+1)))
def next (y x : Nat) : Formula :=
  .all (iffP (.mem 0 (y+1)) (disj (.mem 0 (x+1)) (.eq 0 (x+1))))
def output (y f x : Nat) : Formula :=
  conj (edge f x y) (.all (.imp (edge (f+1) (x+1) 0) (.eq 0 (y+1))))
def getAt (y f x : Nat) : Formula :=
  disj (output y f x) (conj (blank y) (neg (ex (output 0 (f+1) (x+1)))))

variable {s : Nat → M.obj} {y f x : Nat}
@[simp] theorem blankH : Formula.holds M.mem s (blank x) ↔ s x = M.empty := by
  simp only [blank, allH, negH, memH, push]
  exact ⟨fun h => z.ext _ _ (fun t => iff_of_false (h t) (z.empty_spec t)),
    fun e t => e.symm ▸ z.empty_spec t⟩
@[simp] theorem nextH : Formula.holds M.mem s (next y x) ↔ s y = M.succ (s x) := by
  simp only [next, allH, iffH, memH, disjH, eqH, push]
  exact ⟨fun h => z.ext _ _ (fun t => (h t).trans succMem.symm),
    fun e t => by rw [e,succMem]⟩
@[simp] theorem getH :
    Formula.holds M.mem s (getAt y f x) ↔ s y = get M (s f) (s x) := by
  simp only [getAt, disjH, output, conjH, edgeH, allH, impH, eqH, blankH,
    negH, exH, push]
  unfold get
  split
  next h =>
    obtain ⟨t,ht,hu⟩ := h
    rw [z.application _ _ _ ht hu]
    constructor
    · rintro (⟨k,_⟩|⟨_,k⟩)
      · exact hu _ k
      exact (k ⟨_,ht,hu⟩).elim
    exact fun e => Or.inl (e.symm ▸ And.intro ht hu)
  next h =>
    exact ⟨fun e => e.elim (fun k => (h ⟨_,k⟩).elim) And.left,
      fun e => Or.inr ⟨e,h⟩⟩
end F

inductive T where
  | var (i : Nat)
  | app (f x : T)
  | succ (x : T)

namespace T
instance (i : Nat) : OfNat T i := ⟨.var i⟩

noncomputable def eval (M : Sets.{u}) (s : Nat → M.obj) : T → M.obj
  | .var i => s i
  | .app f x => get M (eval M s f) (eval M s x)
  | .succ x => M.succ (eval M s x)

def denotes (y k : Nat) : T → Formula
  | .var i => .eq y (i+k)
  | .app f x => F.ex (F.conj (denotes 0 (k+1) f) (F.ex (F.conj
      (denotes 0 (k+2) x) (F.getAt (y+2) 1 0))))
  | .succ x => F.ex (F.conj (denotes 0 (k+1) x) (F.next (y+1) 0))

theorem denotesH {s t : Nat → M.obj} {k : Nat} (a : T) (y : Nat)
    (h : ∀ i, t (i+k) = s i) :
    Formula.holds M.mem t (denotes y k a) ↔ t y = eval M s a := by
  induction a generalizing t y k with
  | var i => simp [denotes, eval, h]
  | app f x ih jh =>
    have b (u : M.obj) := ih (k := k+1) (t := push u t) 0 h
    have c (u v : M.obj) := jh (k := k+2) (t := push v (push u t)) 0 h
    simp only [denotes, F.exH, F.conjH, b, c, F.getH, push, eval]
    simp
  | succ x ih =>
    have b (u : M.obj) := ih (k := k+1) (t := push u t) 0 h
    simp only [denotes, F.exH, F.conjH, b, F.nextH, push, eval]
    simp

def mem (a b : T) : Formula :=
  F.ex (F.conj (denotes 0 1 a) (F.ex (F.conj (denotes 0 2 b) (.mem 1 0))))
def eq (a b : T) : Formula :=
  F.ex (F.conj (denotes 0 1 a) (denotes 0 1 b))

variable {s : Nat → M.obj} {a b : T}

@[simp] theorem memH : Formula.holds M.mem s (mem a b) ↔ M.mem (eval M s a) (eval M s b) := by
  have h (u : M.obj) := denotesH (M := M) (k := 1) (t := push u s) (s := s) a 0 (fun _ => rfl)
  have j (u v : M.obj) := denotesH (M := M) (k := 2) (t := push v (push u s))
    (s := s) b 0 (fun _ => rfl)
  simp only [mem, F.exH, F.conjH, h, j, F.memH, push]
  simp

@[simp] theorem eqH : Formula.holds M.mem s (eq a b) ↔ eval M s a = eval M s b := by
  have h (u : M.obj) (t : T) := denotesH (M := M) (k := 1) (t := push u s)
    (s := s) t 0 (fun _ => rfl)
  simp only [eq, F.exH, F.conjH, h, push]
  simp
omit z in
@[simp] theorem numH (n : Nat) :
    eval M s (OfNat.ofNat n) = s n := rfl
end T

def DefPred (M : Sets.{u}) (P : M.obj → Prop) : Prop :=
  ∃ (p : Formula) (s : Nat → M.obj), ∀ x,
    p.holds M.mem (push x s) ↔ P x

theorem minimal {P : M.obj → Prop} {a x : M.obj} (hp : DefPred M P)
    (hx : M.mem x a) (h : P x) :
    ∃ y, M.mem y a ∧ P y ∧ ∀ t, M.mem t a → M.mem t y → ¬ P t := by
  obtain ⟨p,s,hs⟩ := hp
  obtain ⟨d,hd⟩ := z.separation p s a
  have spec (t) : M.mem t d ↔ M.mem t a ∧ P t := by rw [hd,hs]
  obtain ⟨y,hy,hm⟩ := z.foundation d (fun e =>
    z.empty_spec _ (e ▸ (spec _).mpr ⟨hx,h⟩))
  exact ⟨y,((spec _).mp hy).1,((spec _).mp hy).2,fun t ht hty h' =>
    hm _ hty ((spec _).mpr ⟨ht,h'⟩)⟩

theorem induct {P : M.obj → Prop} (hp : DefPred M P)
    (h0 : P M.empty) (step : ∀ i, M.mem i M.omega → P i → P (M.succ i)) :
    ∀ n, M.mem n M.omega → P n := by
  obtain ⟨p,s,hs⟩ := hp
  obtain ⟨d,hd⟩ := z.separation p s M.omega
  have spec (t) : M.mem t d ↔ M.mem t M.omega ∧ P t := by rw [hd,hs]
  have ind : M.inductiveSet d :=
    ⟨(spec _).mpr ⟨z.infinity.1.1,h0⟩,fun t ht => by
      obtain ⟨h,k⟩ := (spec _).mp ht
      exact (spec _).mpr ⟨z.infinity.1.2 _ h,step t h k⟩⟩
  exact fun n hn => ((spec _).mp (z.infinity.2 _ ind _ hn)).2

theorem pred {n : M.obj} (hn : M.mem n M.omega) :
    n = M.empty ∨ ∃ i, M.mem i M.omega ∧ n = M.succ i := by
  apply induct (M := M) (P := fun t => t = M.empty ∨ ∃ i, M.mem i M.omega ∧ t = M.succ i)
    _ (Or.inl rfl) (fun i hi _ => Or.inr ⟨i,hi,rfl⟩) _ hn
  exact ⟨F.disj (F.blank 0) (F.ex (F.conj (.mem 0 2) (F.next 1 0))),
    env M.omega,fun x => by simp [push,env]⟩

theorem leSucc {x y : M.obj} (h : M.mem x y) (hy : M.mem y M.omega) :
    M.mem (M.succ x) y ∨ M.succ x = y := by
  have hx := omegaTrans M y hy _ h
  rcases ordinalCompare (succOrdinal (natOrdinal hx)) (natOrdinal hy) with e | k | k
  · exact Or.inr e
  · exact Or.inl k
  rcases succMem.mp k with he | he
  · exact (irreflexive _ ((natOrdinal hy).1 _ h _ he)).elim
  · exact (irreflexive _ (he ▸ h)).elim

theorem zeroSmall {x : M.obj} (hx : M.mem x M.omega) :
    M.empty = x ∨ M.mem M.empty x :=
  ordinalSub (emptyOrdinal M).1 (natOrdinal hx) (fun _ h => (z.empty_spec _ h).elim)

end IU611
