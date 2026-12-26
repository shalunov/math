import IU4103Cofinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- Reindex the free variables of a membership formula under arbitrary binders. -/
def liftIndices (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def reindex (r : Nat → Nat) : F → F
  | .mem i j => .mem (r i) (r j)
  | .eq i j => .eq (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (reindex r p) (reindex r q)
  | .all p => .all (reindex (liftIndices r) p)

theorem reindexSat (p : F) (r : Nat → Nat) (s t : Nat → V)
    (h : ∀ i, s (r i) = t i) : sat (reindex r p) s ↔ sat p t := by
  induction p generalizing r s t with
  | mem i j => simp only [sat,reindex,h]
  | eq i j => simp only [sat,reindex,h]
  | bot => simp only [sat,reindex]
  | imp p q a b =>
    simp only [sat,reindex]
    exact imp_congr (a r s t h) (b r s t h)
  | all p a =>
    simp only [sat,reindex]
    exact forall_congr' fun x => a _ (push x s) (push x t) (by
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i)

def stepAt (p : F) (s : Nat → V) (T x : V) := sat p (push x (push T s))
def stepF (p : F) (T x offset : Nat) : F :=
  reindex (fun | 0 => x | 1 => T | i+2 => offset+i) p

theorem stepS (p : F) (r : Nat → V) (T x offset : Nat) :
    sat (stepF p T x offset) r ↔ stepAt p (fun i => r (offset+i)) (r T) (r x) := by
  apply reindexSat
  intro i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

def grade (x i : V) := ∃ z : V, pair x i z
def gradeF (x i : Nat) : F := ex (pairF (x+1) (i+1) 0)
theorem gradeS (r : Nat → V) (x i : Nat) : sat (gradeF x i) r ↔ grade (r x) (r i) := by
  simp only [gradeF,grade,exS,pairS,push]

def good (p : F) (s : Nat → V) (U a T : V) :=
  ∀ i, i ∈ a → ∀ x, x ∈ U → grade x i → (x ∈ T ↔ stepAt p s T x)
def causal (p : F) (s : Nat → V) (U a : V) :=
  ∀ i, i ∈ a → ∀ x, x ∈ U → grade x i → ∀ T W : V,
    (∀ j, j ∈ i → ∀ y, y ∈ U → grade y j → (y ∈ T ↔ y ∈ W)) →
    (stepAt p s T x ↔ stepAt p s W x)

def goodF (p : F) (U a T off : Nat) : F :=
  .all (.imp (.mem 0 (a+1)) (.all (.imp (.mem 0 (U+2)) (.imp (gradeF 0 1)
    (iffF (.mem 0 (T+2)) (stepF p (T+2) 0 (off+2)))))))
theorem goodS (p : F) (r : Nat → V) (U a T off : Nat) :
    sat (goodF p U a T off) r ↔ good p (fun i => r (off+i)) (r U) (r a) (r T) := by
  simp only [goodF,good,sat,gradeS,iffS,stepS,push,Nat.add_assoc,
    Nat.add_comm 2]
  rfl

theorem agrees (H : ZF V) {p : F} {s : Nat → V} {U a b T W : V}
    (c : causal p s U a) (ob : tr b) (ba : sub b a)
    (t : good p s U b T) (w : good p s U b W) :
    ∀ i, i ∈ b → ∀ x, x ∈ U → grade x i → (x ∈ T ↔ x ∈ W) := by
  obtain ⟨D,e⟩ := sep H b
    (fun i => ∃ x, x ∈ U ∧ grade x i ∧ ¬ (x ∈ T ↔ x ∈ W))
    (ex (both (.mem 0 2) (both (gradeF 0 1) (.imp (iffF (.mem 0 3) (.mem 0 4)) .bot))))
    (push U (push T (fun _ => W))) (by intro; simp only [sat,exS,andS,gradeS,iffS,push,Not])
  intro j jb y yu gy
  apply Classical.byContradiction
  intro bad'
  obtain ⟨i,hi,m⟩ := H.2.1 D (fun z => z j ((e j).mpr ⟨jb,y,yu,gy,bad'⟩))
  obtain ⟨ib,x,xu,gx,ne⟩ := (e i).mp hi
  apply ne
  refine (t i ib x xu gx).trans ((c i (ba i ib) x xu gx T W ?_).trans (w i ib x xu gx).symm)
  intro k ki z zu gz
  exact Classical.byContradiction fun h =>
    m k ki ((e k).mpr ⟨ob i ib k ki,z,zu,gz,h⟩)

theorem cutFailure (H : ZF V) (p : F) (s : Nat → V) (U a T : V) :
    internal (fun i => i ∈ a ∧ ∃ x, x ∈ U ∧ grade x i ∧ ¬ (x ∈ T ↔ stepAt p s T x)) := by
  refine sep H a _ (ex (both (.mem 0 2) (both (gradeF 0 1)
    (.imp (iffF (.mem 0 3) (stepF p 3 0 4)) .bot)))) (push U (push T s)) ?_
  intro i
  simp only [sat,exS,andS,gradeS,iffS,stepS,push,Not,Nat.add_comm 4]

theorem pasting (H : ZF V) (p : F) (s : Nat → V) (U : V) :
    internal (fun x => x ∈ U ∧ ∃ i T, grade x i ∧ good p s U i T ∧ stepAt p s T x) := by
  refine sep H U _ (ex (ex (both (gradeF 2 1) (both (goodF p 3 1 0 4)
    (stepF p 0 2 4))))) (push U s) ?_
  intro x
  simp only [exS,andS,gradeS,goodS,stepS,push,Nat.add_comm 4]

/-- Internal recursion on a bounded collection of stage-labelled records.
For each record x a membership formula decides whether x belongs in the
table, using only the restriction to strictly earlier stages. -/
theorem stageRecursion (H : ZF V) {p : F} {s : Nat → V} {U a : V}
    (ha : ord a) (c : causal p s U a) :
    ∃ T, sub T U ∧ good p s U a T := by
  obtain ⟨T,h⟩ := pasting H p s U
  refine ⟨T,fun x k => ((h x).mp k).1,?_⟩
  obtain ⟨D,e⟩ := cutFailure H p s U a T
  intro j ja y yu gy
  apply Classical.byContradiction
  intro bad'
  obtain ⟨i,hi,m⟩ := H.2.1 D (fun z => z j ((e j).mpr ⟨ja,y,yu,gy,bad'⟩))
  obtain ⟨ia,x,xu,gx,ne⟩ := (e i).mp hi
  have ti : good p s U i T := by
    intro k ki z zu gz
    exact Classical.byContradiction fun n =>
      m k ki ((e k).mpr ⟨ha.1 i ia k ki,z,zu,gz,n⟩)
  apply ne
  refine ⟨?_,fun q => (h x).mpr ⟨xu,i,T,gx,ti,q⟩⟩
  intro tx
  obtain ⟨_,b,W,⟨_,eb⟩,wb,sx⟩ := (h x).mp tx
  obtain ⟨_,ei⟩ := gx
  have be := (pairInj eb ei).1
  subst b
  exact (c i ia x xu ⟨_,ei⟩ W T (agrees H c (ha.2 i ia) (ha.1 i ia) wb ti)).mp sx
end IU4103
