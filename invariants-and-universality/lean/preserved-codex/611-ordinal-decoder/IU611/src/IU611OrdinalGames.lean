import IU611Games

/-! First-order interpretation of the payoff and the ordinal-move
strategies in the continuous-pullback clause of AD⁺. -/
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
variable {a r d g t e i j : M.obj}

namespace F

theorem hasRange {h a : M.obj} : (∃ b, M.Map h a b) ↔ GraphOn M h a := by
  constructor
  · rintro ⟨_,he⟩
    exact graph he
  intro hh
  refine ⟨M.sUnion (M.sUnion h),hh.1,fun x hx => ⟨?_,hh.2 x hx⟩⟩
  exact (z.union_spec ..).mpr ⟨M.pair x (M.app h x),
    (z.union_spec ..).mpr ⟨_,hh.2 _ hx,orderedMem.mpr (.inr rfl)⟩,
    (z.pair_spec ..).mpr (.inr rfl)⟩

theorem getGraph {h a x : M.obj} (hh : GraphOn M h a) (hx : M.mem x a) :
    get M h x = M.app h x := by
  obtain ⟨_,k⟩ := hasRange.mpr hh
  exact getMap k hx

def graphOn (h a : Nat) := ex (func (h+1) (a+1) 0)

@[simp] theorem graphOnH {s : Nat → M.obj} {i j : Nat} :
    Formula.holds M.mem s (graphOn i j) ↔ GraphOn M (s i) (s j) := by
  simp only [graphOn,exH,funcH,push,hasRange]

def turn (n b o two : Nat) :=
  ex (conj (next 0 (n+1)) (ex (conj (func 0 1 (two+2))
    (conj (T.eq (.app 0 (.var (o+2))) (.var (o+2)))
      (conj (.all (.imp (.mem 0 (n+3)) (neg (T.eq (.app 1 0) (.app 1 (.succ 0))))))
        (T.eq (.app 0 (.var (n+2))) (.var (b+2))))))))

theorem turnH {s : Nat → M.obj} {n b o two : Nat} (ho : s o = M.empty)
    (ht : s two = M.two) (hn : M.mem (s n) M.omega) :
    Formula.holds M.mem s (turn n b o two) ↔ Turn M (s n) (s b) := by
  simp [Turn,turn,eval,push,ho,ht]
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  have h0 : M.mem M.empty (M.succ (s n)) := succMem.mpr (zeroSmall hn).symm
  rw [getMap hg h0,getMap hg (succMem.mpr (.inr rfl))]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [getMap hg (succMem.mpr (.inl hi)),getMap hg (succMem.mpr (leSucc hi hn))]

def positions (d b a ω o two : Nat) :=
  Formula.all (iffP (.mem 0 (a+1)) (ex (conj (.mem 0 (ω+2))
    (conj (turn 0 (b+2) (o+2) (two+2)) (func 1 0 (d+2))))))

theorem posH {s : Nat → M.obj} {d b a ω o two : Nat} (ho : s o = M.empty)
    (ht : s two = M.two) (hw : s ω = M.omega) :
    Formula.holds M.mem s (positions d b a ω o two) ↔ Positions M (s d) (s b) (s a) := by
  simp only [positions,allH,iffH,memH,exH,conjH,funcH,push,hw,Positions]
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  exact and_congr (turnH (s := push n (push x s)) (n := 0) (b := b+2)
    (o := o+2) (two := two+2) ho ht hn) Iff.rfl

def follows (d b f x ω o two : Nat) :=
  Formula.all (.imp (.mem 0 (ω+1)) (.imp (turn 0 (b+1) (o+1) (two+1))
    (.all (.imp (func 0 1 (d+2)) (.imp (sub 0 (x+2))
      (T.eq (.app (.var (x+2)) 1) (.app (.var (f+2)) 0)))))))

theorem followsH {s : Nat → M.obj} {d b f x ω o two : Nat}
    (ho : s o = M.empty) (ht : s two = M.two) (hw : s ω = M.omega)
    (ha : Positions M (s d) (s b) a) (hf : M.Map (s f) a (s d))
    (hx : M.Map (s x) M.omega (s d)) :
    Formula.holds M.mem s (follows d b f x ω o two) ↔
      Follows M (s d) (s b) (s f) (s x) := by
  simp only [follows,allH,impH,memH,funcH,subH,T.eqH,eval,push,hw,Follows]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [turnH (s := push n s) (n := 0) (b := b+1) (o := o+1) (two := two+1) ho ht hn]
  apply forall_congr'
  intro h
  apply forall_congr'
  intro t
  apply forall_congr'
  intro k
  rw [getMap hx hn,getMap hf ((ha _).mpr ⟨n,hn,h,k⟩)]

def wins (d b f a ω o two : Nat) (first : Bool) := ex (ex
  (conj (positions (d+2) (b+2) 1 (ω+2) (o+2) (two+2))
    (conj (func 0 1 (d+2)) (.all (.imp (func 0 (ω+3) (d+3))
      (.imp (follows (d+3) (b+3) 1 0 (ω+3) (o+3) (two+3))
        (if first then T.mem (.app (.var (f+3)) 0) (.var (a+3))
         else neg (T.mem (.app (.var (f+3)) 0) (.var (a+3))))))))))

theorem winsH {s : Nat → M.obj} {d b f a ω o two : Nat} {first : Bool}
    (ho : s o = M.empty) (ht : s two = M.two) (hw : s ω = M.omega)
    (hf : ∀ x, M.Map x M.omega (s d) → get M (s f) x = M.app (s f) x) :
    Formula.holds M.mem s (wins d b f a ω o two first) ↔
      Wins M (s d) (s b) (fun x => if first then M.mem (M.app (s f) x) (s a)
        else ¬ M.mem (M.app (s f) x) (s a)) := by
  simp only [wins,exH,conjH,allH,impH,funcH,push,hw,Wins]
  apply exists_congr
  intro t
  apply exists_congr
  intro g
  rw [posH (s := push g (push t s)) (o := o+2) (two := two+2) (ω := ω+2) ho ht hw]
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro hg
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  rw [followsH (s := push v (push g (push t s))) (o := o+3) (two := two+3) (ω := ω+3)
    (a := t) (b := b+3) (d := d+3) (f := 1) (x := 0) ho ht hw hp hg hv]
  cases first <;> simp [push,eval,hf _ hv]

def pullbackGame (d f a ω o one two : Nat) := disj
  (wins d o f a ω o two true) (wins d one f a ω o two false)

theorem pullbackH {s : Nat → M.obj} {d f a ω o one two : Nat}
    (ho : s o = M.empty) (hu : s one = M.one) (ht : s two = M.two) (hw : s ω = M.omega)
    (hf : ∀ x, M.Map x M.omega (s d) → get M (s f) x = M.app (s f) x) :
    Formula.holds M.mem s (pullbackGame d f a ω o one two) ↔
      Determined M (s d) (fun x => M.mem (M.app (s f) x) (s a)) := by
  rw [pullbackGame,disjH,winsH ho ht hw hf,winsH ho ht hw hf,ho,hu]
  rfl

end F

end IU611
